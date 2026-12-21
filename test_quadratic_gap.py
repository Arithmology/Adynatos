"""Polynomial lattice spacing, signed roots and unbounded factor families."""
from itertools import product
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import ROOT,quadratic_gap as gap,search,tool_env
from leanpipe import certify
from pilots.three_cubes import root_trial


class QuadraticTests(unittest.TestCase):
    def test_denominator_and_orientation(self):
        poly = {'aau':1,'atttu':4,'au':1,'tttt':-1}
        c = gap.plan(poly)
        self.assertEqual((c['P'],c['L'],c['bound']),({'t':1},{'u':4},{}))
        self.assertEqual(c['partner'],{'ttt':4,'':1})
        self.assertNotIn('0<a →',gap.emit(poly,'atu',c)[0])
        for bad in [dict(L={'u':3}),dict(P={'t':2}),dict(partner=None)]:
            with self.assertRaises(ValueError):
                gap.emit(poly,'atu',dict(c,**bad))
        with self.assertRaises(ValueError):
            gap.plan({'aa':True})
        self.assertIsNone(gap.plan({'aaa':1,'at':1,'t':-1}))

    def test_witnesses_and_strict_endpoints(self):
        for a,t,y in product(range(1,4),range(1,6),range(-5,6)):
            c = t**4-a*y*y-a*(t**3+2)*y
            p = {'aau':1,'atttu':1,'au':2,'tttt':-1}
            if c:
                p[''] = c
            # A signed certificate would also have to exclude negative y.
            cert = gap.plan(p)
            if cert:
                self.assertLessEqual(y,0)
                self.assertIsNone(cert['partner'])
        self.assertIsNone(gap.plan({'aa':1,'attt':1,'tttt':-1,'tt':-1}))

    def test_conditional_rules(self):
        rules,_ = root_trial.generate()
        expected = {'rounded':{'r':1,'pp':1},'factored':{'ddnr':1,'dddddnn':1}}
        for name,row in rules.items():
            p,c = row['poly'],row['plan']
            self.assertEqual(c['bound'],expected[name])
            self.assertIsNone(gap.plan(p))
            with self.assertRaises(ValueError):
                gap.emit(p,''.join(sorted(set(''.join(p)))),dict(c,bound={}))
        self.assertEqual(rules['factored']['plan']['L'],{'ee':1})

    def test_projected_candidates(self):
        for k in json.loads((ROOT/'targets.json').read_text()):
            for sign in (1,-1):
                def factors(t):
                    w = 2*k**2*t**3
                    if sign==1:
                        return 2*w*w+1,2*w*w-1
                    return 2*w*w+2*w+1,2*w*w-2*w+1
                d = factors(2)[0]
                t = 2+d**3
                u,v = factors(t)
                b,rem = divmod(u,d)
                self.assertEqual(rem,0)
                s,n = 4*k**3*t**4,k//3
                self.assertGreater(b,2*s)
                self.assertGreater(s,32)
                self.assertEqual(s**3-sign*k,3*b*n*d*v)
                self.assertGreaterEqual(v,n*n*d**5+n*d*d*(u-v+2*d*s))
                # Both sides of the interval are strict, even for these large integers.
                p = n*d*d
                self.assertLess((p-1)*(p-1+b+2*s),n*d*v)
                self.assertLess(n*d*v,p*(p+b+2*s))


ENV = tool_env()


@unittest.skipUnless(all(shutil.which(x,path=ENV['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')),'Lean and Nanoda required')
class QuadraticProofs(unittest.TestCase):
    def test_signed_search(self):
        cases = json.loads((ROOT/'benchmarks/quadratic_gap.json').read_text())
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases,3,Path(tmp)/'proofs')
        self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
        for key,row in report['results'].items():
            if key.startswith('control_'):
                self.assertEqual(row['status'],'UNKNOWN')
            else:
                self.assertEqual(row['status'],'PROVED')
                self.assertEqual(row['seed']['method'],'quadratic_gap')
                self.assertIn(row['seed']['name'],row['used'])

    def test_kernel_rejects_weakened_condition(self):
        p = root_trial.rules()['rounded']
        prop,proof = gap.emit(p,'aprt',gap.plan(p,axis='t'))
        # At a=1,p=2,r=1,t=1 the original equation is exact.
        forged = prop.replace('1*p^2 + 1*r≤t','1*r≤t')
        self.assertNotEqual(forged,prop)
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(RuntimeError,'lean failed'):
                certify({},Path(tmp)/'bad',{'QuadraticGap':ROOT/'lean/QuadraticGap.lean'},
                        {'bad':('Forged',forged,proof)},{})
