"""Variable-divisor certificates, norm descent and complete signed controls."""
import json
from itertools import product
from math import gcd
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import ROOT,search,tool_env
from leanpipe import certify
import root_obstruction as roots
from quadratic_divisor import value
from pilots.three_cubes import isolated_trial as trial


PELL = {'yy':1,'tt':-2,'':-1}


class ObstructionTests(unittest.TestCase):
    def test_identity_at_zero_and_nonzero_coefficients(self):
        for p in ({'xxyy':2,'xy':4,'':-1},{'xyyyy':-2,'yy':1,'x':3},
                  {'xxyy':-2,'xy':-4,'':1},{'yyyyyy':1,'x':-6}):
            s = roots.square(p,'y')
            for x,y in product(range(-3,4),repeat=2):
                at = dict(x=x,y=y)
                self.assertEqual(value(s['z'],at)**2-value(s['f'],at),
                                 value(s['L'],at)*value(p,at))
        self.assertIsNone(roots.square({'yyy':1},'y'))
        self.assertIsNone(roots.square({'yyyy':1,'y':1},'y'))
        for p in ({'z!':2},{'yx':1},{'yy':True},{'yy':0}):
            with self.assertRaises(ValueError):
                roots.square(p,'y')

    def test_represented_inputs_and_unsupported_offsets(self):
        for x,y in product(range(-6,7),repeat=2):
            c = y*y-2*x*x
            p = {'yy':1,'xx':-2}
            if c:
                p[''] = -c
            self.assertIsNone(roots.exclude(p,'y',{'x':x}))
        self.assertIsNone(roots.exclude(PELL,'y',{'t':4},offsets=()))
        self.assertIsNone(roots.obstruction(PELL,'y',dict(t=2)))
        self.assertIsNotNone(roots.obstruction(PELL,'y',dict(t=4)))
        with self.assertRaises(ValueError):
            roots.project(PELL,'y',dict(x=0))
        with self.assertRaises(ValueError):
            roots.project(PELL,'y',dict(t=2))

    def test_descent_and_signed_divisor(self):
        p = {'aaaa':1,'bbbb':-17,'cc':-2}
        cert = roots.norm(p)
        self.assertEqual((cert['q'],cert['c'],cert['r']),(17,2,6))
        with self.assertRaises(ValueError):
            roots.emit(p,'abc',dict(cert,r=5))
        # a=1,b=1,c=4 represents the next equation.
        self.assertIsNone(roots.norm(dict(p,cc=1)))
        # a=0,b=-1,c=-1. The factor 4b+3 can be negative.
        bad = {'aa':1,'bc':-4,'c':-3,'':1}
        self.assertIsNone(roots.coefficient(bad))
        good = {'aa':1,'bbc':-4,'c':-3,'':1}
        cert = roots.coefficient(good)
        self.assertTrue(cert['positive'])
        with self.assertRaises(ValueError):
            roots.emit(good,'abc',dict(cert,r=1))

    def test_primitive_residue_controls(self):
        # No modulus through 256 eliminates even the primitive branches.
        for q,c in [(17,2),(41,-2),(113,11)]:
            for m in range(2,257):
                squares = {c*y*y%m for y in range(m)}
                self.assertTrue(any((x**4-q*z**4)%m in squares and gcd(x,z,m)==1
                                    for x in range(m) for z in range(m)),(q,c,m))

    def test_arbitrary_quotients(self):
        for k in json.loads((ROOT/'targets.json').read_text()):
            rows,_ = trial.application(k)
            self.assertEqual({(r['K'],r['q']) for r in rows},set(product([k,-k],[1,2,3])))
            for row in rows:
                K,m,n,q = (row[v] for v in ('K','m','n','q'))
                p = row['plan']
                for i in [1,10**20]:
                    d = p['residue']+p['period']*i
                    x,z = d*(1200+K)-m,12*d
                    b,s,Q = trial.candidate(K,m,n,x,z)
                    j = n*n*(x**3-K)
                    self.assertGreater(j,i)
                    self.assertEqual((n*s-m*b)**3-n**3*K,j*b)
                    self.assertEqual((2*s+b)//(2*b),q)
                    self.assertEqual((Q%(3*n),s**3-K-3*b*(Q//(3*n))),(0,0))
                    self.assertEqual(((b-n)%d,s%d),(0,0))
                    self.assertTrue(roots.negative_symbol(p['r'],d))


ENV = tool_env()


@unittest.skipUnless(all(shutil.which(x,path=ENV['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')),'Lean and Nanoda required')
class ObstructionProofs(unittest.TestCase):
    def test_search(self):
        cases = json.loads((ROOT/'benchmarks/root_obstruction.json').read_text())
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases,3,Path(tmp)/'proofs')
        self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
        for key,row in report['results'].items():
            if key.startswith('control_'):
                self.assertEqual(row['status'],'UNKNOWN')
            else:
                self.assertEqual(row['status'],'PROVED')
                self.assertEqual(row['seed']['method'],'root_obstruction')
                self.assertIn(row['seed']['name'],row['used'])

    def test_point_and_family(self):
        libs = {'RootObstruction':ROOT/'lean/RootObstruction.lean'}
        prop,proof = roots.exclude(PELL,'y',dict(t=4))
        claims = {'point':('Individual',prop,proof.replace('\n','\n  ')),
                  'lift':('Lifted',*(x.replace('\n','\n  ') for x in roots.project(PELL,'y',dict(t=4))))}
        with tempfile.TemporaryDirectory() as tmp:
            audit = certify({},Path(tmp)/'ok',libs,claims,{'pell':dict(status='UNKNOWN')})
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
            # Swap in t=2 where y=3 works.
            forged = prop.replace('-33','-9')
            self.assertNotEqual(prop,forged)
            with self.assertRaisesRegex(RuntimeError,'lean failed'):
                certify({},Path(tmp)/'bad',libs,{'bad':('Forged',forged,claims['point'][2])},{})
