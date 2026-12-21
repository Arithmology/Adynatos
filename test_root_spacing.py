"""Proportional growth, symbolic discriminants and the difference between spacing and exclusion."""
import json
from math import prod
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import ROOT,search,tool_env
from leanpipe import certify
import root_spacing as spacing
from pilots.three_cubes import slope_trial


def examples():
    return json.loads((ROOT/'benchmarks/root_spacing.json').read_text())


class SpacingTests(unittest.TestCase):
    def test_degree_and_tampering(self):
        for name,m in [('pell',1),('quartic',2),('sextic',3),('parameters',3)]:
            p = examples()[name]
            c = spacing.plan(p)
            self.assertEqual(c['degree'],m)
            self.assertTrue(all(term.count('t')<m for term in c['rem']))
            with self.assertRaises(ValueError):
                spacing.emit(p,dict(c,D=1))
        for p in (examples()['square_lead'],{'yy':1,'ttt':-2},{'yy':1,'tt':2},
                  {'yy':1,'ktttttt':-2},{'y':1}):
            self.assertIsNone(spacing.plan(p))
        for p in ({'yy':True},{'yt':1},{'yy':1,'':0},{'t?':1}):
            with self.assertRaises(ValueError):
                spacing.plan(p)

    def test_pell_hits(self):
        # Four legitimate hits. Deleting the threshold would rule out solutions.
        c = spacing.plan(examples()['pell'])
        for t,u in zip([2,12,70,408],[12,70,408,2378]):
            self.assertLessEqual(t,c['weight']*(u-t))
        for t,y in [(2,3),(12,17),(70,99),(408,577)]:
            self.assertEqual(y*y,2*t*t+1)

    def test_both_orders_and_orientations(self):
        rules,_ = slope_trial.generate()
        for m,n in slope_trial.SLOPES:
            rule = rules[f'{m}/{n}']
            self.assertEqual(rule['plan']['params'],'jk')
            for a,b in [(8,65),(65,8)]:
                for s,K in [(69,-651),(-69,651)]:
                    A,B = (a,b) if s>0 else (-a,-b)
                    t = n*s-m*B
                    j,rem = divmod(t**3-n**3*K,B)
                    self.assertEqual(rem,0)
                    values = dict(j=j,k=K,t=t,y=n*n*j*A)
                    self.assertEqual(sum(c*prod(values[v] for v in term)
                                         for term,c in rule['poly'].items()),0)


ENV = tool_env()


@unittest.skipUnless(all(shutil.which(x,path=ENV['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')),'Lean and Nanoda required')
class SpacingProofs(unittest.TestCase):
    def test_rational_balances(self):
        cases = json.loads((ROOT/'benchmarks/proportional.json').read_text())
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases,3,Path(tmp)/'proofs')
        self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
        for key,row in report['results'].items():
            if key.startswith('control_'):
                self.assertEqual(row['status'],'UNKNOWN')
            else:
                self.assertEqual(row['status'],'PROVED')
                self.assertEqual(row['seed']['method'],'quadratic_gap')

    def test_spacing_only(self):
        cases = examples()
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            audit = spacing.submit(cases,out)
            goals = json.loads((out/'obligations.json').read_text())
        self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
        self.assertEqual(set(audit['results']),set(cases)-{'square_lead'})
        self.assertEqual(set(goals),set(cases))
        self.assertTrue(all(x['status']=='UNKNOWN' for x in goals.values()))

    def test_kernel_rejects_missing_threshold(self):
        p = examples()['pell']
        prop,proof = spacing.emit(p,spacing.plan(p))
        forged = prop.rsplit(' ',1)[0]+' 0'
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(RuntimeError,'lean failed'):
                certify({},Path(tmp)/'bad',{'RootSpacing':ROOT/'lean/RootSpacing.lean'},
                        {'bad':('Forged',forged,proof)},{})
