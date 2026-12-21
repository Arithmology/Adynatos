"""Exhaustiveness, holes, overlap and composition with power-gap certificates."""
from itertools import combinations
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import ROOT,power_cover,search,tool_env
import family_cover as cover
from leanpipe import certify
from pilots.three_cubes import coverage_trial


def cases(name):
    return json.loads((ROOT/'benchmarks'/(name+'.json')).read_text())


class FamilyTests(unittest.TestCase):
    def test_overlap_and_deletions(self):
        rows = cases('family_cover')
        full = cover.plan(rows['all'])
        self.assertEqual(full,dict(status='COVERED',period=4,start=2))
        self.assertEqual(cover.plan(rows['overlapping'])['status'],'COVERED')
        self.assertEqual(cover.plan(rows['missing_one']),dict(status='MISSING_POINT',point=1))
        self.assertEqual(cover.plan(rows['missing_class']),
                         dict(status='INFINITE_MISSES',period=4,residue=1))
        with self.assertRaises(ValueError):
            cover.emit(rows['missing_one'],full)
        with self.assertRaises(ValueError):
            cover.emit(rows['missing_class'],full)

    def test_small_unions(self):
        pool = [[0,b,c] for b in range(4) for c in range(3)]+[[1,0,1],[1,1,0]]
        for size in range(4):
            for rows in combinations(pool,size):
                result = cover.plan(list(rows))
                hits = {a*j*j+b*j+c for a,b,c in rows for j in range(80)}
                if result['status']=='COVERED':
                    self.assertTrue(set(range(80))<=hits,rows)
                elif result['status']=='MISSING_POINT':
                    self.assertNotIn(result['point'],hits)
                else:
                    self.assertEqual(result['status'],'INFINITE_MISSES')
                    self.assertTrue(any(i not in hits for i in
                                        range(result['residue'],80,result['period'])))

    def test_limits(self):
        self.assertEqual(cover.plan([])['status'],'INFINITE_MISSES')
        self.assertEqual(cover.plan([[0,513,0]])['status'],'UNKNOWN')
        self.assertEqual(cover.plan([[0,513,0],[0,1,0]])['status'],'COVERED')
        self.assertEqual(cover.plan([[0,2,0],[0,6,0]])['period'],6)
        for bad in [[[1,-2,3]],[[0,True,0]],[[1,2]],'bad']:
            with self.assertRaises(ValueError):
                cover.plan(bad)

    def test_arms_and_boundary(self):
        p = {'bb':1,'aaaa':-1,'a':-2,'':-45}
        proof = power_cover.plan(p)
        self.assertEqual([len(a['cuts']) for a in proof['arms']],[7,7])
        self.assertIsNone(power_cover.plan(p,limit=6))
        with self.assertRaises(ValueError):
            power_cover.emit(p,'ab',dict(proof,arms=proof['arms'][:1]))
        # One solution in either sign or at zero prevents the universal proof.
        for n in (2,3,4):
            for x in range(-4,5):
                for y in (-7,0,5):
                    c = x**(2*n)+2*x-y**n
                    poly = {'b'*n:1,'a'*(2*n):-1,'a':-2}
                    if c:
                        poly[''] = c
                    self.assertIsNone(power_cover.plan(poly),(n,x,y))

    def test_local_witnesses(self):
        for n,c in [(2,45),(3,25),(4,25)]:
            for m in range(2,257):
                values = {pow(i,n,m) for i in range(m)}
                self.assertTrue(any((i**(2*n)+2*i+c)%m in values for i in range(m)))


ENV = tool_env()


@unittest.skipUnless(all(shutil.which(x,path=ENV['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')),'Lean and Nanoda required')
class FamilyProofs(unittest.TestCase):
    def test_audit_and_tamper(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            cover.submit(cases('family_cover'),out)
            report = json.loads((out/'audit.json').read_text())
            self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
            self.assertEqual(len(report['roots']),5)
            # Replace a covering quadratic by a constant after search.
            rows = cases('family_cover')['all']
            prop,proof = cover.emit(rows,cover.plan(rows))
            corrupt = prop.replace('⟨1,0,0⟩','⟨0,0,0⟩')
            self.assertNotEqual(corrupt,prop)
            with self.assertRaisesRegex(RuntimeError,'lean failed'):
                certify({},Path(tmp)/'bad',{'FamilyCover':ROOT/'lean/FamilyCover.lean'},
                        {'bad':('Tampered',corrupt,proof)},{})

    def test_signed_search(self):
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases('power_cover'),3,Path(tmp)/'proofs')
        self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
        for key,row in report['results'].items():
            if key.startswith('control_'):
                self.assertEqual(row['status'],'UNKNOWN')
            else:
                self.assertEqual(row['status'],'PROVED',key)
                self.assertEqual(row['seed']['method'],'power_cover')
                self.assertIn(row['seed']['name'],row['used'])

    def test_escape(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            report = coverage_trial.submit([114],out)
            self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
            self.assertEqual(len(report['roots']),2)
            self.assertEqual(json.loads((out/'obligations.json').read_text())['114']['status'],
                             'UNKNOWN')
