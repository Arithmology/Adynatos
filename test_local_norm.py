"""Regression tests for the proposed changes of basis and local norm obstructions."""
from itertools import product
from pathlib import Path
import json
import shutil
import tempfile
import unittest

from research.known_cubics import local_norm
from cubic_index import claim, discriminant, plan, transform
from leanpipe import tool_env
from recheck import recheck
from norm_exclusion import obstruction, claim as refute


class LocalNorm(unittest.TestCase):
    def test_change(self):
        for poly in local_norm.BASES:
            for v in product(range(-1,2),repeat=3):
                r = transform(poly,v)
                self.assertEqual(discriminant(*r['poly']),r['det']**2*discriminant(*poly))
                for i,row in enumerate(r['forward']):
                    for j,col in enumerate(zip(*r['adj'])):
                        self.assertEqual(sum(a*b for a,b in zip(row,col)),r['det']*(i==j))

    def test_index_support(self):
        for poly,support in zip(local_norm.BASES,({2,3},{2,5},{2,3},set()),strict=True):
            rows = plan(poly)
            self.assertEqual(set(rows),support)
            for p,row in rows.items():
                self.assertNotEqual(row['det']%p,0)
                self.assertTrue(all(x%p==0 for x in row['poly']))
                self.assertNotEqual(row['poly'][2]%(p*p),0)
        self.assertIsNone(claim((0,0,10)))
        self.assertIsNone(claim((0,0,0)))
        self.assertIsNone(claim((0,0,2),radius=0))
        self.assertIsNotNone(claim((0,-1,1),radius=0))
        for bad in ((0,0,True),(1,2),(-2.0,0,3)):
            with self.assertRaises(ValueError):
                plan(bad)
        with self.assertRaises(ValueError):
            plan((0,0,2),radius=-1)

    def test_digits(self):
        self.assertEqual(obstruction((0,0,7),2),(7,1))
        self.assertEqual(obstruction((-3,0,3),2),(3,2))
        self.assertEqual(obstruction((0,0,-13),-2),(13,1))
        self.assertIsNone(refute((0,0,7),2,limit=6))
        self.assertIsNone(refute((0,0,49),2))
        self.assertIsNone(refute((0,0,7),7))
        self.assertIsNone(refute((0,0,3),4))
        self.assertIsNone(refute((-3,3,3),2))
        with self.assertRaises(ValueError):
            refute((-3,0,3),True)

    def test_represented(self):
        # The constant coefficient of the transformed polynomial is the norm.
        for poly in [(0,0,7),(-3,0,3),(0,0,3),(0,0,-13),(21,0,21)]:
            for v in product(range(-2,3),repeat=3):
                n = transform(poly,v)['poly'][2]
                for d in (1,3,7):
                    if n%d**3==0:
                        self.assertIsNone(refute(poly,n//d**3))

    def test_original_scope(self):
        cases = json.loads((local_norm.HERE/'cases.json').read_text())
        roots = local_norm.claims(cases)
        self.assertTrue(set(cases).isdisjoint(roots))
        for tag in ['primeA','primeB']:
            prop = roots[tag+'Conditional'][1]
            self.assertIn(cases[tag].removesuffix('False'),prop)
            self.assertIn('lifts E',prop)
            self.assertIn('covered E 599',prop)
        self.assertNotIn('primeCConditional',roots)
        self.assertIn('primeCSilent',roots)

    @unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                             ('lean','leanexport','nanoda_bin')), 'Lean and Nanoda required')
    def test_certificates(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            audit = local_norm.run(out)
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
            self.assertEqual(len(audit['results']),14)
            recheck(out,quiet=True)
