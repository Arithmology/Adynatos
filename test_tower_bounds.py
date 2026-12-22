"""Numerical boundaries and theorem scopes for product and enlarged lattices."""
import json
from math import factorial
from pathlib import Path
import shutil
import tempfile
import unittest

from research.known_cubics import tower
from class_coverage import cutoff
from leanpipe import tool_env
from tower_bounds import bound, claim
from recheck import recheck


class TowerBounds(unittest.TestCase):
    def test_strict_bound(self):
        for params,n in zip(tower.FIELDS,[48550,10486,305],strict=True):
            d,b = bound(*params)
            self.assertEqual(b,n)
            for i in range(5):
                self.assertLess((400**i*factorial(9))**2*abs(d),((b+1)*314**i*9**9)**2)
            self.assertGreaterEqual((400**4*factorial(9))**2*abs(d),(b*314**4*9**9)**2)

    def test_column_index(self):
        d,_ = bound((0,0,2),5)
        self.assertEqual(d,19683000**2)
        self.assertEqual(d,243000**2*3**8)
        self.assertEqual(cutoff(9,4,d//3**8),599)
        self.assertGreater(cutoff(9,4,d//3**6),599)

    def test_degenerate(self):
        self.assertIsNone(claim((0,0,0),-2))
        self.assertIsNone(claim((0,0,2),0))
        for bad,m in [((0,0,True),3),((1,2),-1),((0,0,2),4.5)]:
            with self.assertRaises(ValueError):
                bound(bad,m)

    def test_scope(self):
        cases = json.loads((tower.local.HERE/'cases.json').read_text())
        roots = tower.claims(cases)
        self.assertTrue(set(cases).isdisjoint(roots))
        for tag in ('primeA','primeB'):
            prop = roots[tag+'TowerReduction'][1]
            self.assertTrue(prop.endswith(cases[tag]))
            for condition in ['Linked E','covered E 599']:
                self.assertIn(condition,prop)
            self.assertNotIn('minkowskiNormBound',prop)
            self.assertNotIn('Single',prop)
        self.assertIn('minkowskiNormBound',roots['size'][1])
        self.assertNotIn('primeCTowerReduction',roots)
        self.assertIn('primeCSilent',roots)

    @unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                             ('lean','leanexport','nanoda_bin')), 'Lean and Nanoda required')
    def test_certificates(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            audit = tower.run(out)
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
            self.assertEqual(len(audit['results']),7)
            recheck(out,quiet=True)
