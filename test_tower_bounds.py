"""Numerical boundaries and prime-power coverage in linked towers."""
import json
from math import factorial
from pathlib import Path
import shutil
import tempfile
import unittest

from research.known_cubics import tower
from class_coverage import cutoff
from leanpipe import tool_env
from pure_order import primes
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
            self.assertEqual(prop,tower.local.TOWER+' Check.Principal.Linked E → '+cases[tag])
            self.assertNotIn('covered E 599',prop)
            self.assertNotIn('minkowskiNormBound',prop)
            self.assertNotIn('Single',prop)
        self.assertIn('minkowskiNormBound',roots['size'][1])
        self.assertNotIn('primeCTowerReduction',roots)
        self.assertIn('primeCSilent',roots)

        self.assertEqual(roots['coverage'][1],tower.local.TOWER+
                         ' Check.Principal.Linked E → Check.Principal.covered E 599')
        ordinary = roots['ordinary'][1]
        self.assertIn('p^r ≤ 599 → ¬p ∣ 15 → Check.Principal.marked E I 0',ordinary)
        self.assertNotIn('exceptionalClasses',ordinary)

    def test_repeated_primes(self):
        def counts(p,d=2,e=10):
            return tuple(sum((t**3-a)%p==0 for t in range(p)) for a in (d,e))
        repeated = {p:counts(p) for p in primes(599) if p*p<=599 and 15%p}
        self.assertEqual(repeated,{2:(1,1),7:(0,0),11:(1,1),13:(0,0),
                                   17:(1,1),19:(0,0),23:(1,1)})
        # A check for all primes would fail, even though first powers are covered.
        self.assertNotIn(counts(31),[(1,1),(0,0)])
        self.assertEqual(counts(7,2,7),(0,1))

    def test_inverse_norms(self):
        # The four signed absolute norms give admissible cofactors.
        for value,p,f,q,n in [(-768,3,1,2,8),(363,3,1,11,2),
                              (-2285,5,1,457,1),(-7775,5,2,311,1)]:
            self.assertEqual(abs(value),p**f*q**n)
            self.assertIn(q,primes(599))
            self.assertLessEqual(q**n,599)
            self.assertNotEqual(15%q,0)
        self.assertFalse(any((i*i-2*i-1)%5==0 for i in range(5)))

    @unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                             ('lean','leanexport','nanoda_bin')), 'Lean and Nanoda required')
    def test_certificates(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            audit = tower.run(out)
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
            self.assertEqual(len(audit['results']),9)
            status = json.loads((out/'obligations.json').read_text())
            self.assertEqual(status,dict(cubic_refutations=[],remaining=['linked tower']))
            recheck(out,quiet=True)
