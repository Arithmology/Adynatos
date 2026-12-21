"""Quadratic divisors over unrestricted integers and nearby soluble equations."""
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import search, tool_env
import quadratic_divisor as divisor


class DivisorSearch(unittest.TestCase):
    def test_jacobi(self):
        for n in range(1,17,2):
            for x in range(n):
                self.assertFalse(divisor.negative_symbol(x*x%n,n))
        self.assertTrue(divisor.negative_symbol(-1,15))
        self.assertFalse(divisor.negative_symbol(-1,9))
        self.assertFalse(divisor.negative_symbol(3,15))
        self.assertFalse(divisor.negative_symbol(-1,2))

    def test_signs_and_witnesses(self):
        # Both factors can be negative, so a signed residue alone is insufficient.
        for x in range(-5,6):
            for y in range(-4,5):
                c = y*y-x**3
                poly = {'aaa':1,'bb':-1}
                if c:
                    poly[''] = c
                self.assertIsNone(divisor.search(poly,'ab'),(x,y))
        # A negative square coefficient and a square factor in the radicand.
        plan = divisor.search({'aaa':1,'bb':-1,'':-17},'ab')
        self.assertEqual((plan['rad'],plan['b'],plan['m']),(-16,-4,16))
        self.assertEqual(plan['classes'],[3,7])

    def test_signed_modulus(self):
        plan = divisor.search({'aaa':1,'bb':-1,'':-6},'ab')
        self.assertEqual(plan['b'],2)
        self.assertEqual(plan['classes'],[3,5])
        self.assertIsNone(divisor.discover([['^',['var',0],12]]))


@unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')), 'requires both proof checkers')
class DivisorProofs(unittest.TestCase):
    def test_transfer(self):
        cases = {
            'cubic': '∀ x y : ℤ, x^3=y^2+17 → False',
            'reversed': '∀ u v : ℤ, v^2=u^3-9 → False',
            'signed': '∀ x y z : ℤ, 2+x^2+2*y+x^2*y-2*y^2+z^2=0 → False',
            # Witnesses (3,3), (2,0), and (0,0,0).
            'control_cubic': '∀ x y : ℤ, x^3=y^2+18 → False',
            'control_reversed': '∀ u v : ℤ, v^2=u^3-8 → False',
            'control_signed': '∀ x y z : ℤ, x^2+2*y+x^2*y-2*y^2+z^2=0 → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases,3,Path(tmp)/'proofs')
        self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
        for key,row in report['results'].items():
            if key.startswith('control_'):
                self.assertEqual(row['status'],'UNKNOWN',key)
                self.assertNotIn('seed',row)
            else:
                self.assertEqual(row['status'],'PROVED',key)
                self.assertEqual(row['seed']['method'],'quadratic_divisor')
                self.assertIn(row['seed']['name'],row['used'])
