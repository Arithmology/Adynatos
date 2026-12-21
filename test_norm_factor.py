"""Products of factors represented by a binary quadratic form."""
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import search, tool_env
import norm_factor as norm


class NormSearch(unittest.TestCase):
    def test_even_divisor(self):
        poly = {'':6,'aa':2,'abb':-1,'bb':1,'cc':1}
        plan = norm.refined(poly,'abc')
        self.assertEqual(plan['d'],{'a':1,'':-1})
        self.assertEqual(plan['cases'],[(1,7),(4,7),(8,5),(8,7)])
        # With no constant term the origin is a solution.
        del poly['']
        self.assertIsNone(norm.refined(poly,'abc'))

    def test_shifted_factors(self):
        # x=6, y=15 gives x*(x²+3)=y²+9. Both factors share 3.
        self.assertIsNone(norm.shifted({'aaa':1,'a':3,'':-9,'bb':-1},'ab'))
        # With x=2 mod 8 the two divisors 1-x and 1+x cover opposite signs.
        plan = norm.shifted({'aaa':1,'a':-5,'':-5,'bb':-1},'ab')
        self.assertEqual(plan['rs'],[2])
        self.assertCountEqual([a['d'] for a in plan['shifts']],[{'a':1,'':1},{'a':-1,'':1}])

    def test_shared_prime(self):
        # Both factors vanish at x=0 modulo 3. A shared prime is possible.
        d,e = {'aa':1,'':3},{'aa':1,'':-3}
        self.assertIsNone(norm.exceptions(-1,1,6,d,e,'a'))
        self.assertIsNone(norm.exceptions(-1,3,1,{'aa':1,'':1},e,'a'))
        self.assertEqual(norm.exceptions(-1,1,6,{'aa':1,'':1},e,'a'),
                         ([2,3],[(3,0)]))

    def test_residue_dependent_factor(self):
        poly = {'':1,'b':4,'ab':1,'aab':1,'bb':-1,'cc':2}
        plan = norm.search(poly,'abc')
        self.assertEqual((plan['a'],plan['m']),(2,8))
        self.assertEqual((plan['ds'],plan['es']),([5],[5]))
        for side in ('d','e'):
            self.assertTrue(any(norm.value(plan[side],{'a':r})%8!=5 for r in plan['rs']))

    def test_witnesses(self):
        for x in range(-3,4):
            for y in range(-2,3):
                k = x**4-y*y-1
                poly = {'aaaa':-1,'bb':1,'cc':1}
                if k:
                    poly[''] = k
                self.assertIsNone(norm.search(poly,'abc'),(x,y,1))
        self.assertIsNone(norm.discover([['^',['var',0],12]]))


@unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')), 'requires both proof checkers')
class NormProofs(unittest.TestCase):
    def test_transfer(self):
        cases = {
            'shifted': '∀ x y z : ℤ, 21+y^2+z^2+x^2*y=2*x^2 → False',
            'shared': '∀ x y z : ℤ, 2+x^3*y+y^2+z^2=0 → False',
            'alternating': '∀ u v w : ℤ, 1+4*v+(u-1)*v+(u-1)^2*v-v^2+2*w^2=0 → False',
            'even': '∀ x y : ℤ, y^2=x^3+2*x-6 → False',
            'paired': '∀ x y : ℤ, x^3-5*x-5=y^2 → False',
            'refined': '∀ x y z : ℤ, x^3+y^2+z^2-x*y*z+4*y*z=11 → False',
            # Witnesses (0,0,0), (1,-1,0) and (1,0,0).
            'control_shifted': '∀ x y z : ℤ, y^2+z^2+x^2*y=2*x^2 → False',
            'control_shared': '∀ x y z : ℤ, x^3*y+y^2+z^2=0 → False',
            'control_alternating': '∀ u v w : ℤ, 4*v+(u-1)*v+(u-1)^2*v-v^2+2*w^2=0 → False',
            # Witnesses (2,2) and (-1,0).
            'control_even': '∀ x y : ℤ, y^2=x^3+2*x-8 → False',
            'control_paired': '∀ x y : ℤ, x^3-5*x-4=y^2 → False',
            # Witness (2,1,1).
            'control_refined': '∀ x y z : ℤ, x^3+y^2+z^2-x*y*z+4*y*z=12 → False',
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
                self.assertEqual(row['seed']['method'],'norm_factor')
                if key in ('even','paired'):
                    self.assertIn('shifts',row['seed']['plan'])
                if key=='refined':
                    self.assertEqual(row['seed']['plan']['cases'],[(1,5),(3,7)])
                self.assertIn(row['seed']['name'],row['used'])
