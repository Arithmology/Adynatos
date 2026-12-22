"""Finite witness coverage, transfer across orders, and primitive boundary checks."""
from itertools import product
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import pure_order as pure, search, tool_env


class PureOrder(unittest.TestCase):
    def test_paired_lifts(self):
        for d,e,h,n in ((2,10,15,97),(3,6,3,31),(6,2,3,47)):
            primes = {p for p in pure.primes(n) if h%p}
            for order,rows in zip((d,e),pure.paired_lifts(d,e,h,n)):
                expected = {(p,t) for p in primes for t in range(p) if (t**3-order)%p==0}
                self.assertEqual({(p,t) for p,t,_,_,_ in rows},expected)
                for p,t,a,b,c in rows:
                    self.assertEqual(pure.norm(order,a,b,c),p)
                    self.assertEqual((a+t*b+t*t*c)%p,0)
                primes = {p for p,t in expected}
        self.assertIsNone(pure.paired_lifts(2,10,15,97,limit=1))
        self.assertEqual(pure.paired_lifts(2,10,30,5),([],[]))

    def test_tables(self):
        for d in (3,6):
            order = pure.order(d)
            table = {(p,t) for p,t,_,_,_ in order['rows']}
            expected = {(p,t) for p in pure.primes(6*d) for t in range(p) if (t**3-d)%p==0}
            self.assertEqual(table,expected)
            for p,t,a,b,c in order['rows']:
                self.assertEqual(pure.norm(d,a,b,c),p)
                self.assertEqual((a+b*t+c*t*t)%p,0)
            u,v,w = order['unit']
            self.assertEqual((pure.norm(d,u,v,w),v%3,w%3),(1,0,0))
        self.assertIsNone(pure.table(12))
        self.assertIsNone(pure.order(7))

    def test_coverage(self):
        for d,m in [(6,10),(3,7),(6,11)]:
            plan = pure.obstruction(d,m)
            a,b,c = plan['box']
            for x,y,z in product(range(-a,a+1),range(-b,b+1),range(-c,c+1)):
                self.assertNotEqual(pure.norm(d,x,y,3*z),m)
        # 1^3 + 6*1^3 = 7 and 1^3 + 3*1^3 = 4.
        self.assertIsNone(pure.obstruction(6,7))
        self.assertIsNone(pure.obstruction(3,4))
        self.assertIsNone(pure.search({'aaa':3,'bbb':4,'bcc':5}))
        self.assertIsNone(pure.search({'aaa':3,'bbb':4,'ccc':5,'':1}))

    @unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                             ('lean','leanexport','nanoda_bin')), 'Lean and Nanoda required')
    def test_transfer(self):
        cases = {
            'ternary':'∀ x y z : ℤ, 3*x^3+4*y^3+5*z^3=0 → z≠0 → False',
            'earlierDescent':'∀ a b c : ℤ, a^3+3*b^3=7*c^3 → c≠0 → False',
            'changedOrder':'∀ a b c : ℤ, a^3+3*b^3=13*c^3 → c≠0 → False',
            'degreeSix':'∀ a b c : ℤ, 7*a^6+42*b^3=77*c^3 → c≠0 → False',
            'fixedScale':'∀ x y : ℤ, 3*x^3+4*y^3=1715 → False',
            'affine':'∀ x y : ℤ, 3*x^3+4*y^3=5 → False',
            # The zero triple and (1,1,1) respectively.
            'zero':'∀ x y z : ℤ, 3*x^3+4*y^3+5*z^3=0 → False',
            'represented':'∀ x y z : ℤ, x^3+6*y^3=7*z^3 → z≠0 → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            audit = search(cases,3,Path(tmp)/'proofs')
        self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
        for key,row in audit['results'].items():
            if key in ('zero','represented'):
                self.assertEqual(row['status'],'UNKNOWN',key)
            else:
                self.assertEqual(row['status'],'PROVED',key)
                if key=='affine':
                    self.assertTrue(any('reject mod 7 ' in route for route in row['used']))
                    continue
                method = 'dilation' if key=='earlierDescent' else 'pure_order'
                self.assertEqual(row['seed']['method'],method,key)
                self.assertIn(row['seed']['name'],row['used'],key)
