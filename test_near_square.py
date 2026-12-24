"""Check both sides of the square restriction and the universal search."""
from itertools import product
import json
from math import gcd,isqrt,lcm
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import ROOT,search,tool_env
import local_squares
import square_tail


def polynomial(a,b,r,c):
    terms = {'bb':a,'aaaaaa':-b**3,'aaaa':-3*b*b*r,'aa':-3*b*r*r,'':-r**3-c}
    return {t:v for t,v in terms.items() if v}


class SquareSearch(unittest.TestCase):
    def test_strict_bounds(self):
        for a,b,r,c in [(1,1,3,-399),(2,8,-3,-387),(12,3,5,-293),(7,7,1,-386)]:
            p = polynomial(a,b,r,c)
            row = square_tail.plan(p)
            h = row['h']
            self.assertIsNone(square_tail.plan(p,h-1))
            self.assertEqual(square_tail.plan({t:-v for t,v in p.items()}),row)
            self.assertLess(4*abs(c),b*h*h)
            self.assertLess(4*r*r,row['A']*row['n']*h)
            with self.assertRaises(ValueError):
                square_tail.emit(p,'ab',dict(row,h=h-1))
            # Each individual congruence has a solution.
            for modulus in range(2,257):
                squares = {a*j*j%modulus for j in range(modulus)}
                self.assertTrue(any(((b*i*i+r)**3+c)%modulus in squares for i in range(modulus)))

    def test_witnesses_are_kept(self):
        for a,b,r,x,y in product([1,3,12],[1,3,12],[-3,0,1],range(-5,6),[0,2,7]):
            c = a*y*y-(b*x*x+r)**3
            self.assertIsNone(square_tail.plan(polynomial(a,b,r,c)))
        for p in [polynomial(2,3,1,-17),{'aaaaaa':-2,'bb':1},{'aaaaaa':-1,'bb':1,'ab':3}]:
            self.assertIsNone(square_tail.plan(p))

    def test_joint_witness(self):
        self.assertIsNone(local_squares.witness(lambda i:3,1,4))
        self.assertIsNone(local_squares.witness(lambda i:i,3,8,lambda i,m:False))
        i,w,m = local_squares.witness(lambda i:i+2,3,32)
        self.assertEqual(m,3*lcm(*range(1,33)))
        self.assertEqual((3*w*w-i-2)%m,0)


ENV = tool_env()


@unittest.skipUnless(all(shutil.which(x,path=ENV['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')),'Lean and Nanoda required')
class SquareProofs(unittest.TestCase):
    def test_search(self):
        cases = json.loads((ROOT/'benchmarks/square_tail.json').read_text())
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases,3,Path(tmp)/'proofs')
        self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
        for key,row in report['results'].items():
            if key.startswith('control_'):
                self.assertEqual(row['status'],'UNKNOWN')
                self.assertNotIn('seed',row)
            else:
                self.assertEqual(row['status'],'PROVED',key)
                self.assertEqual(row['seed']['method'],'square_tail')
                self.assertIn(row['seed']['name'],row['used'])


if __name__=='__main__':
    unittest.main()
