"""Checks for the general additive solver and the signed-to-factor mapping."""
from pathlib import Path
import json
import sys
import unittest

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'engine'))
from prove import run
from check import check


class AdditiveTests(unittest.TestCase):
    def setUp(self):
        self.items=json.loads((ROOT/'balances.json').read_text())

    def test_examples(self):
        for key,p in self.items.items():
            r=run(p)
            wanted=not key.startswith('witness')
            self.assertEqual(r['status'],'IMPOSSIBLE' if wanted else 'UNKNOWN',key)
            self.assertEqual(check(p,r['tree'],{}),wanted)

    def test_mutations(self):
        p=self.items['quadratic']
        with self.assertRaises(ValueError):
            check(p,dict(rule='balance',modulus=2),{})
        with self.assertRaises(ValueError):
            check(self.items['witness_at_1'],run(p)['tree'],{})
        for label in ('assigned_3','assigned_13'):
            q=self.items[label]
            with self.assertRaises(ValueError):
                check(q,dict(rule='assignment',limit=0),{})
        with self.assertRaises(ValueError):
            check(self.items['witness_2_3_7'],dict(rule='assignment',limit=10),{})

    def test_true_assignments(self):
        for h in range(1,11):
            for R in range(1,11):
                for b in range(1,11):
                    a=h*R
                    L=h+b
                    c=a+b+L
                    for r in (R,c):
                        p=dict(kind='assignment',offset=L,divisor=r,quotient=a*b*c//r)
                        self.assertEqual(run(p)['status'],'UNKNOWN',(a,b,c,r))

    def test_true_balances(self):
        for t in range(-5,5):
            for a in range(-5,5):
                for b in range(-5,5):
                    n=a*b*(a+b+1+2*t*t)-t**3
                    p=dict(kind='balance',offset=[1,0,2],product=[n,0,0,1],moduli=[2,3,4,5,7,9,13])
                    self.assertEqual(run(p)['status'],'UNKNOWN',(a,b,t))

    def test_exact_inverse(self):
        for a in range(-5,5):
            for b in range(-5,5):
                for t in range(-5,5):
                    x,y,z=3*t+a,3*t+b,-3*t-a-b
                    self.assertEqual((x+y+z,-y-z,-x-z),(3*t,a,b))
                    self.assertEqual(x**3+y**3+z**3,3*(9*t**3-a*b*(a+b+6*t)))


if __name__=='__main__':
    unittest.main()
