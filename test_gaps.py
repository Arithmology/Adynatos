"""Regression checks for the unbounded square-gap search. No third-party dependencies."""
import json
from pathlib import Path
import sys
import unittest

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'engine'))
from prove import run
from check import check


class SquareGapTests(unittest.TestCase):
    def setUp(self):
        self.items=json.loads((ROOT/'rays.json').read_text())

    def test_examples(self):
        expected={'quadratic','sparse_quartic','sextic','shared_divisor'}
        for key,p in self.items.items():
            r=run(p)
            self.assertEqual(r['status'],'IMPOSSIBLE' if key in expected else 'UNKNOWN')
            self.assertEqual(check(p,r['tree'],{}),key in expected)

    def test_altered_certificates(self):
        p=self.items['shared_divisor']
        cert=run(p)['tree']
        for field,bad in [('order',2),('cutoff',1),('centre',[0,0,2])]:
            with self.assertRaises(ValueError):
                check(p,{**cert,field:bad},{})
        with self.assertRaises(ValueError):
            check(self.items['square_at_three'],cert,{})

    def test_constructed_solutions(self):
        for x in range(1,21):
            for y in range(1,21):
                b=[y*y-x**4-5*x**2-x,1,5,0,1]
                p=dict(kind='polynomial',A=[1],B=b,min=1)
                self.assertEqual(run(p)['status'],'UNKNOWN',(x,y))


if __name__=='__main__':
    unittest.main()
