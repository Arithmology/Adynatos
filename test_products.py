"""Exercise the product rule and both sides of the factor change of variables."""
from math import gcd
import json
from pathlib import Path
import sys
import unittest

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'engine'))
from prove import run
from check import check


class ProductTests(unittest.TestCase):
    def setUp(self):
        self.items=json.loads((ROOT/'products.json').read_text())

    def test_examples(self):
        for key,p in self.items.items():
            r=run(p)
            wanted=not key.startswith('witness')
            self.assertEqual(r['status'],'IMPOSSIBLE' if wanted else 'UNKNOWN')
            self.assertEqual(check(p,r['tree'],{}),wanted)

    def test_altered_certificates(self):
        p=self.items['linear_offset']
        cert=run(p)['tree']
        for field in ('offset','margin'):
            corrupt=cert[field][:]
            corrupt[-1]+=1
            with self.assertRaises(ValueError):
                check(p,{**cert,field:corrupt},{})
        for field in ('cofactor','common'):
            with self.assertRaises(ValueError):
                check({**p,field:2},cert,{})
        with self.assertRaises(ValueError):
            check(self.items['witness_1_1_4'],cert,{})

    def test_real_factorizations(self):
        for a in range(1,11):
            for b in range(1,11):
                for L in range(1,11):
                    c=a+b+L
                    n=a*b*c
                    m=n
                    while m%2==0:
                        m//=2
                    p=dict(kind='product',product=[n],offset=[L],common=gcd(a,b,c),cofactor=m,min=1)
                    self.assertEqual(run(p)['status'],'UNKNOWN',(a,b,c))

    def test_inverse(self):
        for a in range(1,11):
            for b in range(1,11):
                for s in range(1,11):
                    c=a+b+2*s
                    x,y,z=s+b,s+a,-s-a-b
                    self.assertEqual(x**3+y**3+z**3,s**3-3*a*b*c)
                    self.assertEqual((x+y,-x-z,-y-z),(c,a,b))


if __name__=='__main__':
    unittest.main()
