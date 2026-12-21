"""Check both sides of the square restriction and the universal search."""
from itertools import product
import json
from math import gcd,isqrt,lcm
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import ROOT,search,tool_env
from pilots.three_cubes import square_families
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

    def test_progressions(self):
        self.assertIsNone(square_families.find(4))
        for k in [*json.loads((ROOT/'targets.json').read_text()),282]:
            row = square_families.find(k)
            K,d,s,z,q,w,M,G,t = (row[key] for key in ('K','d','s','z','q','w','M','G','t'))
            self.assertEqual(abs(K),k)
            self.assertEqual(M,lcm(*range(1,257)))
            self.assertEqual(d,t**3+K)
            self.assertEqual(4*d*(z+2*t),3*s*s+9*t**4)
            self.assertEqual(d*q,z**3+K)
            self.assertEqual(gcd(q,d),1)
            self.assertEqual((4*q-d*d-3*w*w)%(3*M),0)
            self.assertNotEqual(isqrt((4*q-d*d)//3)**2,(4*q-d*d)//3)
            self.assertEqual((18*G*s*z*z*row['inv'])%d,1)
            self.assertEqual((d*row['mu'])%(3*M),1)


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

    def test_unbounded(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/'proofs'
            square_families.submit([114,282],out)
            audit = json.loads((out/'audit.json').read_text())
            self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
            self.assertEqual(len(audit['roots']),2)
            goals = json.loads((out/'obligations.json').read_text())
            self.assertEqual([goals[k]['status'] for k in ('114','282')],['UNKNOWN','UNKNOWN'])


if __name__=='__main__':
    unittest.main()
