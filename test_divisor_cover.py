"""Joint coverage by square congruences and norm factors."""
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import divisor_cover as cover, search, tool_env


class DivisorCoverSearch(unittest.TestCase):
    def test_scale_and_lift(self):
        # The divisor a-2 must contain a square of three before cancelling it.
        poly = {'':6,'aa':1,'aaa':1,'bb':-1,'abc':1,'cc':-1}
        plan = cover.search(poly,'abc')
        self.assertEqual(len(plan['steps']),2)
        self.assertIn((9,[2]),plan['tables'])
        step = next(s for s in plan['steps'] if s['l']==3)
        self.assertIsNone(cover.obstruction(step,'a',5,16,1))
        self.assertEqual(step['d'],{'a':1,'':-2})

    def test_opposite_signs(self):
        poly = {'':6,'aa':1,'aaa':1,'bb':1,'abc':1,'cc':1}
        plan = cover.search(poly,'abc')
        self.assertEqual(plan['middle'],[0])
        # Preserve both shifted congruences but allow a=0, b=3, c=1.
        # The constant changes by -16 and the coefficient of a² by four.
        self.assertIsNone(cover.search({**poly,'aa':5,'':-10},'abc'))

    def test_witnesses(self):
        for x in range(-2,3):
            for y in range(-2,3):
                # z=1, including both zeros of the discriminant.
                k = -x*x-x**3-y*y-x*y-1
                if k:
                    p = {'':k,'aa':1,'aaa':1,'bb':1,'abc':1,'cc':1}
                    self.assertIsNone(cover.search(p,'abc'),(x,y))


@unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')), 'requires both proof checkers')
class DivisorCoverProofs(unittest.TestCase):
    def test_transfer(self):
        # The control right sides evaluate the same forms at (1,1,1).
        forms = {
            'pair': ('1+x^2+2*y+x^2*y+y^2*z+y*z^2',7),
            'quadratic': ('2+x^2+y^2+x^2*y^2+x*z^2',6),
            'mixed': ('1+2*x^2*y+13*y*z+z^2',17),
        }
        cases = {prefix+key:f'∀ x y z : ℤ, {expr}={rhs} → False'
                 for key,(expr,value) in forms.items()
                 for prefix,rhs in [('',0),('control_',value)]}
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases,3,Path(tmp)/'proofs')
        self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
        for key in forms:
            row = report['results'][key]
            self.assertEqual(row['status'],'PROVED',key)
            self.assertEqual(row['seed']['method'],'divisor_cover')
            self.assertIn(row['seed']['name'],row['used'])
            control = report['results']['control_'+key]
            self.assertEqual(control['status'],'UNKNOWN',key)
            self.assertNotIn('seed',control)
