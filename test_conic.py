"""Quadratic forms with a varying discriminant."""
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import conic, search, tool_env


class ConicSearch(unittest.TestCase):
    def test_change_of_square(self):
        # The first reduction need not have the right character.
        choices = list(conic.characters({'':4,'aa':4},{'aa':2,'a':-1,'':2},'a'))
        self.assertIn((-3,3,{'a':2,'':-2},{'':24}),choices)

    def test_shared_factor(self):
        d = {'aa':1,'':2}
        self.assertIsNone(conic.combine(d,d))
        # At a=1 the factors are 3 and 6. Their product is 3²+3².
        self.assertIsNone(conic.search({'aaaa':1,'aa':7,'':10,'bb':-1,'cc':-1},'abc'))

    def test_witnesses(self):
        for x in range(-3,4):
            for y in range(-2,3):
                # z=1 is a solution, including when a quadratic coefficient vanishes.
                k = -x*x-2*x*x*y-y*y-x
                poly = {'aa':1,'aab':2,'bb':1,'acc':1}
                if k:
                    poly[''] = k
                self.assertIsNone(conic.search(poly,'abc'),(x,y))


@unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')), 'requires both proof checkers')
class ConicProofs(unittest.TestCase):
    def test_transfer(self):
        # Each control sets the right side to the value at (1,1,1).
        forms = {
            'mixed': ('3+3*y+x*y+x^2*y-y^2+y*z+z^2',9),
            'scale': ('1+x-x^2+y^2-x^2*y^2+z+z^2',3),
            'even': ('2+x^2+2*x^2*y+y^2+x*z^2',7),
            'sign': ('1+2*x+x^3+x*y+x*y^2-2*z^2',4),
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
            self.assertEqual(row['seed']['method'],'conic')
            self.assertIn(row['seed']['name'],row['used'])
            control = report['results']['control_'+key]
            self.assertEqual(control['status'],'UNKNOWN',key)
            self.assertNotIn('seed',control)
