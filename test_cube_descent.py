"""Verify descent on new coefficients, including the zero-denominator boundary."""
import shutil
import tempfile
import unittest
from pathlib import Path

from theorems import cube_descent, search, tool_env


class CubeDescent(unittest.TestCase):
    def test_recognition(self):
        for k in (131,137,25,121):
            plan = cube_descent.search({'aaa':-6*k,'bbb':6,'ccc':-6})
            self.assertEqual((plan['z'],plan['k'],plan['scale']),('a',k,6))
        for k in (2,7,8,9,17,20,28,125):
            self.assertIsNone(cube_descent.search({'aaa':1,'bbb':1,'ccc':-k}))
        self.assertIsNone(cube_descent.search({'aaa':1,'bbb':1,'ccc':-5,'abc':1}))

    @unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                             ('lean','leanexport','nanoda_bin')),'Lean and Nanoda required')
    def test_descent(self):
        cases = {
            'prime':'x^3+y^3=131*z^3 → z≠0',
            'square':'x^3+y^3=121*z^3 → z≠0',
            'scaled':'4*x^3+4*y^3=20*z^3 → z≠0',
            'reverse':'11*(x^3-y^3)=z^3 → z≠0',
            # Witnesses (1,1,1), (2,-1,1) and (1,-1,0).
            'two':'x^3+y^3=2*z^3 → z≠0',
            'seven':'x^3+y^3=7*z^3 → z≠0',
            'zero':'x^3+y^3=131*z^3',
        }
        statements = {k:f'∀ x y z : ℤ, {v} → False' for k,v in cases.items()}
        with tempfile.TemporaryDirectory() as tmp:
            audit = search(statements,3,Path(tmp)/'proofs')
        self.assertEqual((audit['lean'],audit['nanoda']),('PASS','PASS'))
        for k,row in audit['results'].items():
            if k in ('two','seven','zero'):
                self.assertEqual(row['status'],'UNKNOWN',k)
            else:
                self.assertEqual(row['status'],'PROVED',k)
                self.assertEqual(row['seed']['method'],'cube_descent')
                self.assertIn(row['seed']['name'],row['used'])
