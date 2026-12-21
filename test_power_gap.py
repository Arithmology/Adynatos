"""Power-gap search, strict boundaries, sign hypotheses and checked composition."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import ROOT,power_gap as gap,search,tool_env
from jump import add


class PowerGapTests(unittest.TestCase):
    def test_denominators_and_congruence(self):
        # 4y² = (2x²+2x+9)²+x+2.
        p = {'aa':2,'a':2,'':9}
        poly = add(gap.power(p,2),{'a':1,'':2,'bb':-4})
        row = gap.plan(poly)
        self.assertEqual((row['L'],row['p'],row['nonneg']),(2,p,['a']))
        self.assertEqual(row,gap.plan({t:-v for t,v in poly.items()}))
        with self.assertRaises(ValueError):
            gap.emit(poly,'ab',dict(row,L=1))
        with self.assertRaises(ValueError):
            gap.emit(poly,'ba',row)
        p = {'aa':1,'bb':3,'':5}
        poly = add(gap.power(p,3),{'aa':2,'bb':-2,'':1,'ccc':-1})
        row = gap.plan(poly)
        self.assertEqual((row['sign'],row['g'],row['nonneg']),(0,2,[]))
        self.assertIsNone(gap.plan(add(poly,{'':-1})))

    def test_boundaries(self):
        # At x=0 both adjacent powers and the center must remain possible.
        for n in range(2,9):
            f = gap.power({'a':1,'':5},n)
            for y in [4,5,6]:
                self.assertIsNone(gap.plan(add(f,{'':y**n-5**n,'b'*n:-1})))
            self.assertIsNotNone(gap.plan(add(f,{'':1,'b'*n:-1})))
        self.assertIsNone(gap.plan({'aaaa':2,'bb':-1,'':1}))
        self.assertIsNone(gap.plan({'aaaa':1,'bb':-1,'ab':1,'':1}))

    def test_tail(self):
        # y²=x⁴+9 has a solution at zero. Only the shifted range is covered.
        poly = {'aaaa':1,'bb':-1,'':9}
        self.assertIsNone(gap.tail(poly,'a',2))
        shift,translated,cert = gap.tail(poly,'a',3)
        self.assertEqual(shift,3)
        self.assertEqual(translated[''],3**4+9)
        self.assertEqual(cert['nonneg'],['a'])


ENV = tool_env()


@unittest.skipUnless(all(shutil.which(x,path=ENV['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')),'Lean and Nanoda required')
class PowerGapProofs(unittest.TestCase):
    def test_benchmark(self):
        cases = json.loads((ROOT/'benchmarks/power_gap.json').read_text())
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases,3,Path(tmp)/'proofs')
        self.assertEqual((report['lean'],report['nanoda']),('PASS','PASS'))
        for key,row in report['results'].items():
            if key.startswith('control_'):
                self.assertEqual(row['status'],'UNKNOWN',key)
            else:
                self.assertEqual(row['status'],'PROVED',key)
                # The scaled example now gets a stronger proof for both signs.
                method = 'power_cover' if key=='scaled' else 'power_gap'
                self.assertEqual(row['seed']['method'],method)
                self.assertIn(row['seed']['name'],row['used'])
        signed = report['results']['control_signed']
        self.assertTrue(signed['seed']['plan']['nonneg'])


if __name__=='__main__':
    unittest.main()
