"""Global consequences with exact witness restrictions and independent kernel replay."""
import shutil
import tempfile
import unittest
from pathlib import Path

from theorems import power_transport, search, split_norm, tool_env


class Transport(unittest.TestCase):
    def test_signed_content(self):
        for degree in (3,4):
            for scale in (-11,7):
                terms = {'a'*degree:2**degree, 'b'*degree:3**degree, 'c'*degree:-1}
                poly = {t:scale*c for t,c in terms.items()}
                plan = power_transport.search(poly)
                self.assertEqual(plan['degree'],degree)
                self.assertEqual(plan['scale'],scale)
        for poly in ({'aaa':1,'bbb':1,'ccc':-2}, {'aaaa':1,'bbbb':1,'cccc':1},
                     {'aa':1,'bb':1,'cc':-1}, {'aab':1,'bbb':1,'ccc':-1}):
            self.assertIsNone(power_transport.search(poly))

    def test_symbol_guards(self):
        # The displayed triple (-2,1,-1) satisfies the local conditions but
        # 7 itself divides the constant and the norm. It must not be cancelled.
        poly = {'aaa':1,'bbb':1,'ccc':-14,'':-7}
        self.assertTrue(split_norm.forced(poly,'abc',{'aa':1,'ab':-1,'bb':1},{'a':1,'b':-1}))
        self.assertIsNone(split_norm.search(poly,'abc'))
        self.assertIsNone(split_norm.search({'aaa':1,'bbb':1,'ccc':-2,'':-1}, 'abc'))
        self.assertIsNone(split_norm.binomial({'':11,'aaa':21}))
        self.assertIsNone(split_norm.binomial({'':11,'aab':22}))
        self.assertIsNone(split_norm.binomial({'':11,'aaa':22,'bbb':1}))

    @unittest.skipUnless(all(shutil.which(x,path=tool_env()['PATH']) for x in
                             ('lean','leanexport','nanoda_bin')), 'Lean and Nanoda required')
    def test_transport(self):
        cases = {
            'cubic':'∀ a b c : ℤ, a^3+b^3=c^3 → a≠0 → b≠0 → c≠0 → False',
            'fourth':'∀ a b c : ℤ, 81*a^4=16*b^4+c^4 → a≠0 → b≠0 → c≠0 → False',
            'unequal':'∀ a b c d : ℤ, a^6+(b*c)^3=27*d^3 → a≠0 → b≠0 → c≠0 → d≠0 → False',
            'norm':'∀ a b c : ℤ, 15*(a^2-a*b+b^2)*(a^2+b^2)=1+2*c^3 → False',
            'sixth':'∀ z x y : ℤ, 17*(x^3+y^3)=11+22*z^6 → False',
            # Witnesses (0,1,1), (1,1,1), (-2,1,-1), (1,0,0).
            'zero':'∀ a b c : ℤ, a^3+b^3=c^3 → b≠0 → c≠0 → False',
            'two':'∀ a b c : ℤ, a^3+b^3=2*c^3 → a≠0 → b≠0 → c≠0 → False',
            'badPrime':'∀ a b c : ℤ, a^3+b^3=7+14*c^3 → False',
            'parity':'∀ a b c : ℤ, a^3+b^3=1+2*c^3 → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            audit = search(cases,3,Path(tmp)/'proofs')
        self.assertEqual((audit['lean'], audit['nanoda']), ('PASS','PASS'))
        for key,row in audit['results'].items():
            if key in ('zero','two','badPrime','parity'):
                self.assertEqual(row['status'],'UNKNOWN',key)
                continue
            self.assertEqual(row['status'],'PROVED',key)
            method = 'split_norm' if key in ('sixth','norm') else 'power_transport'
            self.assertEqual(row['seed']['method'],method,key)
            self.assertIn(row['seed']['name'],row['used'],key)
