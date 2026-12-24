"""Quadratic identities H*T = U^2 + d*V^2 on cubic curves in y, found from the equation alone."""
from pathlib import Path
import shutil
import tempfile
import unittest

from theorems import search, tool_env
import quadratic_identity as identity

# y^3 - y = x^4 + 2x - 2 (Grechuk and Go, Proposition 6), with y = a and x = b.
PROP6 = {'aaa': 1, 'a': -1, 'bbbb': -1, 'b': -2, '': 2}
# y^3 + y = x^4 + x + 4 (Proposition 7).
PROP7 = {'aaa': 1, 'a': 1, 'bbbb': -1, 'b': -1, '': -4}


def curve(poly):
    return identity.curve(poly)[3]


class Certificates(unittest.TestCase):
    def test_shape(self):
        x, y, sigma, F = identity.curve({k: -c for k, c in PROP6.items()})
        self.assertEqual((x, y, sigma), ('b', 'a', -1))
        self.assertEqual(F, curve(PROP6))
        # A Mordell curve has no quartic, and two cubes leave no variable of degree 4.
        self.assertIsNone(identity.curve({'aaa': 1, 'bb': -1, '': -17}))
        self.assertIsNone(identity.curve({'aaa': 1, 'bbb': 1, '': -5}))

    def test_paper_numbers(self):
        # The Bezout constants and the swept primes the paper reports for its own H.
        F = curve(PROP6)
        plan = identity.certificate(F, identity.parts(F), (1, [-2, -2], [3, 0, 4]), [1])
        self.assertEqual((plan['d'], plan['kappa'], plan['N'], plan['bad']), (1, 1, 1216, [19]))
        self.assertEqual((plan['U'], plan['V']), ([0, 12, -2, 8, 1], [-4, 0, 2, 2]))
        F = curve(PROP7)
        plan = identity.certificate(F, identity.parts(F), (1, [1], [5, 4, 2]), [3])
        self.assertEqual((plan['d'], plan['kappa'], plan['N'], plan['bad']), (3, 4, 1190, [5, 17]))

    def test_found_from_the_equation(self):
        F = curve(PROP6)
        plan = identity.search(F, budget=20000)
        self.assertEqual(plan['H'], {(0, 2): 1, (1, 1): -2, (0, 1): -2, (2, 0): 4, (0, 0): 3})
        self.assertEqual(plan['d'], 1)

    def test_screen_keeps_the_true_d(self):
        F = curve(PROP6)
        r = identity.norm(identity.parts(F), (1, [-2, -2], [3, 0, 4]))
        table = identity.table()
        self.assertIn(1, table.members(identity.allowed(r, table)))

    def test_soluble_curve(self):
        # y^3 - y = x^4 + 2x has the point (0, 0): Proposition 6's H no longer closes.
        F = curve({'aaa': 1, 'a': -1, 'bbbb': -1, 'b': -2})
        self.assertIsNone(identity.certificate(F, identity.parts(F), (1, [-2, -2], [3, 0, 4]),
                                               identity.table().ds))
        self.assertIsNone(identity.search(F, budget=2000))


@unittest.skipUnless(all(shutil.which(x, path=tool_env()['PATH']) for x in
                         ('lean', 'leanexport', 'nanoda_bin')), 'requires both proof checkers')
class IdentityProofs(unittest.TestCase):
    def setUp(self):
        self.budget = identity.BUDGET
        identity.BUDGET = 20000

    def tearDown(self):
        identity.BUDGET = self.budget

    def test_proposition_six(self):
        cases = {
            'prop6': '∀ x y : ℤ, y^3-y=x^4+2*x-2 → False',
            # Witness (0, 0).
            'control': '∀ x y : ℤ, y^3-y=x^4+2*x → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases, 3, Path(tmp) / 'proofs')
        self.assertEqual((report['lean'], report['nanoda']), ('PASS', 'PASS'))
        self.assertEqual(report['results']['prop6']['status'], 'PROVED')
        self.assertEqual(report['results']['prop6']['seed']['method'], 'quadratic_identity')
        self.assertNotEqual(report['results']['control']['status'], 'PROVED')
