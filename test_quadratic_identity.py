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
# y^3 + y^2 - y = x^4 + x + 2 and y^3 + xy = x^4 + x + 4 (Table 1).
R7C3 = {'aaa': 1, 'aa': 1, 'a': -1, 'bbbb': -1, 'b': -1, '': -2}
R2C3 = {'aaa': 1, 'ab': 1, 'bbbb': -1, 'b': -1, '': -4}
# y^3 - y^2 - 2xy - 6y = x^4 - 2x - 2: for H = y - 1, three x between the cuts need a prime.
EXCLUDED = {'aaa': 1, 'aa': -1, 'ab': -2, 'a': -6, 'bbbb': -1, 'b': 2, '': 2}


def curve(poly):
    return identity.curve(poly)[3]


def at(p, x, y=0):
    if isinstance(p, list):
        return sum(c * x ** i for i, c in enumerate(p))
    return sum(c * x ** i * y ** j for (i, j), c in p.items())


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
        # The search reaches H = y + x^2 + 4 before the paper's H. Completing the square in T
        # leaves G(x) = 3x^4 + 24x^2 + 44, nonnegative but of degree four.
        F = curve(PROP6)
        plan = identity.search(F, budget=400)
        self.assertEqual(plan['H'], {(0, 1): 1, (2, 0): 1, (0, 0): 4})
        self.assertEqual((plan['d'], plan['tried'], plan['sign']['G']), (1, 359, [44, 0, 24, 0, 3]))

    def test_sign_through_the_curve(self):
        # H = 2y + x + 2 with d = 7 needs H > 0. Completing the square in T leaves
        # G(x) = 12x^2 + 32x - 64, negative for -4 < x < 4/3, and no integer point lies over
        # the five integers between.
        F = curve(R7C3)
        abc = identity.parts(F)
        self.assertIsNone(identity.linear_sign(abc, (2, [2, 1]), 32))
        sign = identity.curve_sign(F, abc, (2, [2, 1]), 32)
        self.assertEqual((sign['G'], sign['left'], sign['right']), ([-64, 32, 12], -4, 2))
        self.assertEqual((sign['below'], sign['above']), ([0, 64, 12], [48, 80, 12]))
        self.assertEqual([x for x, _ in sign['fibres']], [-3, -2, -1, 0, 1])
        plan = identity.search(F, budget=200)
        self.assertEqual((plan['H'], plan['d'], plan['tried']), ({(0, 1): 2, (1, 0): 1, (0, 0): 2}, 7, 195))
        # y^3 + y^2 - y = x^4 + x + 1 has the point (0, 1), so its fibre over 0 is not empty.
        self.assertIsNone(identity.empty_fibre(curve({**R7C3, '': -1}), 0))

    def test_sign_through_the_discriminant(self):
        # For H = y - 1, completing the square in T leaves G(x) = 4x + 3, negative at every x < 0,
        # so no cut works. On the curve F_y^2 * W = -D + K * F, and -D > 0 at every integer.
        F = curve(R2C3)
        abc = identity.parts(F)
        self.assertIsNone(identity.linear_sign(abc, (1, [-1]), 1))
        self.assertIsNone(identity.curve_sign(F, abc, (1, [-1]), 1))
        sign = identity.disc_sign(F, abc, (1, [-1]), 1)
        self.assertEqual((sign['G'], sign['left'], sign['right'], sign['cases']), ([3, 4], -1, 0, []))
        self.assertEqual(sign['above'], [432, 216, 27, 4, 216, 54, 0, 0, 27])
        for x, y in ((0, 0), (2, -3), (-5, 7), (11, 4)):
            self.assertEqual(at(sign['Fy'], x, y) ** 2 * at(sign['W'], x, y),
                             at(sign['D'], x) + at(sign['K'], x, y) * at(F, x, y))

    def test_excluded_x(self):
        # At x = -1, 0 and 1 both G and -D are negative, and no y solves the equation modulo
        # 2, 5 and 2.
        F = curve(EXCLUDED)
        plan = identity.search(F, budget=100)
        sign = plan['sign']
        self.assertEqual((plan['H'], plan['d'], plan['tried'], sign['kind']), ({(0, 1): 1, (0, 0): -1}, 1, 5, 'disc'))
        self.assertEqual((sign['left'], sign['right'], sign['cases']), (-2, 2, [[-1, 2], [0, 5], [1, 2]]))
        for x, p in sign['cases']:
            self.assertTrue(at(sign['G'], x) < 0 and at(sign['D'], x) <= 0)
            self.assertFalse(any(at(F, x, y) % p == 0 for y in range(p)))
        # With the point (1, 1), the same H no longer closes.
        self.assertIsNone(identity.search(curve({**EXCLUDED, '': 7}), budget=3000))

    def test_pair(self):
        # No single identity settles y^3 + xy = x^4 + x + 4 within 3000 candidates. Modulo 8,
        # H = y - 1 with d = 3, whose sign needs the discriminant, settles the solutions with
        # y even, and H = 2y + 4x + 3 with d = 6 settles those with y odd: the paper's pair.
        F = curve(R2C3)
        plan = identity.search(F, budget=3000)
        self.assertEqual((plan['cover'], plan['l'], plan['m'], plan['tried']), (True, 2, 8, 2693))
        self.assertEqual(plan['first']['H'], {(0, 1): 1, (0, 0): -1})
        self.assertEqual(plan['first']['sign']['kind'], 'disc')
        self.assertEqual(plan['second']['H'], {(0, 1): 2, (1, 0): 4, (0, 0): 3})
        self.assertEqual((plan['first']['d'], plan['second']['d']), (3, 6))
        parts = [(sub['H'], next(loc['rs'] for loc in sub['residues']['locs'] if loc['l'] == 2))
                 for sub in (plan['first'], plan['second'])]
        for x, y in identity.solutions(F, 8):
            self.assertTrue(any(identity.value(H, x, y, 8) in rs for H, rs in parts))
        self.assertEqual(parts[1][1], [3, 5])
        # y^3 + xy = x^4 + x has the point (0, 0): no pair closes.
        self.assertIsNone(identity.search(curve({'aaa': 1, 'ab': 1, 'bbbb': -1, 'b': -1}), budget=3000))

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

    def test_sign_and_pair(self):
        identity.BUDGET = 3000
        cases = {
            'sign': '∀ x y : ℤ, y^3+y^2-y=x^4+x+2 → False',
            'pair': '∀ x y : ℤ, y^3+x*y=x^4+x+4 → False',
            'excluded': '∀ x y : ℤ, y^3-y^2-2*x*y-6*y=x^4-2*x-2 → False',
            # Witnesses (0, 0) and (1, 1).
            'control': '∀ x y : ℤ, y^3+x*y=x^4+x → False',
            'shifted': '∀ x y : ℤ, y^3-y^2-2*x*y-6*y=x^4-2*x-7 → False',
        }
        with tempfile.TemporaryDirectory() as tmp:
            report = search(cases, 3, Path(tmp) / 'proofs')
        self.assertEqual((report['lean'], report['nanoda']), ('PASS', 'PASS'))
        results = report['results']
        for key in ('sign', 'pair', 'excluded'):
            self.assertEqual(results[key]['status'], 'PROVED')
            self.assertEqual(results[key]['seed']['method'], 'quadratic_identity')
        self.assertTrue(results['pair']['seed']['plan']['cover'])
        # The first H of the pair and the excluded curve's H take their sign from the discriminant.
        self.assertEqual(results['pair']['seed']['plan']['first']['sign']['kind'], 'disc')
        self.assertEqual(len(results['excluded']['seed']['plan']['sign']['cases']), 3)
        for key in ('control', 'shifted'):
            self.assertNotEqual(results[key]['status'], 'PROVED')
