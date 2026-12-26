"""Reductions between equations, and the chains the engine builds from what the methods read."""
from pathlib import Path
import random
import shutil
import tempfile
import types
import unittest
from unittest import mock

from theorems import search, tool_env
import compose
import jump
import quadratic_identity as identity
import registry

ENV = tool_env()
TOOLS = ('lean', 'leanexport', 'nanoda_bin')

# y^3 + y^2 + xy = x^4 + 1 (Grechuk and Go, Table 1) as their certificates repository writes
# it, after y -> -y: x^4 + xy + y^3 - y^2 + 1 = 0, with x = a and y = b.
MIRRORED = {'aaaa': 1, 'ab': 1, 'bbb': 1, 'bb': -1, '': 1}
# 2y^3 - y = x^4 - 4 with y = a and x = b: no curve of the paper, and not monic in y.
DOUBLED = {'aaa': 2, 'a': -1, 'bbbb': -1, '': 4}
ORDER = ('jump', 'dilation', 'quotient', 'exhaustive', 'forced', 'square_tail', 'power_gap',
         'quadratic_divisor', 'norm_factor', 'power_cover', 'quadratic_gap', 'root_obstruction',
         'cubic', 'integrality', 'cube_descent', 'power_transport', 'split_norm', 'pure_order',
         'product_rules', 'conic', 'reductions', 'eliminate', 'divisor_cover', 'coupled',
         'paired_forms', 'quadratic_identity')


def record(poly, letters='ab'):
    return [compose.tree(poly, {v: i for i, v in enumerate(letters)})]


class Registry(unittest.TestCase):
    def test_order(self):
        self.assertEqual(tuple(m.name for m in registry.METHODS), ORDER)
        self.assertEqual([m.name for m in registry.TYPED], ['quadratic_identity'])

    def test_first(self):
        asked = []

        def method(name, seed, reads=''):
            def discover(polynomials, *rest):
                asked.append((name, len(rest)))
                if reads == 'trace':
                    rest[0].append('tried')
                return seed
            return registry.Method(name, types.SimpleNamespace(discover=discover), reads)

        gap = method('power_gap', dict(plan=dict(nonneg=True)))
        cover = method('power_cover', dict(plan='cover'))
        table = (method('dilation', None, 'trace'), method('quotient', None, 'divides'), gap,
                 method('norm_factor', dict(plan='late')), cover)
        rec = dict(id='k', polynomials=[], divides=[])
        with mock.patch.multiple(registry, METHODS=table, BY_NAME={m.name: m for m in table},
                                 power_cover=cover.module):
            traces = {}
            # A power gap marked nonneg gives way to a power cover, and no later method runs.
            self.assertEqual(registry.first(rec, traces, None), (cover, dict(plan='cover')))
            self.assertEqual(asked, [('dilation', 1), ('quotient', 1), ('power_gap', 0), ('power_cover', 0)])
            self.assertEqual(traces, {'dilation': {'k': ['tried']}})
            # Without a cover the power gap stays.
            cover.module.discover = lambda polynomials: None
            self.assertEqual(registry.first(rec, {}, None)[0], gap)
            gap.module.discover = lambda polynomials: None
            self.assertEqual(registry.first(rec, {}, None)[1], dict(plan='late'))

    def test_search_key(self):
        x, y, sigma, F = identity.curve(MIRRORED)
        self.assertEqual((x, y, sigma), ('a', 'b', 1))
        flip = lambda v: identity.curve(compose.mirror(MIRRORED, v)['image'])[3]
        self.assertEqual(identity.search_key(flip('a')), identity.search_key(F))
        self.assertNotEqual(identity.search_key(flip('b')), identity.search_key(F))
        # The reason: every linear H has alpha > 0, and its beta(x) comes with beta(-x).
        linear = set()
        for cand in identity.candidates(6):
            if len(cand) == 2:
                linear.add((cand[0], tuple(cand[1])))
        self.assertTrue(all(alpha > 0 for alpha, _ in linear))
        mirrored = {(alpha, tuple(c * (-1) ** i for i, c in enumerate(beta))) for alpha, beta in linear}
        self.assertEqual(mirrored, linear)


class Reductions(unittest.TestCase):
    def test_lifts(self):
        for poly, scaled in ((MIRRORED, []), (DOUBLED, ['a']), ({'aaa': 4, 'ab': 3, 'bbbb': -2, 'b': 5, '': 1}, ['a', 'b']),
                             ({'aaa': -9, 'aab': 2, 'bbc': 1, 'cc': 7}, ['a', 'c'])):
            steps = list(compose.images(poly, False))
            self.assertEqual([s['variable'] for s in steps if s['kind'] == 'scale'], scaled)
            self.assertEqual([(s['kind'], s['variable']) for s in compose.images(poly, True)],
                             [('mirror', v) for v in sorted({v for t in poly for v in t})])
            for step in steps:
                v, back = step['variable'], step['factor']
                self.assertEqual(jump.substitute(step['image'], {v: {v: back}}),
                                 {t: step['multiplier'] * c for t, c in poly.items()})

    def test_scaling(self):
        step = compose.scaling({'aaa': 4, 'ab': 1, 'bbbb': -2, '': 1}, 'a')
        self.assertEqual((step['factor'], step['multiplier']), (2, 2))
        self.assertEqual(step['image'], {'aaa': 1, 'ab': 1, 'bbbb': -4, '': 2})
        # An odd coefficient of y^2 rules out Y = 2y, and a negative leading one changes the sign.
        self.assertEqual(compose.scaling({'aaa': 4, 'aa': 1, 'bbbb': -1}, 'a')['factor'], 4)
        step = compose.scaling({'aaa': -2, 'a': 1, 'bbbb': 1}, 'a')
        self.assertEqual((step['multiplier'], step['image']), (-4, {'aaa': 1, 'a': -2, 'bbbb': -4}))
        # The least b: 512 = 2^9 divides b^6 from b = 4 on.
        self.assertEqual([compose.least_root(a, n) for a, n in ((512, 6), (27, 6), (72, 2), (97, 3), (1, 5))],
                         [4, 3, 12, 97, 1])
        self.assertEqual(compose.scaling({'aa': 2, 'bbbbbb': -512, 'bbbb': 576, 'bb': -216, '': 120}, 'b')['factor'], 4)
        # Monic, a mixed leading term, a variable of degree one and a huge coefficient have none.
        for poly, v in ((MIRRORED, 'b'), ({'aaab': 2, 'bbbb': 1, '': 1}, 'a'), ({'a': 3, 'bb': 1}, 'a'),
                        ({'aaa': 10 ** 9, 'b': 1}, 'a')):
            self.assertIsNone(compose.scaling(poly, v))

    def test_scaling_is_least(self):
        rng = random.Random(7)
        for _ in range(400):
            n = rng.choice((2, 3, 4))
            a = rng.choice((2, 3, 4, 6, 8, 9, 12, 18, 27, 36)) * rng.choice((1, -1))
            poly = {'a' * n: a}
            for k in range(n):
                for other in ('', 'b', 'bb'):
                    if rng.random() < 0.5:
                        poly['a' * k + other] = rng.randint(-12, 12) or 5
            step = compose.scaling(poly, 'a')
            fits = [b for b in range(1, abs(a) + 1) if b ** n % a == 0
                    and all((b ** n // a) * c % b ** t.count('a') == 0 for t, c in poly.items())]
            self.assertEqual(step['factor'], fits[0])
            self.assertEqual(step['image']['a' * n], 1)
            self.assertTrue(all(b % fits[0] == 0 for b in fits))

    def test_mirror_chain(self):
        # Direct search has no identity for this writing. After y -> -y it is the seventh candidate.
        self.assertIsNone(identity.search(identity.curve(MIRRORED)[3], budget=300))
        seed = compose.discover(record(MIRRORED), registry.TYPED)
        plan = seed['plan']
        self.assertEqual((seed['method'], seed['poly'], seed['variables'], seed['args']),
                         ('compose', MIRRORED, 'ab', [0, 1]))
        self.assertEqual(plan['steps'], [dict(kind='mirror', variable='b', factor=-1, multiplier=1)])
        self.assertEqual((plan['seed']['method'], plan['seed']['plan']['tried']), ('quadratic_identity', 7))
        plan['seed']['name'] = 'AdynatosStep0'
        prop, proof = compose.emit(seed['poly'], seed['variables'], plan)
        self.assertEqual(prop, '∀ a b : ℤ, ((1)*a*a*a*a + (1)*a*b + (1)*b*b*b + (-1)*b*b + (1) : ℤ) = 0 → False')
        self.assertEqual(proof, 'intro a b eq\nexact AdynatosStep0 ((1)*a) ((-1)*b) '
                                '(by linear_combination (1) * eq)')

    def test_scale_chain(self):
        self.assertIsNone(identity.curve(DOUBLED))
        plan = compose.discover(record(DOUBLED), registry.TYPED)['plan']
        self.assertEqual(plan['steps'], [dict(kind='scale', variable='a', factor=2, multiplier=4)])
        self.assertEqual(plan['image'], {'aaa': 1, 'a': -2, 'bbbb': -4, '': 16})
        self.assertEqual((plan['multiplier'], plan['arguments']), (4, [{'a': 2}, {'b': 1}]))

    def test_soluble_curves_have_no_chain(self):
        # x = y = 1 solves both: the constant is shifted. Every image is searched and none closes.
        with mock.patch.object(identity, 'BUDGET', 300):
            self.assertIsNone(compose.discover(record(dict(MIRRORED, **{'': -2})), registry.TYPED))
            self.assertIsNone(compose.discover(record({t: c for t, c in DOUBLED.items() if t}), registry.TYPED))
        # Nothing typed reads a conic, so no reduction is tried.
        with mock.patch.object(registry.BY_NAME['quadratic_identity'].module, 'search') as searched:
            self.assertIsNone(compose.discover(record({'aa': 2, 'bb': -1, '': -3}), registry.TYPED))
            searched.assert_not_called()


@unittest.skipUnless(all(shutil.which(x, path=ENV['PATH']) for x in TOOLS),
                     'requires Lean, leanexport and Nanoda')
class LiveComposition(unittest.TestCase):
    def test_composed_proofs(self):
        cases = {
            'mirrored': '∀ x y : ℤ, x^4+x*y+y^3-y^2+1 = 0 → False',
            'doubled': '∀ x y : ℤ, 2*y^3-y = x^4-4 → False',
            # x = y = 1 solves each control.
            'mirrored_control': '∀ x y : ℤ, x^4+x*y+y^3-y^2+1 = 3 → False',
            'doubled_control': '∀ x y : ℤ, 2*y^3-y = x^4 → False',
        }
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(identity, 'BUDGET', 3000):
            report = search(cases, 3, Path(tmp)/'proofs')
        self.assertEqual((report['lean'], report['nanoda']), ('PASS', 'PASS'))
        rows = report['results']
        self.assertEqual({k: r['status'] for k, r in rows.items()},
                         dict(mirrored='PROVED', doubled='PROVED',
                              mirrored_control='UNKNOWN', doubled_control='UNKNOWN'))
        for key, kind in (('mirrored', 'mirror'), ('doubled', 'scale')):
            seed = rows[key]['seed']
            self.assertEqual((seed['method'], [s['kind'] for s in seed['plan']['steps']]), ('compose', [kind]))
            self.assertIn(seed['name'], rows[key]['used'])
            self.assertIn(seed['plan']['seed']['name'], {'AdynatosStep0', 'AdynatosStep1', 'AdynatosStep2'})


if __name__ == '__main__':
    unittest.main()
