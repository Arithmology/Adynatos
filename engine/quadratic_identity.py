"""Quadratic identities H*T = U^2 + d*V^2 on cubic curves in y.

Grechuk and Go (arXiv:2610.18916, Section 2) settle curves
y^3 + a(x)*y^2 + b(x)*y + c(x) = 0 with an identity H*T = U^2 + d*V^2 that holds on
the curve, where U and V depend on x alone. If the Jacobi symbol of -d at H, with the
primes of 2d removed, is -1 at every integer point, some prime p with symbol -1 divides
H, T, U and V. A Bezout identity E*U + G*V = N leaves finitely many p, and a sweep modulo
each one finds no common zero.

The search enumerates H = q*y + R(x) and positive semidefinite H = q*y^2 + B(x)*y + C(x)
by height. For each H it computes the norm r(x) of H on the curve, keeps the squarefree
d built from the primes up to 13 for which no simple root of r modulo a small prime is
inert, reads the residue classes of H at the primes of 2d, and only then solves
kappa*r = U^2 + d*V^2 exactly.

For d > 0, H must be positive. When completing the square in T leaves a remainder that is
negative for some x, the proof cuts x on both sides and shows that the curve has no point
over each x between the cuts. An identity whose classes give the symbol -1 at only part of
the solutions modulo a power of one prime settles that part, and two whose parts cover
every solution settle the curve.
"""
import cmath
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod
from operator import mul as mul_

import dilation
import exhaustive
import jump
from quadratic_divisor import negative_symbol

NS = 'Adynatos.QuadraticIdentity'
MEM = 'simp only [List.mem_cons, List.not_mem_nil, or_false]'
BUDGET = 150000      # candidates H tried per curve
LIMIT_P = 400        # largest prime swept in Lean
UNITS = (2, 3, 5, 7, 11, 13)
SCREEN = [p for p in range(3, 400) if all(p % q for q in range(2, isqrt(p) + 1))]


# Univariate polynomials over Q: coefficient lists, lowest degree first, no trailing zeros.
def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def add(p, q, s=1):
    r = [0] * max(len(p), len(q))
    for i, c in enumerate(p):
        r[i] += c
    for i, c in enumerate(q):
        r[i] += s * c
    return trim(r)


def mul(p, q):
    if not p or not q:
        return []
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return trim(r)


def scale(p, c):
    return trim([c * a for a in p])


def peval(p, x):
    v = 0
    for c in reversed(p):
        v = v * x + c
    return v


def divmod_(p, q):
    p = [Fraction(c) for c in p]
    out = [Fraction(0)] * max(len(p) - len(q) + 1, 0)
    while p and len(p) >= len(q):
        c = p[-1] / q[-1]
        k = len(p) - len(q)
        out[k] = c
        for i, b in enumerate(q):
            p[i + k] -= c * b
        p = trim(p)
    return trim(out), p


def monic(p):
    return [Fraction(c) / p[-1] for c in p]


def pgcd(a, b):
    a, b = trim(a), trim(b)
    while b:
        a, b = b, divmod_(a, b)[1]
    return monic(a) if a else []


def ext_gcd(a, b):
    """g, s, t with s*a + t*b = g and g monic."""
    r0, r1 = trim([Fraction(c) for c in a]), trim([Fraction(c) for c in b])
    s0, s1, t0, t1 = [Fraction(1)], [], [], [Fraction(1)]
    while r1:
        q, r = divmod_(r0, r1)
        r0, r1 = r1, r
        s0, s1 = s1, add(s0, mul(q, s1), -1)
        t0, t1 = t1, add(t0, mul(q, t1), -1)
    lead = r0[-1]
    return [c / lead for c in r0], [c / lead for c in s0], [c / lead for c in t0]


def deriv(p):
    return trim([i * c for i, c in enumerate(p)][1:])


def squarefree(p):
    """Yun's algorithm: (monic factor, multiplicity) pairs."""
    p = monic(trim(p))
    out = []
    if len(p) <= 1:
        return out
    a = pgcd(p, deriv(p))
    b = divmod_(p, a)[0]
    d = add(divmod_(deriv(p), a)[0], deriv(b), -1)
    i = 1
    while len(b) > 1:
        a = pgcd(b, d)
        b = divmod_(b, a)[0]
        d = add(divmod_(d, a)[0], deriv(b), -1)
        if len(a) > 1:
            out.append((a, i))
        i += 1
    return out


# Polynomials in x and y: {(i, j): c} for c*x^i*y^j.
def b_add(p, q, s=1):
    r = dict(p)
    for k, c in q.items():
        r[k] = r.get(k, 0) + s * c
    return {k: c for k, c in r.items() if c}


def b_mul(p, q):
    r = {}
    for (i, j), a in p.items():
        for (k, l), b in q.items():
            r[(i + k, j + l)] = r.get((i + k, j + l), 0) + a * b
    return {k: c for k, c in r.items() if c}


def b_x(p):
    return {(i, 0): c for i, c in enumerate(p) if c}


def as_y(p):
    """Coefficients in y, each a polynomial in x."""
    cs = [[] for _ in range(max((j for _, j in p), default=-1) + 1)]
    for (i, j), c in p.items():
        cs[j] = add(cs[j], [0] * i + [c])
    return cs


def from_y(cs):
    return {(i, j): c for j, cf in enumerate(cs) for i, c in enumerate(cf) if c}


def value(p, x, y, m):
    return sum(c * pow(x, i, m) * pow(y, j, m) for (i, j), c in p.items()) % m


def reduce_y(num, F):
    """Quotient and remainder of num by F, which is monic of degree 3 in y."""
    n = as_y(num)
    f = as_y(F)
    q = [[] for _ in range(max(len(n) - 3, 0))]
    for j in range(len(n) - 1, 2, -1):
        c = n[j]
        if c:
            q[j - 3] = c
            for i in range(4):
                n[j - 3 + i] = add(n[j - 3 + i], mul(c, f[i]), -1)
    return from_y(q), from_y(n[:3])


# The curve.
def curve(poly):
    """(x, y, sigma, F) with F = sigma*poly = y^3 + a(x)*y^2 + b(x)*y + c(x), deg c = 4."""
    vs = sorted({v for t in poly for v in t})
    if len(vs) != 2:
        return None
    for yv in vs:
        xv = vs[1] if yv == vs[0] else vs[0]
        F = {}
        for t, c in poly.items():
            k = (t.count(xv), t.count(yv))
            F[k] = F.get(k, 0) + c
        F = {k: c for k, c in F.items() if c}
        top = [(k, c) for k, c in F.items() if k[1] >= 3]
        if len(top) != 1 or top[0][0] != (0, 3) or abs(top[0][1]) != 1:
            continue
        if max(i for i, _ in F) > 4 or (4, 0) not in F:
            continue
        sigma = top[0][1]
        return xv, yv, sigma, {k: sigma * c for k, c in F.items()}
    return None


def search_key(F):
    """A name for the curve F that it shares with F(-x, y), which the search treats alike.

    The candidates H are closed under x -> -x, so both curves have the same identities at
    the same heights. They are not closed under y -> -y: a linear H = alpha*y + beta(x) is
    tried with alpha > 0 only, so F(x, -y) is another search."""
    mirrored = {(i, j): c * (-1) ** i for (i, j), c in F.items()}
    return min(tuple(sorted(F.items())), tuple(sorted(mirrored.items())))


def parts(F):
    cs = as_y(F)
    return cs[2], cs[1], cs[0]


def norm(abc, cand):
    """r(x) with H*T0 = r on the curve, for H = alpha*y + beta or q*y^2 + B*y + C."""
    a, b, c = abc
    if len(cand) == 2:
        alpha, beta = cand
        t0 = add(add(scale(b, alpha * alpha), scale(mul(a, beta), -alpha)), mul(beta, beta))
        return add(mul(beta, t0), scale(c, -alpha ** 3))
    q, B, C = cand
    L = add(add(scale(b, q * q), scale(C, -q)), add(scale(mul(a, B), -q), mul(B, B)))
    M = add(add(scale(c, q * q), scale(mul(a, C), -q)), mul(B, C))
    return add(add(scale(mul(M, M), q), scale(mul(mul(B, L), M), -1)), mul(C, mul(L, L)))


def cofactor_T0(abc, cand):
    a, b, _ = abc
    if len(cand) == 2:
        alpha, beta = cand
        t1 = add(scale(a, alpha * alpha), scale(beta, -alpha))
        t0 = add(add(scale(b, alpha * alpha), scale(mul(a, beta), -alpha)), mul(beta, beta))
        return from_y([t0, t1, [alpha * alpha]])
    q, B, C = cand
    L = add(add(scale(b, q * q), scale(C, -q)), add(scale(mul(a, B), -q), mul(B, B)))
    M = add(add(scale(abc[2], q * q), scale(mul(a, C), -q)), mul(B, C))
    S = from_y([add(scale(a, q), B, -1), [q]])
    inner = from_y([add(mul(B, L), scale(M, -q)), scale(L, q)])
    return b_add(b_x(mul(L, L)), b_mul(S, inner))


def as_H(cand):
    if len(cand) == 2:
        return b_add({(0, 1): cand[0]}, b_x(cand[1]))
    q, B, C = cand
    return b_add(b_add({(0, 2): q}, from_y([[], B])), b_x(C))


# Norm forms kappa*r = U^2 + d*V^2.
def roots(p):
    p = [complex(c) for c in trim(p)]
    n = len(p) - 1
    if n < 1:
        return []
    p = [c / p[-1] for c in p]
    radius = 1 + max(abs(c) for c in p[:-1])
    z = [radius * 0.5 * cmath.exp(2j * cmath.pi * (k + 0.25) / n) for k in range(n)]
    dp = [k * p[k] for k in range(1, n + 1)]
    for _ in range(500):
        worst = 0
        for i in range(n):
            dv = peval(dp, z[i])
            if dv == 0:
                z[i] += 1e-6
                continue
            ratio = peval(p, z[i]) / dv
            s = sum(1 / (z[i] - z[j]) for j in range(n) if j != i and z[i] != z[j])
            off = ratio / (1 - ratio * s)
            z[i] -= off
            worst = max(worst, abs(off) / max(1, abs(z[i])))
        if worst < 1e-14:
            break
    return z


def rational(z, den=10 ** 6, tol=1e-6):
    if abs(z.imag) > tol * max(1, abs(z)):
        return None
    fr = Fraction(z.real).limit_denominator(den)
    return fr if abs(fr - z.real) <= tol * max(1, abs(z.real)) else None


def square_class(fr, bound=10 ** 4):
    """The squarefree integer in the square class of a nonzero rational, if it is small."""
    n = fr.numerator * fr.denominator
    sign, n, out, f = (-1 if n < 0 else 1), abs(n), 1, 2
    while f * f <= n and f < 2000:
        while n % (f * f) == 0:
            n //= f * f
        if n % f == 0:
            out *= f
            n //= f
        f += 1
    if n > 1 and isqrt(n) ** 2 != n:
        out *= n
    return sign * out if out <= bound else None


def integral_form(r, A, ur, vr, d):
    lc = Fraction(r[-1])
    U, V = scale(mul(A, ur), lc), scale(mul(A, vr), lc)
    den = 1
    for c in U + V:
        den = lcm(den, Fraction(c).denominator)
    U, V = [int(Fraction(c) * den) for c in U], [int(Fraction(c) * den) for c in V]
    kappa = lc * den * den
    if kappa.denominator != 1:
        return None
    kappa = int(kappa)
    g = 0
    for c in U + V:
        g = gcd(g, c)
    f = 2
    while f <= g:
        if g % f == 0 and kappa % (f * f) == 0:
            U, V, kappa, g = [c // f for c in U], [c // f for c in V], kappa // (f * f), g // f
        elif g % f == 0:
            g //= f
        else:
            f += 1
    if add(mul(U, U), scale(mul(V, V), d)) != scale(r, kappa):
        return None
    return kappa, d, trim(U), trim(V)


def norm_forms(r, limit=12):
    """Every (kappa, d, U, V) with kappa*r = U^2 + d*V^2 that a split of the roots shows."""
    if len(r) < 2:
        return []
    A, Q = [Fraction(1)], [Fraction(1)]
    for f, e in squarefree(r):
        A = mul(A, [Fraction(1)] if e < 2 else _power(f, e // 2))
        if e % 2:
            Q = mul(Q, f)
    nq = len(Q) - 1
    if nq % 2 or nq == 0 or nq > limit:
        return []
    zs = roots(Q)
    found = {}
    for S in combinations(range(nq), nq // 2):
        if 0 not in S:
            continue
        M, Mp = [1], [1]
        for i in range(nq):
            if i in S:
                M = mul(M, [-zs[i], 1])
            else:
                Mp = mul(Mp, [-zs[i], 1])
        u = [(a + b) / 2 for a, b in zip(M, Mp)]
        delta = [(a - b) / 2 for a, b in zip(M, Mp)]
        ur = [rational(c) for c in u]
        if any(c is None for c in ur):
            continue
        j = max(range(len(delta)), key=lambda k: abs(delta[k]))
        if abs(delta[j]) < 1e-9:
            continue
        t = rational(delta[j] ** 2, den=10 ** 8)
        if not t:
            continue
        sf = square_class(t)
        if sf is None or -sf == -1:
            continue
        d = -sf
        vr = [rational(c / cmath.sqrt(-d)) for c in delta]
        if any(c is None for c in vr):
            continue
        if trim(add(mul(ur, ur), scale(mul(vr, vr), d))) != trim(Q):
            continue
        form = integral_form(r, A, ur, vr, d)
        if form:
            found.setdefault((d, tuple(form[2]), tuple(form[3])), form)
    return list(found.values())


def _power(p, n):
    out = [Fraction(1)]
    for _ in range(n):
        out = mul(out, p)
    return out


# Residue classes of H at the primes of 2d.
_SOLUTIONS = {}


def solutions(F, m):
    key = (frozenset(F.items()), m)
    if key not in _SOLUTIONS:
        _SOLUTIONS[key] = [(x, y) for x in range(m) for y in range(m) if value(F, x, y, m) == 0]
    return _SOLUTIONS[key]


def valuation(n, l):
    v = 0
    while n % l == 0:
        n //= l
        v += 1
    return v


def levels(F, H, l, c, bound):
    """Every level l^e <= bound at which the classes fix v_l(H) and H/l^v modulo l^c."""
    out = []
    e = c
    while l ** e <= bound:
        m = l ** e
        rs = sorted({value(H, x, y, m) for x, y in solutions(F, m)})
        if not rs:
            return None
        if all(r and valuation(r, l) + c <= e for r in rs):
            groups = sorted({(valuation(r, l), (r // l ** valuation(r, l)) % l ** c) for r in rs})
            out.append(dict(l=l, c=c, m=m, rs=rs, groups=[list(g) for g in groups]))
        e += 1
    return out


def odd_primes(n):
    return [q for q in range(3, abs(n) + 1, 2) if abs(n) % q == 0 and all(q % r for r in range(3, q, 2))]


def crt(pairs):
    x, m = 0, 1
    for r, n in pairs:
        x, m = x + m * (((r - x) * pow(m, -1, n)) % n), m * n
    return x % m


def _primes(d):
    """The primes read, the modulus of the symbol and whether 2 splits, for this d."""
    split = (-d) % 8 == 1
    primes = odd_primes(d) if split else [2] + odd_primes(d)
    cs = [1 if l != 2 else (3 if d % 2 == 0 else 2) for l in primes]
    return primes, cs, (abs(d) if split else 4 * abs(d)), split


def _combo(d, k, split, locs, pick):
    """The stripped factor s and the residues of H/s modulo k for one group at each prime,
    when they fix the symbol -1."""
    s = prod(loc['l'] ** v for loc, (v, _) in zip(locs, pick))
    parts = []
    for loc, (v, u) in zip(locs, pick):
        mod = loc['l'] ** loc['c']
        parts.append(((u * pow(s // loc['l'] ** v, -1, mod)) % mod, mod))
    r0 = crt(parts) if parts else 0
    rs = [r0 % k] if d > 0 else sorted({r0 % k, (-r0) % k})
    if split:
        good = all(gcd(r, k) == 1 and negative_symbol(r, k) for r in rs)
    else:
        good = all(gcd(r, k) == 1 and negative_symbol(-d, r) for r in rs)
    return dict(pick=[list(g) for g in pick], s=s, rs=rs) if good else None


def residue_plan(F, H, d, bound2=64, bound_odd=81, deepest=False):
    """Classes of H at the primes of 2d that fix J(-d | H with those primes removed) = -1.

    When -d = 1 mod 8 the prime 2 splits, J(-d | n) depends on n mod |d| alone for every
    n > 0 and only the odd primes of d are read."""
    primes, cs, k, split = _primes(d)
    options = []
    for l, c in zip(primes, cs):
        found = levels(F, H, l, c, bound2 if l == 2 else bound_odd)
        if not found:
            return None
        options.append(found[-1:] if deepest else found)
    best = None
    for locs in product(*options):
        cost = sum(loc['m'] ** 2 for loc in locs)
        if best is not None and cost >= best[0]:
            continue
        combos = []
        for pick in product(*[loc['groups'] for loc in locs]):
            combo = _combo(d, k, split, locs, pick)
            if combo is None:
                break
            combos.append(combo)
        else:
            best = (cost, dict(k=k, split=split, locs=list(locs), combos=combos))
    return best[1] if best else None


def top_level(l, bound2=64, bound_odd=81):
    m, bound = l, (bound2 if l == 2 else bound_odd)
    while m * l <= bound:
        m *= l
    return m


def point_groups(F, H, l, c, m):
    """H modulo m at each solution of F modulo m, with its group where m fixes it."""
    e = 0
    while l ** e < m:
        e += 1
    out = []
    for x, y in solutions(F, m):
        r = value(H, x, y, m)
        v = valuation(r, l) if r else e
        out.append((r, (v, (r // l ** v) % l ** c) if v + c <= e else None))
    return out


def partial_plans(F, H, d, bound2=64, bound_odd=81):
    """Plans that fix the symbol -1 on part of the solutions modulo one prime power.

    At each prime l of 2d in turn the other primes must fix their groups at every
    solution. A group of H at l is kept when every choice of groups at the other primes
    gives the symbol -1, and the plan covers the solutions modulo the largest power of l
    within the bound whose group is kept."""
    primes, cs, k, split = _primes(d)
    options = [levels(F, H, l, c, bound2 if l == 2 else bound_odd) or [] for l, c in zip(primes, cs)]
    deep = [found[-1] if found else None for found in options]
    out = []
    for i, (l, c) in enumerate(zip(primes, cs)):
        if any(loc is None for j, loc in enumerate(deep) if j != i):
            continue
        m = top_level(l, bound2, bound_odd)
        pts = point_groups(F, H, l, c, m)
        good = []
        for g in sorted({g for _, g in pts if g}):
            locs = [dict(l=l, c=c, groups=[list(g)]) if j == i else loc for j, loc in enumerate(deep)]
            if all(_combo(d, k, split, locs, pick) for pick in product(*[loc['groups'] for loc in locs])):
                good.append(g)
        keep = set(good)
        bits = sum(1 << n for n, (_, g) in enumerate(pts) if g in keep)
        if bits and bits != (1 << len(pts)) - 1:
            out.append(dict(d=d, i=i, l=l, c=c, m=m, n=len(pts), bits=bits, good=good, deep=deep,
                            options=options, k=k, split=split))
    return out


def branch_plan(part, m, rs, groups):
    """The residue plan of one side of a pair: the kept classes modulo m at l, and at each
    other prime the cheapest level at which every choice still gives the symbol -1."""
    def good(locs):
        return all(_combo(part['d'], part['k'], part['split'], locs, pick)
                   for pick in product(*[loc['groups'] for loc in locs]))
    locs = list(part['deep'])
    locs[part['i']] = dict(l=part['l'], c=part['c'], m=m, rs=rs, groups=groups)
    for j, found in enumerate(part['options']):
        if j != part['i']:
            locs[j] = next(loc for loc in found if good(locs[:j] + [loc] + locs[j + 1:]))
    combos = [_combo(part['d'], part['k'], part['split'], locs, pick)
              for pick in product(*[loc['groups'] for loc in locs])]
    return dict(k=part['k'], split=part['split'], locs=locs, combos=combos, given=part['l'])


# Signs, Bezout and the finishing sweep.
def positivity(H):
    """H >= 0 everywhere: 4q*H = (2q*y + B)^2 + D(x) with D semidefinite."""
    hs = as_y(H)
    if len(hs) != 3 or len(hs[2]) != 1 or hs[2][0] <= 0:
        return None
    q, B, C = hs[2][0], hs[1], hs[0]
    D = add(scale(C, 4 * q), mul(B, B), -1)
    if (len(D) == 1 and D[0] >= 0) or (len(D) == 3 and D[2] > 0 and D[1] ** 2 <= 4 * D[2] * D[0]):
        return dict(kind='quadratic', q=q, B=B, D=D)
    return None


def linear_sign(abc, cand, kappa):
    """kappa*T0 >= 0 at integer points: 4*alpha^2*T0 = (2*alpha^2*y + t1)^2 + G(x)."""
    if len(cand) != 2 or kappa <= 0:
        return None
    a, b, _ = abc
    alpha, beta = cand
    t1 = add(scale(a, alpha * alpha), scale(beta, -alpha))
    t0 = add(add(scale(b, alpha * alpha), scale(mul(a, beta), -alpha)), mul(beta, beta))
    G = add(scale(t0, 4 * alpha * alpha), mul(t1, t1), -1)
    if not G or (len(G) == 1 and G[0] >= 0):
        return dict(kind='linear', alpha=alpha, t1=t1, G=G, k=None)
    if len(G) != 3 or G[2] <= 0:
        return None
    k = (-G[1]) // (2 * G[2])
    if peval(G, k) < 0 or peval(G, k + 1) < 0:
        return None
    return dict(kind='linear', alpha=alpha, t1=t1, G=G, k=k)


def taylor(p, x0, s=1):
    """Coefficients of p(x0 + s*t) in t."""
    out = []
    for c in reversed(p):
        out = add(mul(out, [x0, s]), [c])
    return out


def empty_fibre(F, x0, limit=200):
    """A prime modulo which F(x0, y) has no root, so no integer point lies over x0."""
    for p in range(2, limit):
        if is_prime(p) and all(value(F, x0, y, p) for y in range(p)):
            return p
    return None


def curve_sign(F, abc, cand, kappa, reach=64, window=40):
    """kappa*T0 >= 0 at integer points, through the curve where G is negative.

    With 4*alpha^2*T0 = (2*alpha^2*y + t1)^2 + G(x), the coefficients of G(x1 + t) and of
    G(x2 - t) are nonnegative, so G >= 0 for x >= x1 and for x <= x2. Every x strictly
    between them has a prime modulo which the curve has no point over x."""
    if len(cand) != 2 or kappa <= 0:
        return None
    a, b, _ = abc
    alpha, beta = cand
    t1 = add(scale(a, alpha * alpha), scale(beta, -alpha))
    t0 = add(add(scale(b, alpha * alpha), scale(mul(a, beta), -alpha)), mul(beta, beta))
    G = add(scale(t0, 4 * alpha * alpha), mul(t1, t1), -1)
    if len(G) < 2 or len(G) % 2 == 0 or G[-1] <= 0:
        return None
    right = next((x for x in range(-reach, reach + 1) if min(taylor(G, x)) >= 0), None)
    left = next((x for x in range(reach, -reach - 1, -1) if min(taylor(G, x, -1)) >= 0), None)
    if right is None or left is None or right - left - 1 > window:
        return None
    fibres = []
    for x0 in range(left + 1, right):
        p = empty_fibre(F, x0)
        if p is None:
            return None
        fibres.append([x0, p])
    return dict(kind='fibres', alpha=alpha, t1=t1, G=G, left=left, right=right,
                below=taylor(G, left, -1), above=taylor(G, right), fibres=fibres)


def discriminant(abc):
    """The discriminant in y of y^3 + a*y^2 + b*y + c, a polynomial in x."""
    a, b, c = abc
    out = []
    for t in (mul(mul(a, a), mul(b, b)), scale(mul(b, mul(b, b)), -4), scale(mul(mul(a, mul(a, a)), c), -4),
              scale(mul(c, c), -27), scale(mul(a, mul(b, c)), 18)):
        out = add(out, t)
    return out


def disc_sign(F, abc, cand, kappa, reach=64, window=40):
    """kappa*T0 >= 0 at integer points, through the discriminant where G is negative.

    The cofactor also satisfies 4*T0 = (alpha*y + s(x))^2 + alpha^2*W with s = alpha*a - 2*beta
    and W = 3y^2 + 2ay + 4b - a^2. At a root y of the cubic, W = -(y2 - y3)^2 for its other two
    roots, and on the curve F_y^2*W = -D(x), where D is the discriminant in y. So W >= 0
    wherever D < 0. -D has a positive leading coefficient, and beyond two cuts its coefficients
    in the distance from the cut are nonnegative with a positive constant. Each x between the
    cuts has G >= 0, D < 0 or no integer point over it."""
    if len(cand) != 2 or kappa <= 0:
        return None
    a, b, _ = abc
    alpha, beta = cand
    t1 = add(scale(a, alpha * alpha), scale(beta, -alpha))
    t0 = add(add(scale(b, alpha * alpha), scale(mul(a, beta), -alpha)), mul(beta, beta))
    G = add(scale(t0, 4 * alpha * alpha), mul(t1, t1), -1)
    nD = scale(discriminant(abc), -1)
    if len(nD) < 2 or len(nD) % 2 == 0 or nD[-1] <= 0:
        return None
    ok = lambda cs: cs[0] > 0 and min(cs) >= 0
    right = next((x for x in range(-reach, reach + 1) if ok(taylor(nD, x))), None)
    left = next((x for x in range(reach, -reach - 1, -1) if ok(taylor(nD, x, -1))), None)
    if right is None or left is None or right - left - 1 > window:
        return None
    cases = []
    for x0 in range(left + 1, right):
        if peval(nD, x0) > 0:
            cases.append([x0, 'D'])
        elif peval(G, x0) >= 0:
            cases.append([x0, 'G'])
        elif (p := empty_fibre(F, x0)):
            cases.append([x0, p])
        else:
            return None
    Fy = from_y([b, scale(a, 2), [3]])
    W = from_y([add(scale(b, 4), mul(a, a), -1), scale(a, 2), [3]])
    K, rem = reduce_y(b_add(b_mul(b_mul(Fy, Fy), W), b_x(nD), -1), F)
    if rem:
        return None
    return dict(kind='disc', alpha=alpha, t1=t1, G=G, s=add(scale(a, alpha), scale(beta, -2)), D=nD,
                Fy=Fy, W=W, K=K, left=left, right=right, below=taylor(nD, left, -1),
                above=taylor(nD, right), cases=cases)


def bezout(U, V):
    """E*U + G*V = N with integer E, G and positive N, when U and V are coprime."""
    g, s, t = ext_gcd(U, V)
    if len(g) != 1:
        return None
    den = 1
    for c in s + t:
        den = lcm(den, Fraction(c).denominator)
    E, G = [int(Fraction(c) * den) for c in s], [int(Fraction(c) * den) for c in t]
    h = gcd(gcd(*E, *G), den)
    return [c // h for c in E], [c // h for c in G], den // h


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factor(n):
    """Prime factors of a positive integer with multiplicity."""
    if n == 1:
        return []
    if is_prime(n):
        return [n]
    for p in range(2, 1000):
        if n % p == 0:
            return [p] + factor(n // p)
    for c in range(1, 50):
        x = y = 2
        g = 1
        while g == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            g = gcd(abs(x - y), n)
        if g != n:
            return sorted(factor(g) + factor(n // g))
    raise ValueError('factorisation failed')


def common_zero(F, H, T, U, V, p):
    for x in range(p):
        if peval(U, x) % p or peval(V, x) % p:
            continue
        for y in range(p):
            if value(F, x, y, p) == 0 and value(H, x, y, p) == 0 and value(T, x, y, p) == 0:
                return x, y
    return None


def _checked(F, abc, cand, H, T0, kappa, d, U, V):
    """The identity, the sign of H, the Bezout identity and the swept primes, or None."""
    T = {key: kappa * c for key, c in T0.items()}
    k, rem = reduce_y(b_add(b_mul(H, T), b_add(b_x(mul(U, U)), b_x(scale(mul(V, V), d))), -1), F)
    if rem:
        return None
    sign = None
    if d > 0:
        if len(cand) == 3:
            sign = positivity(H)
        else:
            sign = (linear_sign(abc, cand, kappa) or curve_sign(F, abc, cand, kappa)
                    or disc_sign(F, abc, cand, kappa))
        if sign is None:
            return None
    bz = bezout(U, V)
    if bz is None:
        return None
    E, G, N = bz
    fs = factor(N)
    primes = sorted(set(fs))
    bad = [p for p in primes if p > 2 and negative_symbol(-d, p)]
    if any(p > LIMIT_P for p in bad) or any(common_zero(F, H, T, U, V, p) for p in bad):
        return None
    return dict(H=H, T=T, k=k, U=U, V=V, d=d, kappa=kappa, E=E, G=G, N=N, primes=primes,
                exponent=max((fs.count(p) for p in primes), default=0), bad=bad, sign=sign)


def certificate(F, abc, cand, ds, partials=None):
    """A checked plan for the candidate H and one of the d in ds, or None.

    Given a list, partials gains each checked identity whose residue classes settle only
    part of the solutions, once for each d."""
    H = as_H(cand)
    full = {d for d in ds if residue_plan(F, H, d, deepest=True)}
    part = {}
    if partials is not None:
        for d in ds:
            if d not in full and (found := partial_plans(F, H, d)):
                part[d] = found
    if not full and not part:
        return None
    r, T0 = norm(abc, cand), cofactor_T0(abc, cand)
    for kappa, d, U, V in norm_forms(r):
        if d not in full and d not in part:
            continue
        base = _checked(F, abc, cand, H, T0, kappa, d, U, V)
        if base is None:
            continue
        if d in full:
            plan = residue_plan(F, H, d)
            if plan is not None:
                return dict(base, residues=plan)
        else:
            partials.extend(dict(base, partial=p) for p in part.pop(d))
    return None


# The screen: for p inert in Q(sqrt(-d)), kappa*r = U^2 + d*V^2 has no simple root mod p.
class Table:
    def __init__(self, units=UNITS, primes=SCREEN):
        mags = sorted(prod(c) for k in range(len(units) + 1) for c in combinations(units, k))
        self.ds = [s * n for n in mags for s in (1, -1) if s * n != -1]
        self.primes = primes
        self.inert = {p: sum(1 << i for i, d in enumerate(self.ds) if pow(-d % p, (p - 1) // 2, p) == p - 1)
                      for p in primes}
        self.all = (1 << len(self.ds)) - 1

    def members(self, mask):
        return [d for i, d in enumerate(self.ds) if mask >> i & 1]


_TABLE = []


def table():
    if not _TABLE:
        _TABLE.append(Table())
    return _TABLE[0]


_POWERS = [[x ** k for k in range(13)] for x in range(SCREEN[-1] + 1)]


def allowed(r, tab):
    """The d for which no prime with a simple root of r is inert."""
    n = len(r) - 1
    if n < 2 or n % 2:
        return 0
    g = 0
    for c in r:
        g = gcd(g, c)
    mask, vals, run, dr = tab.all, [], 1, None
    for p in tab.primes:
        if len(vals) < p:
            new = [sum(map(mul_, r, _POWERS[x])) for x in range(len(vals), p)]
            vals += new
            for v in new:
                run *= v
        if g % p == 0 or run % p:
            continue
        dr = dr or deriv(r)
        for x0 in [x for x in range(p) if vals[x] % p == 0]:
            if sum(map(mul_, dr, _POWERS[x0])) % p:
                mask &= ~tab.inert[p]
                if not mask:
                    return 0
                break
    return mask


def _signed(n):
    return (n, -n) if n else (0,)


def candidates(top=40):
    """Linear and semidefinite quadratic H, primitive, by height."""
    for h in range(1, top + 1):
        for alpha in range(1, h + 1):
            rest = h - alpha
            for b2 in range(-rest, rest + 1):
                r2 = rest - abs(b2)
                for b1 in range(-r2, r2 + 1):
                    for b0 in _signed(r2 - abs(b1)):
                        if gcd(gcd(gcd(alpha, b0), b1), b2) == 1:
                            yield alpha, trim([b0, b1, b2])
        for q in range(1, h + 1):
            for c2 in range(1, h - q + 1):
                rest = h - q - c2
                for b1 in range(-rest, rest + 1):
                    a2 = 4 * q * c2 - b1 * b1
                    if a2 <= 0:
                        continue
                    r1 = rest - abs(b1)
                    for b0 in range(-r1, r1 + 1):
                        r0 = r1 - abs(b0)
                        for c1 in range(-r0, r0 + 1):
                            a1 = 4 * q * c1 - 2 * b1 * b0
                            for c0 in _signed(r0 - abs(c1)):
                                a0 = 4 * q * c0 - b0 * b0
                                if a0 < 0 or a1 * a1 > 4 * a2 * a0:
                                    continue
                                if gcd(gcd(gcd(gcd(gcd(q, b0), b1), c2), c1), c0) == 1:
                                    yield q, trim([b0, b1]), trim([c0, c1, c2])


def search(F, budget=None):
    """The first single identity within the budget, or else the first pair of identities
    whose residue classes modulo one prime power together cover every solution."""
    budget = BUDGET if budget is None else budget
    abc = parts(F)
    tab = table()
    seen, pair = {}, None
    for tried, cand in enumerate(candidates()):
        if tried >= budget:
            break
        mask = allowed(norm(abc, cand), tab)
        if not mask:
            continue
        new = None if pair else []
        plan = certificate(F, abc, cand, tab.members(mask), new)
        if plan:
            plan['tried'] = tried + 1
            return plan
        for b in new or []:
            part = b['partial']
            kept = seen.setdefault(part['l'], {})
            every = (1 << part['n']) - 1
            a = next((a for bits, a in kept.items() if bits | part['bits'] == every), None)
            if a:
                pair = _pair(F, a, b, tried + 1)
                break
            kept.setdefault(part['bits'], b)
    return pair


def _pair(F, a, b, tried):
    """The pair at the smallest power of their prime at which the kept classes still cover
    every solution."""
    l, top = a['partial']['l'], a['partial']['m']
    keeps = [set(c['partial']['good']) for c in (a, b)]
    m = l ** max(a['partial']['c'], b['partial']['c'])
    while True:
        sides = [point_groups(F, c['H'], l, c['partial']['c'], m) for c in (a, b)]
        if m >= top or all(g in keeps[0] or h in keeps[1] for (_, g), (_, h) in zip(*sides)):
            break
        m *= l

    def branch(c, pts, keep):
        rs = sorted({r for r, g in pts if g in keep})
        groups = [list(g) for g in sorted({g for _, g in pts if g in keep})]
        return dict({k: v for k, v in c.items() if k != 'partial'},
                    residues=branch_plan(c['partial'], m, rs, groups))
    return dict(cover=True, l=l, m=m, tried=tried, first=branch(a, sides[0], keeps[0]),
                second=branch(b, sides[1], keeps[1]))


def _ints(p):
    return [_ints(c) if isinstance(c, list) else int(c) for c in p]


def export(xv, yv, sigma, plan):
    """The plan in the engine's monomial strings, ready for JSON."""
    if plan.get('cover'):
        return dict(plan, x=xv, y=yv, first=export(xv, yv, sigma, plan['first']),
                    second=export(xv, yv, sigma, plan['second']))

    def eng(p, s=1):
        out = {}
        for (i, j), c in p.items():
            term = ''.join(sorted(xv * i + yv * j))
            out[term] = out.get(term, 0) + s * int(c)
        return {t: c for t, c in out.items() if c}
    def field(key, v):
        if isinstance(v, dict):
            return eng(v, sigma if key == 'K' else 1)
        if key == 'cases':
            return [[int(x0), how if isinstance(how, str) else int(how)] for x0, how in v]
        return _ints(v) if isinstance(v, list) else v
    sign = plan['sign'] and {k: field(k, v) for k, v in plan['sign'].items()}
    return dict(plan, x=xv, y=yv, H=eng(plan['H']), T=eng(plan['T']), k=eng(plan['k'], sigma),
                U=_ints(plan['U']), V=_ints(plan['V']), E=_ints(plan['E']), G=_ints(plan['G']), sign=sign)


def discover(trees):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree, binders)
        except ValueError:
            continue
        found = curve(poly)
        if found and (plan := search(found[3])):
            xv, yv, sigma, _ = found
            return dict(method='quadratic_identity', poly=poly, variables=''.join(binders.values()),
                        args=list(binders), plan=export(xv, yv, sigma, plan))


# Lean.
def lst(xs):
    return '[' + ', '.join(map(str, xs)) + ']'


def emit(poly, variables, plan):
    prop = f'∀ {" ".join(variables)} : ℤ, {exhaustive.equation(poly)} → False'
    head = f'intro {" ".join(variables)} eq'
    if not plan.get('cover'):
        return prop, '\n'.join([head] + _single(poly, plan))
    # A pair: modulo m every solution has the residue of the first H that its plan settles
    # or the residue of the second H that the second plan settles.
    xv, yv, l, m = plan['x'], plan['y'], plan['l'], plan['m']
    order = xv + yv
    expr = lambda p: dilation.expression(p, order, {v: v for v in order}) if p else '(0:ℤ)'
    form = lambda p: dilation.expression(p, order) if p else '(.lit 0)'
    L, kept = [head], []
    for name in ('first', 'second'):
        sub = plan[name]
        rs = next(loc['rs'] for loc in sub['residues']['locs'] if loc['l'] == l)
        kept.append(lst(rs))
        L += [f'have {name} : {expr(sub["H"])} % {m} ∈ {kept[-1]} → False := by', f'  intro mem{l}']
        L += ['  ' + line for line in _single(poly, sub)]
    L += [f'exact ({NS}.restrict_or {m} {form(poly)} {form(plan["first"]["H"])} {form(plan["second"]["H"])}',
          f'  {kept[0]} {kept[1]} [{xv}, {yv}] (by decide)',
          '  (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq).elim first second']
    return prop, '\n'.join(L)


def _single(poly, plan):
    """The proof from one identity after the variables and the equation are introduced.
    When the residue plan names a given prime, its membership is already in scope."""
    xv, yv = plan['x'], plan['y']
    order = xv + yv
    expr = lambda p: dilation.expression(p, order, {v: v for v in order}) if p else '(0:ℤ)'
    form = lambda p: dilation.expression(p, order) if p else '(.lit 0)'
    uni = lambda p: {xv * i: c for i, c in enumerate(p) if c}
    text = lambda p: jump.expr(uni(p)) if any(p) else '0'
    d, N = plan['d'], plan['N']
    H, T, U, V = expr(plan['H']), expr(plan['T']), expr(uni(plan['U'])), expr(uni(plan['V']))
    fP, fH, fT, fU, fV = form(poly), form(plan['H']), form(plan['T']), form(uni(plan['U'])), form(uni(plan['V']))
    k = jump.expr(plan['k']) if plan['k'] else '0'
    L = [f'have iden : {H} * {T} = {U} ^ 2 + ({d}) * {V} ^ 2 := by',
         f'  linear_combination ({k}) * eq',
         f'have bez : ({N} : ℤ) = {expr(uni(plan["E"]))} * {U} + {expr(uni(plan["G"]))} * {V} := by ring',
         f'have last : ∀ p : ℕ, p.Prime → jacobiSym (-({d})) p = -1 → (p : ℤ) ∣ {H} →',
         f'    (p : ℤ) ∣ {T} → (p : ℤ) ∣ {U} → (p : ℤ) ∣ {V} → False := by',
         '  intro p hp hJ hH hT hU hV',
         f'  have hN : (p : ℤ) ∣ {N} := by',
         '    rw [bez]; exact dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)',
         f'  have hl := {NS}.bounded hp hN {lst(plan["primes"])} {plan["exponent"]} (by norm_num) (by norm_num)',
         f'  {MEM} at hl' if plan['primes'] else '  simp only [List.not_mem_nil] at hl']
    if plan['primes']:
        L.append('  rcases hl with ' + ' | '.join('rfl' for _ in plan['primes']))
    for p in plan['primes']:
        if p in plan['bad']:
            L += [f'  · exact {NS}.exclude {p} {fP} {lst([fU, fV])} {lst([fH, fT])} {xv} {yv}',
                  '      (by decide) (by decide +kernel) eq ⟨hU, hV, trivial⟩ ⟨hH, hT, trivial⟩']
        else:
            L.append('  · norm_num at hJ')
    res = plan['residues']
    for loc in res['locs']:
        l, m = loc['l'], loc['m']
        if l != res.get('given'):
            L += [f'have mem{l} : {H} % {m} ∈ {lst(loc["rs"])} := {NS}.restrict {m}',
                  f'  {fP} {fH} {lst(loc["rs"])} [{xv}, {yv}] (by decide)',
                  '  (by simp only [List.length_cons, List.length_nil]; decide +kernel) eq']
    if d > 0:
        L += _sign(plan, H, T, xv, yv, text, fP)
    for loc in res['locs']:
        L += _groups(H, loc)
    return L + _cases(plan)


def _groups(H, loc):
    """grp: the groups at the prime, which the kernel reads off each residue of H % m in mem.
    omega took minutes on this step when many residues remain."""
    l, c, m = loc['l'], loc['c'], loc['m']
    mods = [l ** (v + c) for v, _ in loc['groups']]
    alts = ' ∨ '.join(f'{H} % {n} = {l ** v * u}' for (v, u), n in zip(loc['groups'], mods))
    rw = ', '.join(f'← Int.emod_emod_of_dvd {H} (by norm_num : ({n}:ℤ) ∣ {m})'
                   for n in sorted(set(mods)) if n != m)
    return ([f'have grp{l} : {alts} := by'] + ([f'  rw [{rw}]'] if rw else [])
            + [f'  generalize {H} % {m} = r at mem{l} ⊢', '  revert r; decide +kernel'])


def _series(cs, t='u'):
    terms = [f'({c})' if i == 0 else f'({c})*{t}' if i == 1 else f'({c})*{t}^{i}'
             for i, c in enumerate(cs) if c]
    return '(' + (' + '.join(terms) or '0') + ')'


def _sign(plan, H, T, xv, yv, text, fP):
    s = plan['sign']
    positive = f'({NS}.norm_pos (by norm_num) (by norm_num) bez)'
    if s['kind'] == 'quadratic':
        hints = [f'sq_nonneg (2*{s["q"]}*{yv} + ({text(s["B"])}))']
        if len(s['D']) == 3:
            hints.append(f'sq_nonneg (2*{s["D"][2]}*{xv} + ({s["D"][1]}))')
        return [f'have nonneg : 0 ≤ {H} := by nlinarith [{", ".join(hints)}]',
                f'have pos : 0 < {H} := {NS}.left_pos iden {positive} nonneg']
    square = f'sq_nonneg (2*{s["alpha"] ** 2}*{yv} + ({text(s["t1"])}))'
    if s['kind'] == 'fibres':
        # G >= 0 beyond each cut, by its nonnegative coefficients in the distance u from
        # the cut; no integer point lies over the x between the cuts.
        alts = [f'{xv} ≤ {s["left"]}', f'{s["right"]} ≤ {xv}'] + [f'{xv} = {x0}' for x0, _ in s['fibres']]
        out = [f'have hT : 0 ≤ {T} := by',
               f'  rcases (show {" ∨ ".join(alts)} by omega) with ' + ' | '.join('h' for _ in alts)]
        for cut, op, cs, gap in ((s['left'], '-', s['below'], f'({s["left"]}) - {xv}'),
                                 (s['right'], '+', s['above'], f'{xv} - ({s["right"]})')):
            out += [f'  · have hG : 0 ≤ {text(s["G"])} := by',
                    f'      obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ {xv} = ({cut}) {op} u :=',
                    f'        ⟨{gap}, by omega, by omega⟩',
                    f'      have e : 0 ≤ {_series(cs)} := by positivity',
                    '      exact e.trans_eq (by ring)',
                    f'    nlinarith [{square}, hG]']
        for x0, p in s['fibres']:
            out.append(f'  · exact ({NS}.off_fibre {p} {fP} ({x0}) {xv} {yv} (by decide) (by decide +kernel) h eq).elim')
        return out + [f'have pos : 0 < {H} := {NS}.right_pos iden {positive} hT']
    if s['kind'] == 'disc':
        return _disc_sign(s, T, xv, yv, text, fP, square) + [
            f'have pos : 0 < {H} := {NS}.right_pos iden {positive} hT']
    out, hints = [], [square]
    G = s['G']
    if G:
        if len(G) == 1:
            out.append(f'have hG : (0:ℤ) ≤ {G[0]} := by norm_num')
        else:
            out += [f'have hG : 0 ≤ {text(G)} := by',
                    f'  rcases le_or_gt {xv} ({s["k"]}) with h | h <;>',
                    f'    nlinarith [sq_nonneg ({xv} - ({s["k"]})), sq_nonneg ({xv} - ({s["k"]}) - 1)]']
        hints.append('hG')
    return out + [f'have hT : 0 ≤ {T} := by nlinarith [{", ".join(hints)}]',
                  f'have pos : 0 < {H} := {NS}.right_pos iden {positive} hT']


def _disc_sign(s, T, xv, yv, text, fP, square):
    """0 <= T by the square where G >= 0, and by W >= 0 where -D > 0: -D is positive beyond
    each cut by its coefficients in the distance u from the cut, and each x between the cuts
    has G >= 0, -D > 0 or no integer point over it."""
    alts = [f'{xv} ≤ {s["left"]}', f'{s["right"]} ≤ {xv}'] + [f'{xv} = {x0}' for x0, _ in s['cases']]
    out = [f'have region : 0 ≤ {text(s["G"])} ∨ 0 < {text(s["D"])} := by',
           f'  rcases (show {" ∨ ".join(alts)} by omega) with ' + ' | '.join('h' for _ in alts)]
    for cut, op, cs, gap in ((s['left'], '-', s['below'], f'({s["left"]}) - {xv}'),
                             (s['right'], '+', s['above'], f'{xv} - ({s["right"]})')):
        out += ['  · right',
                f'    obtain ⟨u, hu, rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ {xv} = ({cut}) {op} u :=',
                f'      ⟨{gap}, by omega, by omega⟩',
                f'    have e : 0 < {_series(cs)} := by positivity',
                '    exact e.trans_eq (by ring)']
    for x0, how in s['cases']:
        out.append({'G': '  · subst h; left; norm_num', 'D': '  · subst h; right; norm_num'}.get(
            how, f'  · exact ({NS}.off_fibre {how} {fP} ({x0}) {xv} {yv} (by decide) (by decide +kernel) h eq).elim'))
    K = jump.expr(s['K']) if s['K'] else '0'
    return out + [f'have key : ({jump.expr(s["Fy"])}) ^ 2 * ({jump.expr(s["W"])}) = {text(s["D"])} := by',
                  f'  linear_combination ({K}) * eq',
                  f'have hT : 0 ≤ {T} := by',
                  '  rcases region with hG | hD',
                  f'  · linarith only [{square}, hG]',
                  f'  · linarith only [sq_nonneg ({s["alpha"]}*{yv} + ({text(s["s"])})), {NS}.disc_nonneg key hD]']


def _cases(plan):
    res, d = plan['residues'], plan['d']
    locs, k = res['locs'], res['k']
    strip = [2] + odd_primes(d)

    def leaf(pick, pad):
        c = next(c for c in res['combos'] if c['pick'] == pick)
        rs = lst(c['rs'])
        if res['split']:
            symbol = f'({NS}.splits (by norm_num) (by omega) {k} {rs} (by norm_num)'
        else:
            symbol = f'({NS}.symbols {k} {rs} (by decide) (by omega)'
        return [f'{pad}obtain ⟨p, hp, hJ, hH, hT, hU, hV⟩ := {NS}.witness {c["s"]} (by omega) iden',
                f'{pad}  {symbol}',
                f'{pad}    (by {MEM}; omega) (by norm_num))',
                f'{pad}exact last p hp hJ hH ({NS}.strip hp hJ hT {lst(strip)} 8 (by norm_num) (by norm_num)',
                f'{pad}  (by norm_num)) hU hV']

    def walk(i, pick, depth):
        pad = '  ' * depth
        if i == len(locs):
            return leaf(pick, pad)
        gs = locs[i]['groups']
        if len(gs) == 1:
            return walk(i + 1, pick + [gs[0]], depth)
        lines = [f'{pad}rcases grp{locs[i]["l"]} with ' + ' | '.join(f'g{locs[i]["l"]}' for _ in gs)]
        for g in gs:
            sub = walk(i + 1, pick + [g], depth + 1)
            lines += [pad + '· ' + sub[0][len(pad) + 2:]] + sub[1:]
        return lines
    return walk(0, [], 0)
