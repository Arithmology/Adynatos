"""Look for a norm divisor whose split primes would all admit a cube root of 2."""
from itertools import combinations, product
from math import gcd

import exhaustive
from forced import primes
import jump
from power_transport import exact_root
from quadratic_divisor import value


def divide(poly, x, norm):
    """Polynomial division by a norm monic in x, retaining the entire remainder."""
    q = {}
    while poly:
        t = max(poly, key=lambda m: m.count(x))
        if t.count(x) < 2:
            break
        m = t.replace(x, '', 2)
        q[m] = poly[t]
        poly = jump.add(poly, jump.multiply({m:q[m]}, norm), -1)
    return q, poly


def binomial(rest):
    """Write -rest as c*(r³-2*s³), with r a nonzero constant."""
    if len(rest) != 2 or '' not in rest:
        return
    t = next(m for m in rest if m)
    if any(t.count(v)%3 for v in set(t)):
        return
    a, b = -rest[''], rest[t]
    g = gcd(2*a, b)
    r = exact_root(abs(2*a//g), 3)
    s = exact_root(abs(b//g), 3)
    if not r or not s or g%2:
        return
    c = g//2
    # The kernel checks this bound and all prime divisors independently.
    if c*r > 512 or any(p%3 == 1 and c*r%p == 0 for p in primes(512)):
        return
    return dict(c=c, r=r if a>0 else -r, s={t[::3]:s if b>0 else -s})


def forced(poly, vs, norm, v):
    for modulus in (2, 9):
        for row in product(range(modulus), repeat=len(vs)):
            args = dict(zip(vs, row))
            if value(poly, args)%modulus:
                continue
            if modulus == 2:
                if not value(v, args)%2:
                    return False
            elif value(v, args)%3 or not value(norm, args)%3:
                return False
    return True


def search(poly, vs):
    if not 2 <= len(vs) <= 3 or '' not in poly:
        return
    for x,y in combinations(vs, 2):
        for sign in (-1, 1):
            norm = {x+x:1, x+y:sign, y+y:1}
            try:
                q, rest = divide(poly, x, norm)
            except ValueError:
                continue
            if not q or not (plan := binomial(rest)):
                continue
            # The same norm in three orientations. The second coordinate
            # must be divisible by 3 but odd in every possible solution.
            for u,v in [({x:1},{y:-sign}), ({y:1},{x:-sign}), ({x:1},{x:1,y:sign})]:
                if forced(poly, vs, norm, v):
                    return dict(**plan, u=u, v=v, q=q, norm=norm)


def discover(trees):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree, binders)
        except ValueError:
            continue
        vs = ''.join(binders.values())
        if plan := search(poly, vs):
            return dict(method='split_norm', poly=poly, variables=vs, args=list(binders), plan=plan)


def emit(poly, variables, plan):
    vs = ' '.join(variables)
    u,v,s,q = (f'({jump.expr(plan[k])})' for k in ('u','v','s','q'))
    r,c = plan['r'],plan['c']
    prop = f'∀ {vs} : ℤ, {exhaustive.equation(poly)} → False'
    ns = 'Adynatos.CubeSymbol'
    proof = [f'intro {vs} eq',
             f'apply {ns}.obstruction {u} {v} ({r}) {s} ({c}) {q}',
             '  (by decide +kernel) (by decide)',
             f'· unfold {ns}.norm', '  linear_combination eq']
    for n,goal in [(9,f'3*({u}^2-{u}*{v}+{v}^2) ≠ 0 ∧ 3*{v} = 0'), (2,f'{v} ≠ 0')]:
        proof += [f'· have he := congrArg (Int.cast : ℤ → ZMod {n}) eq',
                  '  push_cast at he',
                  f'  have check : ∀ {vs} : ZMod {n}, {jump.expr(poly)} = 0 → {goal} := by decide +kernel']
        if n == 9:
            proof.append(f'  unfold {ns}.norm')
        proof += ['  push_cast', f'  exact check {vs} he']
    return prop, '\n'.join(proof)
