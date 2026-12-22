"""Find a lift to an integral cubic order and a finite obstruction in a unit orbit."""
from functools import lru_cache
from itertools import permutations, product
from math import gcd, isqrt

import exhaustive
from forced import primes
import jump

MODULES = ['PureRing','PureLift','PureRule']


def norm(d,a,b,c):
    return a**3+d*b**3+d*d*c**3-3*d*a*b*c


def cube(d,a,b,c):
    return (a**3+d*b**3+d*d*c**3+6*d*a*b*c,
            3*(a*a*b+d*a*c*c+d*b*b*c), 3*(a*a*c+a*b*b+d*b*c*c))


def split(n):
    """Return a signed cube root of the cube part and a positive cube-free cofactor."""
    k = -1 if n < 0 else 1
    n = abs(n)
    i = 2
    while i**3 <= n:
        while n % i**3 == 0:
            k *= i
            n //= i**3
        i += 1
    return k, n


def lifts(d, support, limit):
    """Propose norm-p lifts for every root on the specified prime support."""
    support = set(support)
    pending = {(p,t) for p in support for t in range(p) if (t**3-d)%p==0}
    rows = []
    if not pending:
        return rows
    for a,b,c in product(range(-limit,limit+1),repeat=3):
        p = norm(d,a,b,c)
        if p not in support:
            continue
        for t in range(p):
            if (p,t) in pending and (a+b*t+c*t*t)%p==0:
                rows.append([p,t,a,b,c])
                pending.remove((p,t))
        if not pending:
            return sorted(rows)


def table(d):
    return lifts(d,primes(6*d),10)


def paired_lifts(d,e,h,bound,limit=20):
    """The second root is required only when the first root exists."""
    a = lifts(d,(p for p in primes(bound) if h%p),limit)
    if a is not None:
        b = lifts(e,(row[0] for row in a),limit)
        if b is not None:
            return a,b


def lean_rows(rows):
    return '['+','.join(f'({q},{t},⟨{i},{j},{h}⟩)' for q,t,i,j,h in rows)+']'


@lru_cache(maxsize=32)
def order(d):
    if not 1 < d <= 18 or d%3 or not (rows := table(d)):
        return
    p = next((p for p in primes(97) if all((t**3-d)%p for t in range(p))), None)
    if not p:
        return
    # Positive real unit. Its cube always preserves the missing coefficient mod 3.
    high = next(i for i in range(1,d+1) if i**3 >= d)
    low = max(i for i in range(10*high) if i**3 <= 1000*d)
    for a in range(2,129):
        for b,c in product(range(a+1),repeat=2):
            if norm(d,a,b,c) != 1:
                continue
            unit = (a,b,c) if b%3==c%3==0 else cube(d,a,b,c)
            return dict(d=d, rows=rows, p=p, high=high, low=low, unit=list(unit))


@lru_cache(maxsize=128)
def obstruction(d,m):
    data = order(d)
    if not data:
        return
    r,s = data['low'],data['high']
    u,v,w = data['unit']
    size = u+s*v+s*s*w
    # Scale the real embedding into [1/k,l) with k*l at least the unit.
    def height(k):
        l = (size+k-1)//k
        return l*l+2*k*m, k, l
    h,k,l = min(map(height,range(1,257)))
    a = isqrt((h-1)//3)
    b = isqrt((100*h-1)//(3*r*r))
    c = isqrt((10000*h-1)//(27*r**4))
    if (2*a+1)*(2*b+1)*(2*c+1) > 65536:
        return
    for x,y,z in product(*(range(-n,n+1) for n in (a,b,c))):
        if norm(d,x,y,3*z)==m:
            return
    return dict(**data,m=m,k=k,l=l,box=[a,b,c])


def search(poly):
    if len(poly)!=3 or max(map(abs,poly.values()))>4096:
        return
    if any(t.count(v)%3 for t in poly for v in set(t)):
        return
    g = gcd(*poly.values())
    for x,y,z in permutations(poly):
        # Multiplication by the square of the first primitive coefficient
        # makes that term a cube. Remove cubes also from the other terms.
        a = poly[x]//g
        scale = a*a
        b,d = split(scale*(poly[y]//g))
        c,m = split(-scale*(poly[z]//g))
        if plan := obstruction(d,m):
            return dict(**plan, scale=scale, content=g,
                        bases=[[a,x[::3]],[b,y[::3]],[c,z[::3]]])


def discover(trees):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree,binders)
        except ValueError:
            continue
        if plan := search(poly):
            return dict(method='pure_order',poly=poly,variables=''.join(binders.values()),
                        args=list(binders),plan=plan)


def emit(poly, variables, plan):
    vs = ' '.join(variables)
    d,p,m,r,s,k,l = (plan[key] for key in ('d','p','m','low','high','k','l'))
    a,b,c = plan['box']
    u,v,w = plan['unit']
    bases = ' '.join(f'({jump.expr({t:n})})' for n,t in plan['bases'])
    rows = lean_rows(plan['rows'])
    zero = ' ∨ '.join(f'{v} = 0' for v in sorted(set(plan['bases'][2][1]))) or 'False'
    prop = f'∀ {vs} : ℤ, {exhaustive.equation(poly)} → {zero}'
    ns = 'Adynatos.Pure'
    proof = (f'intro {vs} eq\n'
             f'have reject := {ns}.exclude (d:={d}) (m:={m}) (u:=⟨{u},{v},{w}⟩) '
             f'(r:={r}) (s:={s}) (k:={k}) (l:={l}) (a:={a}) (b:={b}) (c:={c})\n'
             '  '+' '.join(['(by decide)']*13)+' (by decide +kernel)\n'
             f'have h := {ns}.diagonal (d:={d}) (p:={p}) (m:={m})\n'
             '  (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)\n'
             f'  ({ns}.table {rows} (by decide +kernel)) reject {bases} (by\n'
             f'    apply Int.eq_of_mul_eq_mul_left (show ({plan["content"]}:ℤ) ≠ 0 by decide)\n'
             f'    linear_combination {plan["scale"]}*eq)\n'
             'norm_num [mul_eq_zero] at h')
    if zero != 'False':
        proof += '\ngrind'
    return prop,proof
