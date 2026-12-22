"""Recover a parameter and three affine factors from expanded coefficients."""
from collections import defaultdict
from itertools import combinations, product
from math import gcd, isqrt

from jump import add, multiply, substitute

AXES = 'abc'


def scale(p,n):
    return {t:c*n for t,c in p.items() if c*n}


def linear(row):
    return {k:v for k,v in zip((*AXES,''),row) if v}


def directions(radius):
    rows = (r for r in product(range(-radius,radius+1),repeat=3)
            if gcd(*r)==1 and next(x for x in r if x)>0)
    return sorted(rows,key=lambda r:(sum(map(abs,r)),r))


def value(coeffs,t):
    return sum(c*t**i for i,c in enumerate(coeffs))


def compose(coeffs,t):
    out = {}
    for c in reversed(coeffs):
        out = add(multiply(out,t),{'':c})
    return out


def univariate(poly,line):
    """Recover g from P = g(L) on a plane, with integral coefficients."""
    x = next((v for v in AXES if line.get(v)),None)
    if not x or not poly:
        return
    work = poly
    coeffs = [0]*(1+max(map(len,poly)))
    for i in reversed(range(1,len(coeffs))):
        q,rem = divmod(work.get(x*i,0),line[x]**i)
        if rem:
            return
        if q:
            work = add(work,compose([0]*i+[q],line),-1)
            coeffs[i] = q
    if set(work)<={''}:
        coeffs[0] = work.get('',0)
        return tuple(coeffs)


def zeros(a,b,c):
    """All integral roots of a + b*k + c*k^2, or None for the zero polynomial."""
    if not c:
        if not b:
            return set() if a else None
        return {-a//b} if a%b==0 else set()
    d = b*b-4*a*c
    if d<0 or isqrt(d)**2!=d:
        return set()
    return {n//(2*c) for n in (-b-isqrt(d),-b+isqrt(d)) if n%(2*c)==0}


def derivative(p,x):
    return {t.replace(x,'',1):t.count(x)*c for t,c in p.items() if x in t}


def offsets(p,pivot,default):
    # Collect each coefficient in the two free variables as a polynomial
    # in the offset. Differentiating a cubic leaves degree at most two.
    coeffs = defaultdict(lambda:[0,0,0])
    for term,c in p.items():
        coeffs[term.replace(pivot,'')][term.count(pivot)] = c
    candidates = None
    for row in coeffs.values():
        hits = zeros(*row)
        if hits is not None:
            candidates = hits if candidates is None else candidates & hits
            if not candidates:
                return ()
    return default if candidates is None else sorted(candidates)


def restrictions(poly,rows,shift):
    """Recover offsets from the transverse derivative on a symbolic plane."""
    for normal in rows:
        pivot = next((v for v,n in zip(AXES,normal) if abs(n)==1),None)
        if not pivot:
            continue
        x,y = (v for v in AXES if v!=pivot)
        # Reuse the eliminated coordinate as the independent offset k.
        plane = linear(normal)
        sub = scale(plane,-plane[pivot])
        sub[pivot] = -plane[pivot]
        section = substitute(poly,{pivot:sub})
        dx,dy = derivative(section,x),derivative(section,y)
        for row in rows:
            line = linear(row)
            restrict = substitute(line,{pivot:sub})
            u,v = restrict.get(x,0),restrict.get(y,0)
            if not u and not v:
                continue
            transverse = add(scale(dx,v),dy,-u)
            for k in offsets(transverse,pivot,range(-shift,shift+1)):
                subs = {pivot:{'':k}}
                g = univariate(substitute(section,subs),substitute(restrict,subs))
                if g is not None:
                    yield (row,g),linear((*normal,k))


def det(p,q,r):
    a,b,c = AXES
    return sum(p.get(x,0)*(q.get(y,0)*r.get(z,0)-q.get(z,0)*r.get(y,0))
               for x,y,z in [(a,b,c),(b,c,a),(c,a,b)])


def recover(poly,t,g,planes):
    """Cramer's rule balances the factors. Check the identity off the planes."""
    a,b,c = planes
    d = det(a,b,c)
    adj = [det(t,b,c),det(a,t,c),det(a,b,t)]
    if not d or not all(adj):
        return
    norm = gcd(d,*adj)*(1 if d>0 else -1)
    weights = [n//norm for n in adj]
    factors = [scale(p,n) for p,n in zip(planes,weights)]
    offset = sum(f.get('',0) for f in factors)
    f = multiply(multiply(a,b),c)
    residual = add(poly,compose(g,t),-1)
    term = next(iter(f))
    q,rem = divmod(residual.get(term,0),f[term])
    if not q or rem or residual!=scale(f,q):
        return
    m = weights[0]*weights[1]*weights[2]
    h = gcd(q,m)*(1 if q>0 else -1)
    # lambda * P = scale * A * B * C - R(T).
    # Translate the parameter to keep the sum's constant term small.
    # This prevents a mere change of origin from exhausting a proof budget.
    step = d//norm
    origin = (offset+step//2)//step
    shifted = compose(g,add({'t':1},{'':-origin}))
    return dict(parameter=add(t,{'':origin}),factors=factors,total=[offset-step*origin,step],
                multiplier=m//h,scale=q//h,rhs=[-(m//h)*shifted.get('t'*i,0) for i in range(len(g))])


def frames(poly,radius=2,shift=2):
    if (not poly or max(map(len,poly))!=3 or set(''.join(poly))!=set(AXES)
            or not 1<=radius<=3 or not 0<=shift<=5):
        return
    groups = defaultdict(list)
    for key,p in restrictions(poly,directions(radius),shift):
        groups[key].append(p)
    for (row,g),planes in groups.items():
        for triple in combinations(planes,3):
            result = recover(poly,linear(row),g,triple)
            if result:
                yield result
