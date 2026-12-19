"""Search third-intersection maps for weighted diagonal ternary cubics.

A candidate is a rational point (p,q,r)/d. The bound is supplied separately
and must be justified by the caller in Lean. Absence of a point in this
search is inconclusive.
"""
from bisect import bisect_right


def contracts(weights, target, floor, point):
    """Sufficient condition for contraction on the entire exterior of a box."""
    d, *p = point
    if len(p) != 3 or len(weights) != 3 or min(target, floor, d) <= 0:
        return False
    if sum(a*x**3 for a,x in zip(weights,p)) != target*d**3:
        return False
    m = min(a*x for a,x in zip(weights,p))
    v = sum(abs(a*x*x) for a,x in zip(weights,p))
    g = d*floor-max(map(abs,p))
    return (m > 0 and g > 0 and
            2*floor*(v*floor+d*d*target) < g*(m*floor**2-d*target))


def search(weights, target, floor, denominators=160, numerators=1024):
    if (len(weights)!=3 or not all(weights) or
            any(type(n) is not int for n in (*weights,target,floor,denominators,numerators)) or
            min(target,floor,denominators,numerators)<1):
        raise ValueError('expected three nonzero integer weights and positive integer bounds')
    # Positive polar coefficients force each coordinate's sign. Exchangeable
    # coordinates may be taken in decreasing order of absolute value.
    a,b,c = map(abs, weights)
    cubes = [x**3 for x in range(numerators+1)]
    last = {c*v:i for i,v in enumerate(cubes) if i}
    for d in range(1,denominators+1):
        total = target*d**3
        start = bisect_right(cubes,(total-1)//(3*a)) if a==b==c else 1
        for x in range(start,bisect_right(cubes,(total-1)//a)):
            rest = total-a*cubes[x]
            lo = bisect_right(cubes,(rest-1)//(2*b)) if b==c else 1
            hi = bisect_right(cubes,(rest-1)//b)
            if a==b:
                hi = min(hi,x+1)
            for y in range(lo,hi):
                z = last.get(rest-b*cubes[y])
                if z is None or (b==c and z>y):
                    continue
                point = [d]+[v if w>0 else -v for v,w in zip((x,y,z),weights)]
                if contracts(weights,target,floor,point):
                    return point
    return None
