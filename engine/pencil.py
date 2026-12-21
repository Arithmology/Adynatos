"""Search tangent lines on weighted diagonal cubics for nonintegral families.

Index zero is the scale. All four outputs are polynomials in a single
integer parameter. Neither the seed construction nor interpolation is trusted.
"""
from itertools import combinations, permutations
from math import gcd

from integrality import gap
from tangent_cover import sylvester


def polar(weights,p,q):
    return sum(a*x*x*y for a,x,y in zip(weights,p,q))


def seeds(weights,p,q):
    """Also try third intersections under weight-preserving permutations."""
    for point in (p,q):
        if len(point)!=len(weights) or not point[0] or polar(weights,point,point):
            raise ValueError('expected a point on the diagonal cubic')
    yield p
    if q!=p:
        yield q
    extra = set()
    for perm in permutations(range(1,len(q))):
        if [weights[j] for j in perm]!=list(weights[1:]):
            continue
        r = (q[0],*(q[j] for j in perm))
        a,b = polar(weights,p,r),polar(weights,r,p)
        raw = [b*x-a*y for x,y in zip(p,r)]
        if raw[0]:
            g = gcd(*raw)*(1 if raw[0]>0 else -1)
            extra.add(tuple(x//g for x in raw))
    yield from sorted(extra)


def directions(weights,p):
    normal = [a*x*x for a,x in zip(weights,p)]
    basis = []
    for i,j in combinations(range(len(p)),2):
        g = gcd(normal[i],normal[j])
        if g:
            v = [0]*len(p)
            v[i],v[j] = normal[j]//g,-normal[i]//g
            basis.append(v)
    yield from basis
    for v,w in combinations(basis,2):
        for c in (1,-1,2,-2):
            yield [x+c*y for x,y in zip(v,w)]


def family(weights,p,u,v):
    # For tangent w, F(p+r*w) = r²(3*polar(w,p)+r*F(w)).
    # The third intersection is cubic in w. Recover it from four values.
    def at(t):
        w = [x+t*(y-x) for x,y in zip(u,v)]
        a,b = polar(weights,w,w),3*polar(weights,w,p)
        return [a*x-b*y for x,y in zip(p,w)]
    rows = []
    for m,z,o,two in zip(at(-1),at(0),at(1),at(2)):
        c2 = (m+o-2*z)//2
        c3 = (two-z-2*(o-z)-2*c2)//6
        rows.append([z,o-z-c2-c3,c2,c3])
    g = gcd(*(a for row in rows for a in row))
    if g and rows[0][-1] and gcd(rows[0][0],sum(rows[0]))==g:
        return [[a//g for a in row] for row in rows]


def search(weights,p,q):
    if len(weights)!=4 or not all(weights):
        raise ValueError('expected four nonzero weights')
    for point in seeds(weights,p,q):
        for u,w in combinations(directions(weights,point),2):
            for v in (w,[-x for x in w]):
                rows = family(weights,point,u,v)
                if not rows:
                    continue
                d = rows[0]
                for i,x in enumerate(rows[1:],1):
                    bounds = gap(d,x)
                    if bounds and (bez:=sylvester(d,x)):
                        # First column: U*D + V*X = C, independent of t.
                        col = [row[0] for row in bez['matrix']]
                        return dict(point=point,u=u,v=v,rows=rows,index=i,gap=bounds,
                                    U=col[:3],V=col[3:],C=bez['scale'])
