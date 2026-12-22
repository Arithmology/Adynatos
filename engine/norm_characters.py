"""Find additive cubic characters on pairs of finite rings.

This proposes relations for proof. Agreement on sampled prime lifts says
nothing about a larger prime without a separate coverage argument.
"""
from itertools import product
from math import gcd

from pure_order import norm


def multiply(d,m,x,y):
    a,b,c = x
    u,v,w = y
    return ((a*u+d*(b*w+c*v))%m, (a*v+b*u+d*c*w)%m, (a*w+b*v+c*u)%m)


def coordinates(d,m):
    """Coordinates on the unit group modulo cubes, a vector space over F3."""
    if m<2:
        raise ValueError('modulus below two')
    units = [x for x in product(range(m),repeat=3) if gcd(norm(d,*x),m)==1]
    sub = {multiply(d,m,multiply(d,m,x,x),x):0 for x in units}
    rank = 0
    for g in units:
        if g in sub:
            continue
        place = 3**rank
        for x,index in list(sub.items()):
            y = multiply(d,m,x,g)
            sub[y] = index+place
            sub[multiply(d,m,y,g)] = index+2*place
        rank += 1
    return {x:tuple((v//3**i)%3 for i in range(rank)) for x,v in sub.items()}


def kernel(rows,n):
    pivots = {}
    for row in rows:
        for i in sorted(pivots):
            if row[i]:
                row = [(u-row[i]*v)%3 for u,v in zip(row,pivots[i])]
        if any(row):
            col = next(i for i,v in enumerate(row) if v)
            pivots[col] = [(v*row[col])%3 for v in row]
    for free in sorted(set(range(n))-pivots.keys()):
        x = [int(i==free) for i in range(n)]
        for col in sorted(pivots,reverse=True):
            x[col] = -sum(a*b for a,b in zip(pivots[col],x))%3
        yield x


def discover(d,e,m,n,lifts,*,local_pairs=()):
    """Propose every nonzero character pair in the sampled kernel up to sign."""
    a,b = lifts
    first,second = coordinates(d,m),coordinates(e,n)
    i,j = (len(table[1,0,0]) for table in (first,second))
    if not i or not j:
        return
    rows = [v+(0,)*j for (x,y,z),v in first.items() if not (y or z)]
    rows += [(0,)*i+v for (x,y,z),v in second.items() if not (y or z)]
    for p,_,*x in a:
        if gcd(p,m*n)!=1:
            continue
        for q,_,*y in b:
            if p==q:
                rows.append(first[tuple(t%m for t in x)]+second[tuple(t%n for t in y)])
    for x,y in local_pairs:
        u,v = tuple(t%m for t in x),tuple(t%n for t in y)
        if u not in first or v not in second:
            return
        rows.append(first[u]+second[v])
    basis = list(kernel(rows,i+j))
    if len(basis)>6:
        return
    def values(table,vector):
        return {k:sum(r*s for r,s in zip(v,vector))%3 for k,v in table.items()}
    for weights in product(range(3),repeat=len(basis)):
        if next((w for w in weights if w),0)!=1:
            continue
        v = [sum(w*t for w,t in zip(weights,col))%3 for col in zip(*basis)]
        if any(v[:i]) and any(v[i:]):
            yield values(first,v[:i]),values(second,v[i:])
