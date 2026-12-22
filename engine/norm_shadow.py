"""Look for a barrier to residue-based refutations of an equal-norm relaxation.

All searches are over the relaxed norm data. A hit never supplies an original
solution. The Lean caller must show that the entire projected image is covered.
"""
from itertools import product
from math import gcd

from pure_order import norm


def bezout(x,y):
    if y == 0:
        return (abs(x),1 if x >= 0 else -1,0)
    d,a,b = bezout(y,x%y)
    return d,b,a-(x//y)*b


def primitive(d,v):
    a,b,c = v
    x,y,z = a*a-d*b*c,d*c*c-a*b,b*b-a*c
    r,s,t = bezout(x,y)
    g,u,w = bezout(r,z)
    if g == 1:
        return u*s,u*t,w


def representatives(residue,m,bound):
    return product(*(range(-bound+(v+bound)%m,bound+1,m) for v in residue))


def cover(d,e,h,m,n,requests,bound):
    """Match both residues at the same nonzero norm. Fail on any missing pair."""
    if min(m,n)<2 or bound<0:
        raise ValueError('bad modulus or search bound')
    pairs = sorted(set(requests))
    if not pairs:
        return
    left = {}
    for u in sorted({i for i,_ in pairs}):
        rows = left[u] = {}
        for x in representatives(u,m,bound):
            size = norm(d,*x)
            if size and gcd(size,h)==1 and (w:=primitive(d,x)) is not None:
                rows.setdefault(size,(x,w))
    result = []
    for u,v in pairs:
        hits = []
        for y in representatives(v,n,bound):
            size = norm(e,*y)
            if size in left[u]:
                x,w = left[u][size]
                hits.append((abs(size),x,y,w))
        if not hits:
            return
        _,x,y,w = min(hits)
        result.append((x,y,w))
    return result


def lean_rows(rows):
    if not rows:
        raise ValueError('missing witnesses')

    def vec(x):
        if len(x)!=3 or any(type(i) is not int for i in x):
            raise ValueError('expected an integer triple')
        return '⟨'+','.join(map(str,x))+'⟩'

    return '[\n  '+',\n  '.join(f'⟨{vec(x)},{vec(y)},{vec(w)}⟩' for x,y,w in rows)+']'
