"""Independent arithmetic cross-check of Booker–Sutherland Definition 3.1.

Use only the exported integers. This finite computation has no role in the
Lean proofs. The input triples deliberately have nonzero symbols.
"""
import json
from itertools import combinations
from pathlib import Path
import sys


def factors(n):
    p = 2
    while p*p<=n:
        while n%p==0:
            yield p
            n //= p
        p += 1
    if n>1:
        yield n


def exponent(p,x,y):
    # zeta*x + zeta^2*y = -y + (x-y)*zeta, zeta^2 + zeta + 1 = 0.
    if p%3==1:
        # Two primes above p. Read each answer against its own image of zeta.
        indices = []
        for zeta in range(p):
            if (zeta*zeta+zeta+1)%p==0:
                value = pow(-y+(x-y)*zeta,(p-1)//3,p)
                indices.append([1,zeta,zeta*zeta%p].index(value))
        if len(indices)!=2:
            raise ValueError('incomplete split')
        return sum(indices)%3
    if p%3!=2:
        raise ValueError('ramified prime')
    # One prime of norm p^2. Use the basis (1,zeta) over the prime field.
    a,b = 1,0
    for _ in range((p*p-1)//3):
        a,b = (-a*y-b*(x-y))%p,(a*(x-y)-b*x)%p
    return [(1,0),(0,1),(p-1,p-1)].index((a,b))


def check(k,row):
    x,y,z,d = (row[key] for key in ('x','y','z','r'))
    eps = 1 if k%9==3 else -1
    sign = 1 if d%3==1 else -1
    if k%9!=3*eps%9 or d%3==0 or (x+y+eps*sign*d)%(27*k):
        raise ValueError('signed pair sum')
    if (x**3+y**3+z**3-k)%(81*k) or (k-z**3)%d:
        raise ValueError('equation or divisor')
    primes = list(factors(k//3))
    if any(primes.count(p)>2 for p in primes) or any(t%3!=eps%3 for t in (x,y,z)):
        raise ValueError('target or residues outside scope')
    indices = [(eps*((b-a)//3)+sum(exponent(p,a,b) for p in primes))%3
               for a,b in combinations((x,y,z),2)]
    if indices!=[0,0,0]:
        raise ValueError((k,indices))
    return indices


if __name__=='__main__':
    data = json.loads((Path(sys.argv[1])/'inputs.json').read_text())
    for k,item in data.items():
        if 'example' in item:
            print(k,'exponents of zeta',check(int(k),item['example']))
