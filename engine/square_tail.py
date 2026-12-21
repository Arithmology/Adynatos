"""Recognize a scaled square against a cube of an even quadratic."""
from math import gcd,isqrt

import jump


def plan(poly,limit=128):
    """Match a*y²=(b*x²+r)³+c and find a verified start for both infinite tails."""
    for x,y in ('ab','ba'):
        if set(poly)-{x*6,x*4,x*2,y*2,''}:
            continue
        lead = poly.get(x*6,0)
        sign = 1 if lead>0 else -1
        a = -sign*poly.get(y*2,0)
        if not lead or a<=0:
            continue
        lo,hi = 1,1<<((abs(lead).bit_length()+2)//3)
        while lo<hi:
            mid = (lo+hi)//2
            if mid**3<abs(lead):
                lo = mid+1
            else:
                hi = mid
        b = lo
        r,rem = divmod(sign*poly.get(x*4,0),3*b*b)
        if b**3!=abs(lead) or rem or 3*b*r*r!=sign*poly.get(x*2,0):
            continue
        c = sign*poly.get('',0)-r**3
        A = gcd(a,b)
        m,n = isqrt(a//A),isqrt(b//A)
        if not c or (A*m*m,A*n*n)!=(a,b):
            continue
        h = max((4+n-1)//n,isqrt(4*abs(c)//b)+1,4*r*r//(A*n)+1)
        if h>limit:
            return None
        for i in range(h):
            u,v = divmod((b*i*i+r)**3+c,a)
            if not v and u>=0 and isqrt(u)**2==u:
                return None
        return dict(x=x,y=y,a=a,b=b,r=r,c=c,A=A,m=m,n=n,h=h)


def discover(trees):
    for tree in trees:
        variables = {}
        try:
            poly = jump.read_tree(tree,variables)
        except ValueError:
            continue
        if len(variables)==2 and (p:=plan(poly)):
            return dict(method='square_tail',poly=poly,variables='ab',args=list(variables),plan=p)


def emit(poly,variables,cert):
    if variables!='ab' or not cert or plan(poly)!=cert:
        raise ValueError('incorrect square tail certificate')
    x,y,a,b,r,c = (cert[k] for k in ('x','y','a','b','r','c'))
    prop = f'∀ a b : ℤ, {a}*{y}^2=({b}*{x}^2+({r}))^3+({c}) → False'
    args = ' '.join(f'({k}:={cert[k]})' for k in ('A','m','n','h'))
    proof = (f'intro a b eq\napply Adynatos.squareTail {args} '
             f'(a:={a}) (b:={b}) (r:={r}) (c:={c}) (x:={x}) (y:={y}) '
             ' <;> first | exact eq | decide +kernel')
    return prop,proof
