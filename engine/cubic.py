"""Reduce a completed square plus a constant equal to four times a cube."""
from math import isqrt

import exhaustive
import jump


def represented(a, n):
    """Can a*z²=n for an integer z and a nonnegative coefficient?"""
    if not a:
        return n==0
    return n>=0 and a*isqrt(n//a)**2==n


def window(a, b):
    """Check all possible minima and both branches of the cubic covariant."""
    if min(a,b)<=0:
        return
    L = isqrt(a*b//3)
    M = isqrt(4*L**3//b)
    V = isqrt(L//a)
    if L>32 or L*M>512:
        return
    if any(represented(3*v*v,a*(b-4*v**3)) for v in range(-V,V+1)):
        return
    if any(represented(a,4*p**3-b*f*f) for p in range(1,L+1) for f in range(1,M+1)):
        return
    return dict(a=a,b=b,L=L,M=M,V=V)


def search(poly):
    """Match scale*P = a*w² + b - 4*u³ for integral affine u and w."""
    for x,y in ('ab','ba'):
        if set(poly)-{x*3,x*2,x,y*2,y,'ab',''}:
            continue
        lead = poly.get(x*3,0)
        if not lead or 4%lead:
            continue
        scale = -4//lead
        q = jump.add({},poly,scale)
        for k in (2,1):
            a,rem = divmod(q.get(y*2,0),k*k)
            if a<=0 or rem:
                continue
            h = 2*a*k
            if q.get('ab',0)%h or q.get(y,0)%h:
                continue
            w = jump.add({y:k},{x:q.get('ab',0)//h,'':q.get(y,0)//h})
            rest = jump.add(q,jump.multiply(w,w),-a)
            u = jump.add({x:1},{'':-rest.get(x*2,0)//12})
            c = jump.add(rest,jump.multiply(u,jump.multiply(u,u)),4)
            if set(c)=={''} and (plan:=window(a,c[''])):
                return dict(plan,u=u,w=w,scale=scale)


def discover(trees):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree,binders)
        except ValueError:
            continue
        if len(binders)==2 and (plan:=search(poly)):
            return dict(method='cubic',poly=poly,variables='ab',args=list(binders),plan=plan)


def emit(poly, variables, plan):
    prop = f'∀ a b : ℤ, {exhaustive.equation(poly)} → False'
    bounds = ' '.join(f'({k}:={plan[k]})' for k in ('a','b','L','M','V'))
    proof = (f'intro a b eq\napply Adynatos.cubeWindow {bounds} '
             f'(u:={jump.expr(plan["u"])}) (w:={jump.expr(plan["w"])})\n'
             f'all_goals first | decide +kernel | linear_combination ({plan["scale"]})*eq')
    return prop,proof
