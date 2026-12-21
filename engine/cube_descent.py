"""Find a common scale and a forced prime for a diagonal ternary cubic."""
from math import gcd, isqrt

import exhaustive
import forced
import jump


def search(poly):
    if set(poly)!={'aaa','bbb','ccc'}:
        return
    content = gcd(*poly.values())
    for z in 'abc':
        x,y = 'abc'.replace(z,'')
        if abs(poly[x*3])!=abs(poly[y*3]):
            continue
        # A*(x^3+y^3)=B*z^3 gives (A*x)^3+(A*y)^3=A^2*B*z^3.
        scale = -content if poly[z*3]>0 else content
        k = -(poly[x*3]//scale)**2*(poly[z*3]//scale)
        if k<=2 or k%9 not in (2,4,5,7):
            continue
        p = isqrt(k)
        if p*p!=k:
            p = k
        if p in forced.primes(1024) and (step:=forced.inverse(3,p)):
            return dict(z=z,k=k,scale=scale,map=step)


def discover(trees):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree,binders)
        except ValueError:
            continue
        if len(binders)==3 and (plan:=search(poly)):
            return dict(method='cube_descent',poly=poly,variables='abc',args=list(binders),plan=plan)


def emit(poly, variables, plan):
    z,k,scale = (plan[key] for key in ('z','k','scale'))
    x,y = variables.replace(z,'')
    a,b = poly[x*3]//scale,poly[y*3]//scale
    p = plan['map']['p']
    prop = f'∀ a b c : ℤ, {exhaustive.equation(poly)} → {z}=0'
    proof = (f'intro a b c eq\napply Adynatos.CubeDescent.zero (k:={k}) (p:={p}) '
             f'(by decide +kernel) (by decide) (by decide) (by decide) (by decide)\n'
             f'  ({forced.map_proof(plan["map"],3)}) (({a})*{x}) (({b})*{y}) {z}\n'
             f'apply Int.eq_of_mul_eq_mul_left (show ({scale}:ℤ)≠0 by decide)\n'
             f'linear_combination {a*a}*eq')
    return prop,proof
