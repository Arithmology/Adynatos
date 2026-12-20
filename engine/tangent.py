"""Search tangent transformations of weighted diagonal cubics in three variables."""
from itertools import product
from math import gcd


def axes(bound):
    """Primitive normals, identifying opposite signs."""
    if type(bound) is not int or bound<1:
        raise ValueError('positive integral bound required')
    return [h for h in product(range(-bound,bound+1),repeat=3)
            if gcd(*h)==1 and h>tuple(-i for i in h)]


def check_vector(v):
    if len(v)!=3 or any(type(i) is not int for i in v):
        raise ValueError('expected three integers')


def form(weights, point):
    return sum(a*x**3 for a,x in zip(weights,point,strict=True))


def fractions(weights, point, normal):
    """Return the tangent direction, common denominator and displacement numerators."""
    a,b,c = (w*x*x for w,x in zip(weights,point,strict=True))
    i,j,l = normal
    v = (b*l-c*j,c*i-a*l,a*j-b*i)
    d = form(weights,v)
    n = 3*sum(w*x*t*t for w,x,t in zip(weights,point,v))
    return v,d,tuple(n*t for t in v)


def descend(weights, point, bound=2):
    """At an actual solution, accept only exact, strictly smaller steps."""
    check_vector(weights)
    check_vector(point)
    top = max(map(abs,point))
    best = None
    for h in axes(bound):
        v,d,nums = fractions(weights,point,h)
        if not d or any(n%d for n in nums):
            continue
        y = tuple(x-n//d for x,n in zip(point,nums))
        size = max(map(abs,y))
        if size<top and form(weights,y)==form(weights,point):
            best = dict(point=point,normal=h,direction=v,denominator=d,
                        numerators=nums,image=y)
            top = size
    return best


def blocked(weights, point, normal, modulus):
    _,d,nums = fractions(weights,point,normal)
    return any(n%gcd(d,modulus) for n in nums)


def obstruction(weights, target, bound=2, moduli=(9,8,7,5,11,13,17,19,23,29,31)):
    """Combine local witnesses into a single residue triple by CRT.

    This tests what follows from the equation modulo that integer. It never
    promotes a modular witness to a solution or rules out an integer point.
    """
    check_vector(weights)
    if type(target) is not int:
        raise ValueError('expected an integer target')
    normals = axes(bound)
    todo = normals.copy()
    point, modulus = (0,0,0), 1
    trace = []
    for m in moduli:
        if m<2 or gcd(m,modulus)!=1:
            continue
        best = []
        for x in product(range(m),repeat=3):
            if (form(weights,x)-target)%m:
                continue
            hits = [h for h in todo if blocked(weights,x,h,m)]
            if len(hits)>len(best):
                best,local = hits,x
                if len(best)==len(todo):
                    break
        if not best:
            continue
        inv = pow(modulus,-1,m)
        point = tuple(v+modulus*((w-v)*inv%m) for v,w in zip(point,local))
        modulus *= m
        trace.append(dict(modulus=m,point=local,blocked=len(best)))
        todo = [h for h in todo if h not in best]
        if not todo:
            return dict(bound=bound,count=len(normals),modulus=modulus,point=point,trace=trace)
    return None


def vector(values):
    return '('+','.join(map(str,values))+')'


def claim(tag,weights,target,cert):
    """Prove the obstruction and the all-directions limitation in Lean."""
    a,x = vector(weights),vector(cert['point'])
    b,m = cert['bound'],cert['modulus']
    prop = f'Adynatos.Tangent.Limits {a} ({target}) {b}'
    proof = (f'exact Adynatos.Tangent.limits (x:={x}) (m:={m}) '
             '(by decide +kernel) (by decide +kernel) (by decide) '
             '(by decide +kernel) (by decide +kernel)')
    return tag,prop,proof
