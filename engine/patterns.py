"""Discover two independent finite projections of a weighted cubic level."""
from itertools import combinations, product
from math import gcd

import tangent
from tangent import form, vector


def views(a,k,moduli):
    """Keep the shortest nontrivial list for each prime and observation."""
    best = {}
    for p,m in moduli:
        if p<2 or m%p or m<p:
            raise ValueError('expected a modulus divisible by the projection base')
        examples = {True:{},False:{}}
        for x in product(range(m),repeat=3):
            if (form(a,x)-k)%m:
                continue
            zeros = sum(1<<i for i,t in enumerate(x) if t%p==0)
            examples[True].setdefault(zeros,x)
            examples[False].setdefault(x[0]%p,x)
        for mask,rows in examples.items():
            size = len(rows)
            if not 1<size<(8 if mask else p):
                continue
            cost = (size,m)
            if (p,mask) not in best or cost<best[p,mask][0]:
                best[p,mask] = (cost,dict(modulus=m,p=p,zeros=mask,labels=sorted(rows)),rows)
    return list(best.values())


def combine(point,m,x,n):
    inv = pow(m,-1,n)
    return tuple(v+m*((w-v)*inv%n) for v,w in zip(point,x,strict=True)),m*n


def search(a,k,bound=2,moduli=((2,2),(2,4),(2,8),(3,3),(5,5),(7,7))):
    """Select small independent splits. Look for an escape in EVERY joint cell."""
    tangent.check_vector(a)
    if type(k) is not int:
        raise ValueError('expected an integer target')
    candidates = sorted(combinations(views(a,k,moduli),2),key=lambda pair:pair[0][0][0]*pair[1][0][0])
    for (_,u,us),(_,w,ws) in candidates:
        m,n = u['modulus'],w['modulus']
        if gcd(m,n)!=1:
            continue
        tests = [d for d in (9,8,7,5,11,13,17,19,23,29,31) if gcd(d,m*n)==1]
        base = tangent.obstruction(a,k,bound,tests)
        if not base:
            continue
        points = []
        for i,j in product(u['labels'],w['labels']):
            x,r = combine(base['point'],base['modulus'],us[i],m)
            y,s = combine(x,r,ws[j],n)
            if form(a,y)==k:
                break
            points.append(y)
        else:
            return dict(weights=a,target=k,views=[u,w],bound=bound,modulus=s,points=points)


def claim(name,plan):
    def view(w):
        return f"⟨{w['modulus']},{w['p']},{str(w['zeros']).lower()},{w['labels']}⟩"
    a = vector(plan['weights'])
    u,w = map(view,plan['views'])
    pts = '['+','.join(map(vector,plan['points']))+']'
    prop = f"Adynatos.Tangent.Trial {u} {w} {a} ({plan['target']}) {plan['modulus']} {plan['bound']}"
    side = 'Adynatos.Tangent.covering (by decide) (by decide) (by decide +kernel)'
    proof = (f'exact Adynatos.Tangent.trial (xs:={pts})\n'
             f'    ({side})\n    ({side})\n    (by decide) (by decide +kernel)')
    return name,prop,proof
