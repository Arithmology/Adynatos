"""Exclude d(t) v (v+s(t)) = r(t) using the same quotient throughout."""
from fractions import Fraction
from math import isqrt, lcm

import integrality
import jump
from power_gap import expr
from rays import mul, sub, shift, expr as series

NS = 'Adynatos.Coupled'


def trim(f):
    i = len(f)
    while i>1 and not f[i-1]:
        i -= 1
    return f[:i]


def value(f,x):
    return sum(c*x**i for i,c in enumerate(f))


def divide(n,d):
    """Polynomial division over the rationals. A remainder is never discarded."""
    r = list(n)
    q = [0]*max(1,len(n)-len(d)+1)
    for i in reversed(range(len(n)-len(d)+1)):
        q[i] = Fraction(r[i+len(d)-1],d[-1])
        for j,c in enumerate(d):
            r[i+j] -= q[i]*c
    if not any(r):
        m = lcm(*(c.denominator for c in q))
        return m,[int(c*m) for c in q]


def centre(g):
    """Match the high terms of a square and clear all denominators."""
    k = (len(g)-1)//2
    if len(g)%2==0 or g[-1]<=0 or isqrt(g[-1])**2!=g[-1]:
        return
    a = [0]*k+[isqrt(g[-1])]
    for i in reversed(range(k)):
        a[i] = Fraction(g[k+i]-mul(a,a)[k+i],2*a[k])
    scale = lcm(*(c.denominator for c in a))
    return scale,[int(c*scale) for c in a]


def discriminant(d,s,r):
    division = divide(r,d)
    if not division:
        return
    m,q = division
    g = trim(sub(mul(s,s),q,m*m,-4*m))
    root = centre(g)
    if root:
        scale,a = root
        return m*scale,a,[scale**2*c for c in g]


def translated(f,x,sign):
    return [c*sign**i for i,c in enumerate(shift(f,x))]


def positive(f):
    return f[0]>0 and min(f)>=0


def tail(d,r,disc,x,sign):
    if not disc:
        if result:=integrality.ray(d,r,x,sign):
            return dict(kind='division',**result)
        return
    den = translated(d,x,sign)
    orient = 1 if den[0]>0 else -1
    if not positive([c*orient for c in den]):
        return
    m,a,g = disc
    for direction in (1,-1):
        for delta in (0,-1):
            p = sub(a,[delta],direction,-1)
            lo = sub(g,mul(p,p))
            top = sub(p,[1],1,-1)
            hi = sub(mul(top,top),g)
            if (min(translated(p,x,sign))>=0 and positive(translated(lo,x,sign))
                    and positive(translated(hi,x,sign))):
                return dict(kind='square',orient=orient,m=m,p=p,g=g)


def point(d,s,r):
    if not d:
        return ('zero',0) if r else None
    if r%d:
        return 'division',0
    z = s*s+4*(r//d)
    p = isqrt(max(0,z))
    if z!=p*p:
        return 'square',p


def plan(d,s,r,limit=32):
    if not any(d) or not any(r):
        return
    disc = discriminant(d,s,r)
    points = {}
    for radius in range(limit+1):
        for t in ([-radius,radius] if radius else [0]):
            reason = point(*(value(f,t) for f in (d,s,r)))
            if not reason:
                return
            points[t] = reason
        ends = [tail(d,r,disc,(radius+1)*j,j) for j in (-1,1)]
        if all(ends):
            return dict(d=d,s=s,r=r,points=points,ends=ends)


def extract(poly,x,v):
    if not poly or set(''.join(poly))!={x,v} or max(map(len,poly))>12:
        return
    if max(t.count(v) for t in poly)!=2:
        return
    def coeff(j):
        return integrality.coeffs({t.replace(v,''):c for t,c in poly.items() if t.count(v)==j})
    d,b,r = coeff(2),coeff(1),[-c for c in coeff(0)]
    if len(d)<2:
        return
    quotient = divide(b,d)
    if quotient and quotient[0]==1:
        return d,quotient[1],r


def search(poly):
    for x,v in ('ab','ba'):
        data = extract(poly,x,v)
        if data and (p:=plan(*data)):
            return dict(x=x,v=v,**p)


def discover(trees):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree,binders)
        except ValueError:
            continue
        if len(binders)==2 and (p:=search(poly)):
            return dict(method='coupled',poly=poly,variables='ab',args=list(binders),plan=p)


def side(f,j,x):
    op = '-' if j<0 else '+'
    arg = f'(({x}) {op} z)'
    lines = [f'· obtain ⟨z,hz,rfl⟩ : ∃ z : ℤ, 0≤z ∧ t={arg} :=',
             f'    ⟨({j})*(t-({x})),by omega,by omega⟩']
    if f['kind']=='division':
        lines += [f'  refine {NS}.remainder ({f["sign"]}) ({f["m"]}) {series(f["q"],arg)} '
                  '(by decide) ?_ ?_ h',
                  '  all_goals rw [←sub_pos]; ring_nf; positivity']
    else:
        pos = 'gt' if f['orient']>0 else 'lt'
        lines += [f'  refine {NS}.between {f["m"]} {series(f["p"],arg)} {series(f["g"],arg)} '
                  '?_ ?_ ?_ ?_ ?_ h',
                  f'  · apply ne_of_{pos}; rw [←sub_pos]; ring_nf; positivity',
                  '  · ring','  · ring_nf; positivity',
                  '  all_goals rw [←sub_pos]; ring_nf; positivity']
    return lines


def emit(poly,variables,cert):
    if variables!='ab' or not cert or cert!=search(poly):
        raise ValueError('inconsistent coupled certificate')
    x,v = cert['x'],cert['v']
    d,s,r = [series(cert[key]) for key in ('d','s','r')]
    claim = f'∀ a b : ℤ, {expr(poly)} = 0 → False'
    lines = ['intro a b eq',f'suffices deny : ∀ t : ℤ, {NS}.Joint {d} {s} {r} → False by',
             f'  apply deny {x}',f'  apply {NS}.necessary (v:={v})','  linear_combination eq',
             'intro t h']
    radius = max(cert['points'])
    for j,f in zip((-1,1),cert['ends']):
        start = (radius+1)*j
        lines.append(f'by_cases side{len(lines)} : ({j})*t≥{radius+1}')
        lines.extend(side(f,j,start))
    vals = sorted(cert['points'])
    lines += ['have cases : '+' ∨ '.join(f't=({i})' for i in vals)+' := by omega',
              'rcases cases with '+'|'.join('rfl' for _ in vals)]
    for i in vals:
        lines.append(f'· exact {NS}.point {cert["points"][i][1]} (by decide +kernel) h')
    return claim,'\n'.join(lines)


def moving(q,s,r,limit=24):
    """For affine s and cubic r, find h=t+a*u*n² and an integral square centre.

    The constant quotient remains an unknown. Only the difference of the
    two numerators is divided symbolically. No rational roots are rounded.
    """
    from power_gap import centers, power

    if q<=0 or not 1<=len(s)<=2 or len(r)!=4 or not r[-1]:
        return
    root = {'h'*j:c for j,c in enumerate(r) if c}
    total = {'h'*j:c for j,c in enumerate(s) if c}
    base = jump.substitute(root,{'h':{'t':1}})
    for a in range(1,limit+1):
        sub = {'h':{'t':1,'nnu':a}}
        rhs = jump.substitute(root,sub)
        delta = jump.add(rhs,base,-1)
        if any(c%q or 'u' not in t for t,c in delta.items()):
            continue
        quotient = {t.replace('u','',1):c//q for t,c in delta.items()}
        shift = jump.add(jump.substitute(total,sub),{'u':1})
        disc = jump.add(power(shift,2),quotient,4)
        if not disc:
            continue
        for scale,p in centers(disc,1,2,axis='n'):
            rem = jump.add(disc,power(p,2),-1)
            if scale==1 and max((t.count('n') for t in rem),default=0)<max(t.count('n') for t in p):
                return dict(step=a,shift=shift,rhs=rhs,base=base,quotient=quotient,p=p,rem=rem)


def emit_moving(q,s,r):
    plan = moving(q,s,r)
    if not plan:
        return
    shift,rhs,base,diff,p,rem = [expr(plan[k]) for k in ('shift','rhs','base','quotient','p','rem')]
    prop = (f'∀ u t n : ℤ, {NS}.Joint ({q}*u) ({shift}) ({rhs}) → '
            f'∃ z : ℤ, {q}*u*z=({base}) ∧ ∃ w : ℤ, w^2=({p})^2+({rem})+4*z')
    proof = (f'rintro u t n ⟨Q,w,eq,sq⟩\nrefine ⟨Q-({diff}),?_,w,?_⟩\n'
             '· linear_combination eq\nrw [sq]\nring')
    return prop,proof
