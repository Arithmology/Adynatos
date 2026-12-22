"""Search a ternary equation as a binary quadratic with an integer parameter."""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm

import exhaustive
import jump
import norm_factor
from jump import add, multiply as mul
from norm_factor import scale


def divide(f, d):
    """Polynomial division in the parameter over the rationals."""
    q = {}
    top = max(d,key=len)
    while f and len(t:=max(f,key=len))>=len(top):
        u = t[len(top):]
        q[u] = Fraction(f[t],d[top])
        f = add(f,mul({u:q[u]},d),-1)
    return q,f


def integral(f):
    if any(c.denominator!=1 for c in f.values()):
        raise ValueError('nonintegral coefficient')
    return {t:int(c) for t,c in f.items() if c}


def factors(f, x, bound=8):
    """Propose primitive linear and quadratic factors, including nonmonic ones."""
    lead = f[max(f,key=len)]
    tail = f[min(f,key=len)]
    for a,c in product(range(1,bound+1),range(-8,9)):
        if lead%a or (c and tail%c) or (not c and '' in f):
            continue
        for b in [None,*range(-8,9)]:
            if gcd(a,b or 0,c)!=1:
                continue
            d = {x:a,'':c} if b is None else {x+x:a,x:b,'':c}
            d = integral(d)
            e,r = divide(f,d)
            if not r:
                yield d,integral(e)


def combine(d, e):
    """Clear denominators in a Bézout identity for two univariate polynomials."""
    s,t = {},{'':1}
    f,h = d,e
    while h:
        q,r = divide(f,h)
        f,h = h,r
        s,t = t,add(s,mul(q,t),-1)
    if set(f)!={''}:
        return
    t = scale(s,Fraction(1,f['']))
    s,_ = divide(add({'':1},mul(t,e),-1),d)
    k = lcm(*(c.denominator for c in [*s.values(),*t.values()]))
    if k<=65536:
        return integral(scale(s,k)),integral(scale(t,k)),k


def characters(delta, d, x, bound=8):
    """Reduce the discriminant to a small constant times a square modulo d."""
    _,r = divide(delta,d)
    if not r:
        return
    for u,v in [(0,1),*((u,v) for u in range(1,5) for v in range(-4,5)
                        if gcd(u,v)==1 and x in r)]:
        w = integral({x:u,'':v})
        _,sq = divide(mul(w,w),d)
        if sq.keys()!=r.keys():
            continue
        term = next(iter(r))
        ratio = Fraction(r[term],sq[term])
        if scale(sq,ratio)!=r:
            continue
        # ratio = a*(b/l)^2
        n = ratio.numerator*ratio.denominator
        for m in range(1,bound+1):
            b = isqrt(abs(n)//m)
            if m*b*b!=abs(n):
                continue
            a = m if n>0 else -m
            if a==1:
                break
            l = ratio.denominator
            g = gcd(b,l)
            l,w = l//g,scale(w,b//g)
            h,_ = divide(add(scale(delta,l*l),mul(w,w),-a),d)
            yield a,l,w,integral(h)
            break


def coefficients(poly, x, y, z):
    parts = {t:{} for t in (y+y,''.join(sorted(y+z)),z+z,y,z,'')}
    for t,c in poly.items():
        key = t.replace(x,'')
        if key not in parts:
            return
        parts[key][x*t.count(x)] = c
    return tuple(parts.values())


def norm(poly, x, y, z):
    """Complete both squares in A*y²+B*y*z+C*z²+D*y+E*z+F."""
    parts = coefficients(poly,x,y,z)
    if not parts:
        return
    A,B,C,D,E,F = parts
    delta = add(mul(B,B),mul(A,C),-4)
    if not A or not delta:
        return
    # u² - delta*v² = f - 4*A*delta*poly
    u = add(add(mul(delta,{z:1}),mul(B,D)),mul(A,E),-2)
    v = add(add(scale(mul(A,{y:1}),2),mul(B,{z:1})),D)
    H = add(add(mul(A,mul(E,E)),mul(C,mul(D,D))),mul(B,mul(D,E)),-1)
    f = scale(mul(A,add(H,mul(delta,F))),4)
    if f:
        return delta,u,v,f,scale(mul(A,delta),4)


def positive(d, x, delta, f):
    if squares:=norm_factor.positive(d,x):
        return dict(squares=squares)
    if set(d)-{x,''} or not d.get(x):
        return
    # On d<0, show f<0 and delta≤0, impossible for u²-delta*v².
    a,c = d[x],d.get('',0)
    step = -1 if a>0 else 1
    end = (-c-1)//a if a>0 else c//(-a)+1
    sub = {x:integral({x:step,'':end})}
    D,F = (jump.substitute(g,sub) for g in (delta,f))
    if F.get('',0)<0 and all(v<=0 for v in [*D.values(),*F.values()]):
        return dict(step=step,end=end,D=D,F=F)


def reductions(x, form, bound=8):
    delta,u,v,f,coeff = form
    for factor,other in factors(f,x,bound):
        for a,l,r,h in characters(delta,factor,x,bound):
            w = scale(mul(r,other),l*l)
            comb = combine(factor,w)
            if not comb:
                continue
            s,t,n = comb
            test = norm_factor.exceptions(a,1,n,factor,w,x)
            if not test:
                continue
            yield dict(x=x,a=a,g=1,k=n,d=factor,e=w,delta=delta,u=u,v=v,
                       coeff=coeff,other=other,l=l,r=r,h=h,s=s,t=t,primes=test[0],miss=test[1])


def obstruction(poly, vs, x, form, cache):
    delta,_,_,f,_ = form
    for p in reductions(x,form):
        a = p['a']
        for sign in ([1,-1] if a<0 else [1]):
            d = scale(p['d'],sign)
            pos = positive(d,x,delta,f) if a<0 else None
            if a<0 and not pos:
                continue
            hit = norm_factor.refinement(poly,vs,x,d,a,cache,limit=4096)
            if hit and all(i in (1,2) for i,_ in hit[1]):
                for key in ('d','e','other','h','s','t'):
                    p[key] = scale(p[key],sign)
                return dict(p,pos=pos,tables=hit[0],cases=hit[1])


def search(poly, vs):
    for x in vs:
        y,z = vs.replace(x,'')
        cache = {}
        for j,k in ((y,z),(z,y)):
            form = norm(poly,x,j,k)
            if form and (plan:=obstruction(poly,vs,x,form,cache)):
                return plan


def discover(trees, find=search, method='conic'):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree,binders)
            if len(binders)!=3 or len(poly)>24 or '' not in poly or max(map(len,poly))>4:
                continue
            if plan:=find(poly,'abc'):
                return dict(method=method,poly=poly,variables='abc',args=list(binders),plan=plan)
        except ValueError:
            continue


def sign_proof(p):
    pos = p['pos']
    if not pos:
        return []
    if 'squares' in pos:
        facts = ', '.join(f'sq_nonneg ({t})' for t in pos['squares'])
        return [f'have hd : 0 ≤ d := by dsimp [d]; nlinarith only [{facts}]']
    x = p['x']
    f,g = (jump.expr(scale(pos[k],-1),{x:'w'}) for k in ('F','D'))
    shift = f'({pos["end"]})+({pos["step"]})*w'
    u,v = (jump.expr(p[k],{x:f'({shift})'}) for k in ('u','v'))
    return ['have hd : 0 ≤ d := by','  by_contra! neg','  dsimp [d] at neg',
            f'  obtain ⟨w,hw,rfl⟩ : ∃ w : ℤ, 0≤w ∧ {x}={shift} := by',
            f'    exact ⟨({pos["step"]})*({x}-({pos["end"]})),by omega,by omega⟩',
            '  dsimp [d] at fac',f'  have pos : 0 < ({f} : ℤ) := by positivity',
            f'  have coef : 0 ≤ ({g} : ℤ) := by positivity',
            f'  have le := mul_nonneg coef (sq_nonneg ({v} : ℤ))',
            f'  nlinarith only [fac,pos,le,sq_nonneg ({u} : ℤ)]']


def identities(p):
    a,l,k = p['a'],p['l'],p['k']
    d,e,u,v,D,c,r,h,s,t = (jump.expr(p[key]) for key in
                            ('d','other','u','v','delta','coeff','r','h','s','t'))
    return [f'let d : ℤ := {d}',
             f'let e : ℤ := ({r})*{l}^2*({e})',
             f'have fac : d*({e})=({u})^2-({D})*({v})^2 := by',
             f'  dsimp [d]; linear_combination ({c})*eq',
             f'have red : {l}^2*({D})-({a})*({r})^2=d*({h}) := by dsimp [d]; ring',
             f'have comb : ({s})*d+({t})*e={k} := by dsimp [d,e]; ring']


def emit(poly, variables, p):
    prop = f'∀ {" ".join(variables)} : ℤ, {exhaustive.equation(poly)} → False'
    a,l,r = p['a'],p['l'],jump.expr(p['r'])
    d = jump.expr(p['d'])
    lines = [f'intro {" ".join(variables)} eq',*identities(p)]
    lines += sign_proof(p)
    lines += norm_factor.exclusion(p)
    lines += norm_factor.table_proof(poly,variables,p,'d')
    period = 4*abs(a)
    classes = {j for _,j in p['cases']}
    if a>0:
        classes |= {-j%period for j in classes}
    cover = ' ∨ '.join(f'n % {period} = {j}' for j in sorted(classes))
    lines += [f'have deny (n : ℕ) (g : ℤ) (strip : d=n*g) (small : g ∣ 2) (hit : {cover}) : False := by',
              f'  refine Adynatos.NormFactor.variableNorm (a:=({a})) (l:={l}) (r:={r})',
              '    fac red comb strip small (by omega) ?_ (by simp only [one_mul] at exclude; exact exclude)']
    if len(classes)==1:
        lines.append('  norm_num [hit]')
    else:
        lines.append('  rcases hit with '+'|'.join('h' for _ in classes)+' <;> norm_num [h]')
    lines += ['dsimp [d] at *']
    if a>0:
        lines.append(f'by_cases sign : 0 ≤ ({d} : ℤ)')
    sizes = sorted({s for s,_ in p['cases']})
    for sign in ([1,-1] if a>0 else [1]):
        prefix = '· ' if a>0 else ''
        if len(sizes)>1:
            lines.append(f'{prefix}by_cases even : ({d} : ℤ)%2=0')
            prefix = ' '*len(prefix)+'· '
        for i in reversed(sizes):
            lines.append(f'{prefix}exact deny ((({sign})*({d})/{i} : ℤ).toNat) ({sign*i}) (by omega) (by decide) (by omega)')
    return prop,'\n'.join(lines)
