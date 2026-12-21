"""Exclude exact division on two complementary integer half-lines.

Lists are coefficients in ascending degree. Search may fail. Only a
replayed strict inequality and a divisibility proof exclude a solution.
"""
from fractions import Fraction
from math import lcm

from jump import read_tree
from power_gap import expr
from rays import expr as series, mul, shift, sub


def quotients(d,n):
    """Try constant bounds, then clear the polynomial quotient at infinity."""
    yield 1,[0]
    if len(n)<=len(d):
        return
    r = list(n)
    q = [0]*(len(n)-len(d)+1)
    for i in reversed(range(len(q))):
        q[i] = Fraction(r[i+len(d)-1],d[-1])
        for j,c in enumerate(d):
            r[i+j] -= q[i]*c
    scale = lcm(*(c.denominator for c in q))
    yield scale,[int(scale*c) for c in q]


def ray(d,n,h,direction):
    # Evaluate at t = h + direction*u with u >= 0. Fit the constant term
    # at u=0, then require both translated gaps to be strictly positive.
    def translate(f):
        return [c*direction**i for i,c in enumerate(shift(f,h))]
    a,b = translate(d),translate(n)
    if not a[0]:
        return
    s = 1 if a[0]>0 else -1
    for m,q in quotients(d,n):
        q[0] += m*b[0]//a[0]-translate(q)[0]
        r = sub(b,mul(a,translate(q)),s*m,s)
        upper = sub(a,r,s)
        if all(f[0]>0 and min(f)>=0 for f in (r,upper)):
            return dict(sign=s,m=s*m,q=[s*c for c in q],low=r,high=upper)


def gap(d,n):
    if len(d)<2 or not d[-1] or not any(n):
        return
    for cut in (0,-1,1,-2,2):
        left = ray(d,n,cut,-1)
        if left and (right:=ray(d,n,cut+1,1)):
            return dict(cut=cut,left=left,right=right)


def coeffs(p):
    values = [0]*(1+max(map(len,p),default=0))
    for term,c in p.items():
        values[len(term)] = c
    return values


def plan(poly):
    """Find a polynomial multiple D(t)*Y = N(t), including powers of Y."""
    names = sorted(set(''.join(poly)))
    if len(names)!=2:
        return
    for t,y in (names,names[::-1]):
        powers = {term.count(y) for term in poly if y in term}
        if len(powers)!=1:
            continue
        d = coeffs({k.replace(y,''):c for k,c in poly.items() if y in k})
        n = coeffs({k:-c for k,c in poly.items() if y not in k})
        if g:=gap(d,n):
            return dict(d=d,n=n,t=t,witness=y+'^'+str(powers.pop()),gap=g)


def discover(trees,divides):
    for tree in trees:
        binders = {}
        try:
            poly = read_tree(tree,binders)
        except ValueError:
            continue
        if p:=plan(poly):
            return dict(method='integrality',poly=poly,plan=p,
                        variables=''.join(binders.values()),args=list(binders))
    for den,num in divides:
        binders = {}
        try:
            d,n = (read_tree(tree,binders) for tree in (den,num))
        except ValueError:
            continue
        if len(binders)==1 and (g:=gap(coeffs(d),coeffs(n))):
            p = dict(d=coeffs(d),n=coeffs(n),t='a',gap=g)
            return dict(method='integrality',poly=n,plan=p,variables='a',args=list(binders))


def exclusion(d,n,cert,t='t'):
    """Lean proof of D(t) ∣ N(t) → False for a parameter already in scope."""
    if not cert or cert!=gap(d,n):
        raise ValueError('incorrect integrality certificate')
    cut = cert['cut']
    lines = ['intro divides',f'by_cases side : {t} ≤ ({cut})']
    for h,op,key in ((cut,'-','left'),(cut+1,'+','right')):
        p = cert[key]
        q = series(p['q'],f'(({h}) {op} u)')
        offset = f'({h})-{t}' if op=='-' else f'{t}-({h})'
        lines.extend([f'· obtain ⟨u,hu,rfl⟩ : ∃ u : ℤ, 0 ≤ u ∧ {t} = ({h}) {op} u := by',
                      f'    exact ⟨{offset}, by omega, by omega⟩',
                      f'  refine Adynatos.Integrality.gap divides ({p["sign"]}) ({p["m"]}) '
                      f'{q} (by decide) ?_ ?_'])
        for bound in ('low','high'):
            lines.extend([f'  · have pos : 0 < {series(p[bound],"u")} := by positivity',
                          '    convert pos using 1','    all_goals ring'])
    return '\n'.join(lines)


def emit(poly,variables,cert):
    t = cert['t']
    d,n = cert['d'],cert['n']
    div = f'{series(d,t)} ∣ {series(n,t)}'
    tail = exclusion(d,n,cert['gap'],t)
    if 'witness' not in cert:
        if variables!='a' or t!='a' or set(''.join(poly))-{'a'} or coeffs(poly)!=n:
            raise ValueError('incorrect dividend')
        return f'∀ a : ℤ, {div} → False','intro a\n'+tail
    if cert!=plan(poly):
        raise ValueError('incorrect polynomial decomposition')
    args = ' '.join(variables)
    prop = f'∀ {args} : ℤ, {expr(poly)} = 0 → False'
    proof = [f'intro {args} eq',f'suffices h : {div} → False by',
             f'  exact h ⟨{cert["witness"]},by linear_combination -eq⟩',tail]
    return prop,'\n'.join(proof)
