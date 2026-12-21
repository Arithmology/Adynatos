"""Exclude integer roots of a quadratic over an unbounded parameter region."""
from itertools import combinations_with_replacement
from math import gcd,isqrt

from jump import add,read_tree,substitute
from power_gap import expr


def product(x,y,z):
    return substitute({'xyz':1},{'x':x,'y':y,'z':z})


def remove(term,divisor):
    for v in divisor:
        term = term.replace(v,'',1)
    return term


def positive(poly,t):
    """Match negative terms with dominating multiples. Only t may be zero."""
    pool = {m:c for m,c in poly.items() if c>0}
    pairs = []
    for m,c in sorted(poly.items(),key=lambda item:-len(item[0])):
        need = -c
        if need<=0:
            continue
        for n in sorted(pool,key=len):
            if m.count(t)!=n.count(t) or remove(m,n):
                continue
            take = min(need,pool[n])
            pairs.append((m,remove(n,m),take))
            need -= take
            pool[n] -= take
            if not pool[n]:
                del pool[n]
            if not need:
                break
        if need:
            return
    if any(t not in m for m in pool):
        return pool,pairs


def thresholds(gaps,t):
    """Balance a negative monomial against a higher power of the growth variable."""
    terms = set()
    for poly in gaps:
        for m,c in poly.items():
            if c>=0:
                continue
            for n,b in poly.items():
                if b>0 and n.count(t)>m.count(t):
                    terms.add((remove(m,n),(-c+b-1)//b))
    terms = sorted(terms,key=lambda pair:(len(pair[0]),pair))[:24]
    yield {}
    for m,c in terms:
        yield {m:c}
    for (m,c),(n,b) in combinations_with_replacement(terms,2):
        yield add({m:c},{n:b})


def centers(A,B,C,t):
    """Try the linear estimate, then balance all three leading monomials."""
    def lead(p):
        return max(p,key=lambda m:(m.count(t),len(m),m))
    m,n = lead(B),lead(C)
    b,c = B[m],-C[n]
    if b<=0 or c<=0:
        return
    g = gcd(b,c)
    P = {remove(n,m):c//g}
    L = {remove(m,n):b//g}
    yield P,L
    yield add(P,{'':1}),L
    # If AC and B² have the same leading monomial, cancellation needs
    # the quadratic formula. Rationalize its positive root before scaling.
    k = lead(A)
    if sorted(k+n)!=sorted(m+m):
        return
    D = b*b+4*A[k]*c
    w = isqrt(D)
    if w*w==D:
        g = gcd(2*c,b+w)
        P = {remove(n,m):2*c//g}
        L = {remove(m,n):(b+w)//g}
        yield P,L
        yield add(P,{'':1}),L


def differences(A,B,C,P,L):
    def at(p):
        return add(add(product(A,p,p),product(B,L,p)),product(C,L,L))
    return add({},at(add(P,{'':-1})),-1),at(P)


def plan(poly,y='a',axis=None):
    """Positive parameters. An explicit growth axis enables conditional bounds."""
    if (not isinstance(y,str) or len(y)!=1 or y not in 'abcdefghijklmnopqrstuvwxyz' or
            not isinstance(poly,dict) or not poly or any(
                not isinstance(m,str) or len(m)>8 or m!=''.join(sorted(m)) or
                not set(m)<=set('abcdefghijklmnopqrstuvwxyz') or type(c) is not int or not c
                for m,c in poly.items())):
        raise ValueError('expected sorted monomials of degree at most eight')
    if max(m.count(y) for m in poly)!=2:
        return
    A,B,C = [{m.replace(y,''):c for m,c in poly.items() if m.count(y)==i}
             for i in (2,1,0)]
    if not B or not C or any(c<0 for c in A.values()):
        return
    partner = None
    if len(A)==1:
        m,c = next(iter(A.items()))
        if all(not remove(m,n) and b%c==0 for n,b in B.items()) and all(v<0 for v in C.values()):
            partner = {remove(n,m):b//c for n,b in B.items()}
    best = None
    axes = sorted(set(''.join(poly))-{y})
    if axis is not None and axis not in axes:
        raise ValueError('unknown growth parameter')
    for t in ([axis] if axis else axes):
        for P,L in centers(A,B,C,t):
            gaps = differences(A,B,C,P,L)
            if any(not gap or max(gap.values())<0 for gap in gaps):
                continue
            for h in (thresholds([B,*gaps],t) if axis else [{}]):
                if best and max(map(len,h),default=-1)>=max(map(len,best['bound'])):
                    continue
                shift = {t:add(h,{t:1})}
                if not all(positive(substitute(f,shift),t if h else '#') for f in (B,*gaps)):
                    continue
                cert = dict(y=y,t=t,axis=axis,A=A,B=B,C=C,P=P,L=L,bound=h,partner=partner)
                if not h:
                    return cert
                best = cert
    return best


def sign_proof(poly,t,h,kind):
    shift = {t:add(h,{t:1})}
    pool,pairs = positive(substitute(poly,shift),t if h else '#')
    signs = sorted({m for _,m,_ in pairs})
    steps = [f'have nonneg{i} : 0≤({expr({m:1})})-1 := by '
             f'have : 0<({expr({m:1})}) := (by positivity); omega'
             for i,m in enumerate(signs)]
    parts = [expr(pool)]
    for m,d,c in pairs:
        parts.append(f'{expr({m:c})}*({expr({d:1})}-1)')
    total = ' + '.join(parts)
    if h:
        total = total.replace(t,f'({t}-({expr(h)}))')
    if kind=='neg':
        steps.append('rw [← neg_pos]')
    elif kind=='nonneg':
        steps.append('apply le_of_lt')
    steps.append(f'exact lt_of_lt_of_eq (show (0:ℤ)<{total} by positivity) (by ring)')
    return '· '+'\n  '.join(steps)


def emit(poly,variables,cert):
    if (variables!=''.join(sorted(set(''.join(poly)))) or not isinstance(cert,dict)
            or cert!=plan(poly,cert.get('y'),cert.get('axis'))):
        raise ValueError('incorrect quadratic gap certificate')
    y,t,A,B,C,P,L,h = (cert[k] for k in ('y','t','A','B','C','P','L','bound'))
    args = ' '.join(variables)
    positive_vars = [v for v in variables if v!=y or not cert['partner']]
    domain = ''.join(f'0<{v} → ' for v in positive_vars)
    lower = f'{expr(h)}≤{t} → ' if h else ''
    prop = f'∀ {args} : ℤ, {domain}{lower}{expr(poly)}=0 → False'
    names = ''.join(f'h{v} ' for v in positive_vars)
    proof = [f'intro {args} {names}'+('bound ' if h else '')+'eq']
    if h:
        proof.append(f'have shifted : 0≤{t}-({expr(h)}) := sub_nonneg.mpr bound')
    abc = f'(A:={expr(A)}) (B:={expr(B)}) (C:={expr(C)})'
    root = f'h{y}.le (by linear_combination eq)'
    if cert['partner']:
        proof += [f'obtain ⟨other,pos,zero⟩ := Adynatos.positivePartner {abc} (y:={y})',
                  f'  (by positivity) (by rw [← neg_pos]; ring_nf; positivity)',
                  f'  ⟨{expr(cert["partner"])},by ring⟩ (by linear_combination eq)']
        root = 'pos.le zero'
    proof += [f'apply Adynatos.quadraticGap {abc}',
              f'  ({expr(P)}) ({expr(L)}) {root} (by positivity)',
              sign_proof(B,t,h,'nonneg'),'· positivity','· positivity']
    lo,hi = differences(A,B,C,P,L)
    proof += [sign_proof(lo,t,h,'neg'),sign_proof(hi,t,h,'pos')]
    return prop,'\n'.join(proof)


def discover(trees):
    for tree in trees:
        binders = {}
        try:
            poly = read_tree(tree,binders)
        except ValueError:
            continue
        if not 2<=len(binders)<=5 or len(poly)>16:
            continue
        variables = ''.join(binders.values())
        if set(variables)!=set(''.join(poly)):
            continue
        for y in variables:
            if max(m.count(y) for m in poly)!=2:
                continue
            sign = 1 if next(c for m,c in poly.items() if m.count(y)==2)>0 else -1
            oriented = {m:sign*c for m,c in poly.items()}
            if cert:=plan(oriented,y):
                return dict(method='quadratic_gap',poly=oriented,variables=variables,
                            args=list(binders),plan=cert)
