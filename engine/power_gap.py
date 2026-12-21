"""Discover a rational polynomial near an integer nth root. Lean checks the gap."""
from fractions import Fraction
from math import gcd,lcm

from jump import add,multiply,read_tree,substitute


def power(p,n):
    out = {'':1}
    for _ in range(n):
        out = multiply(out,p)
    return out


def root(c,n):
    lo,hi = 1,1<<((c.bit_length()+n-1)//n)
    while lo<hi:
        mid = (lo+hi)//2
        if mid**n<c:
            lo = mid+1
        else:
            hi = mid
    if lo**n==c:
        return lo


def centers(f,a,n,*,axis=None):
    """Cancel leading errors in graded lexicographic order, optionally prioritizing one axis."""
    def lead(p):
        return min(p,key=lambda t:(-t.count(axis) if axis else 0,-len(t),t))

    top = lead(f)
    if f[top]<=0 or len(top)%n or any(top.count(v)%n for v in set(top)):
        return
    c = Fraction(f[top],a)
    b,d = root(c.numerator,n),root(c.denominator,n)
    if not b or not d:
        return
    m = top[::n]
    q = {m:Fraction(b,d)}
    divisor = n*a*q[m]**(n-1)
    while True:
        L = lcm(*(c.denominator for c in q.values()))
        yield L,{t:int(c*L) for t,c in q.items()}
        rem = add(f,power(q,n),-a)
        if not rem:
            return
        t = lead(rem)
        term = t
        for v in m*(n-1):
            if v not in term:
                return
            term = term.replace(v,'',1)
        if term in q:
            return
        q[term] = rem[t]/divisor


def positive(p):
    return p.get('',0)>0 and all(c>0 for c in p.values())


def gaps(f,a,n,L,p):
    scaled = {t:c*L**n for t,c in f.items()}
    lower = add(scaled,power(add(p,{'':-1}),n),-a)
    upper = add({t:c*a for t,c in power(add(p,{'':1}),n).items()},scaled,-1)
    return lower,upper,add(scaled,power(p,n),-a)


def plan(poly):
    """Isolate a pure power and try strict bounds, then exclude the center."""
    for term,c in sorted(poly.items()):
        n = len(term)
        if not 2<=n<=8 or len(set(term))!=1 or not c:
            continue
        y = term[0]
        if any(y in t and t!=term for t in poly):
            continue
        a = abs(c)
        f = {t:(-v if c>0 else v) for t,v in poly.items() if t!=term and v}
        if not f or max(map(len,f))<n:
            continue
        try:
            for L,p in centers(f,a,n):
                if not positive(p):
                    continue
                lo,hi,r = gaps(f,a,n,L,p)
                if not positive(lo) or not positive(hi):
                    continue
                g = gcd(*(v for t,v in r.items() if t))
                signed = 1 if positive(r) else -1 if positive({t:-v for t,v in r.items()}) else 0
                if not signed and not (g and r.get('',0)%g):
                    continue
                tests = [p,lo,hi]+([r] if signed else [])
                nonneg = sorted({v for h in tests for t in h for v in t if t.count(v)%2})
                return dict(y=y,a=a,n=n,f=f,L=L,p=p,g=g,sign=signed,nonneg=nonneg)
        except ValueError:
            continue  # Respect the shared degree and term limits.


def tail(poly,v,limit):
    """Try translations v ↦ v+h. The caller must prove the tail bound."""
    h = 0
    while h<=limit:
        shifted = substitute(poly,{v:{v:1,'':h}})
        if cert:=plan(shifted):
            return h,shifted,cert
        h = 2*h+1


def discover(trees):
    for tree in trees:
        variables = {}
        try:
            poly = read_tree(tree,variables)
        except ValueError:
            continue
        if cert:=plan(poly):
            return dict(method='power_gap',poly=poly,variables='abcde'[:len(variables)],
                        args=list(variables),plan=cert)


def expr(p):
    def monomial(t):
        return ''.join(f'*{v}^{t.count(v)}' if t.count(v)>1 else '*'+v for v in sorted(set(t)))
    return ' + '.join((str(c) if c>0 else f'({c})')+monomial(t) for t,c in sorted(p.items())) or '0'


def emit(poly,variables,cert):
    if (not cert or not isinstance(variables,str) or not 'abcde'.startswith(variables) or
            not set(''.join(poly))<=set(variables) or cert!=plan(poly)):
        raise ValueError('incorrect power gap certificate')
    y,a,n,f,L,p,g,sign = (cert[k] for k in ('y','a','n','f','L','p','g','sign'))
    lo,hi,r = gaps(f,a,n,L,p)
    args = ' '.join(variables)
    conditions = ''.join(f'0≤{v} → ' for v in cert['nonneg'])
    prop = f'∀ {args} : ℤ, {conditions}{a}*{y}^{n}={expr(f)} → False'
    names = ''.join(f'h{v} ' for v in cert['nonneg'])
    proof = [f'intro {args} {names}eq',
             f'apply Adynatos.powerGap ({expr(p)}) {L} eq (by decide) (by positivity)']
    for h in (lo,hi):
        proof.append(f'· exact lt_of_lt_of_eq (show (0:ℤ)<{expr(h)} by positivity) (by ring)')
    if sign:
        lemma = 'ne_of_gt' if sign==1 else 'ne_of_lt'
        h = expr({t:c*sign for t,c in r.items()})
        flip = '' if sign==1 else 'rw [← neg_pos]\n  '
        proof.append(f'· apply {lemma}\n  {flip}exact lt_of_lt_of_eq (show (0:ℤ)<{h} by positivity) (by ring)')
    else:
        t = {m:c//g for m,c in r.items() if m}
        proof.append(f"· apply Adynatos.offCenter {g} ({r['']}) ({expr(t)}) (by decide +kernel)\n  ring")
    return prop,'\n'.join(proof)
