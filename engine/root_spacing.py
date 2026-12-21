"""Separate clustered integral roots via the nonsquare leading discriminant."""
from math import isqrt

from jump import add,substitute
from power_gap import centers,expr,positive


def quadratic(poly):
    if (not isinstance(poly,dict) or not poly or any(
            not isinstance(m,str) or not set(m)<=set('abcdefghijklmnopqrstuvwxyz') or m!=''.join(sorted(m))
            or len(m)>8 or type(c) is not int or not c for m,c in poly.items())):
        raise ValueError('use sorted lowercase monomials of degree at most eight')
    if max(m.count('y') for m in poly)!=2:
        return
    A,B,C = [{m.replace('y',''):c for m,c in poly.items() if m.count('y')==i}
             for i in (2,1,0)]
    return A,B,C


def square(p):
    return substitute({'aa':1},{'a':p})


def plan(poly):
    """Approximate sqrt(B²−4AC) by sqrt(D)*P/L through the constant term."""
    abc = quadratic(poly)
    if not abc:
        return
    A,B,C = abc
    f = add(square(B),substitute({'ac':1},{'a':A,'c':C}),-4)
    params = ''.join(sorted(set(''.join(poly))-set('ty')))
    degree = max((term.count('t') for term in f),default=0)
    if degree not in (2,4,6) or (params and degree!=6):
        return
    if any(term.count('t')==degree and term!='t'*degree for term in f):
        return
    D = f['t'*degree]
    if D<=0 or isqrt(D)**2==D:
        return
    for i in range(2,33):
        while D%(i*i)==0:
            D //= i*i
    for L,p in centers(f,D,2,axis='t'):
        rem = add({m:c*L*L for m,c in f.items()},square(p),-D)
        m = degree//2
        if any(term.count('t')>=m for term in rem):
            continue
        a = p['t'*m]
        if params:
            if a<2:
                p,L = {t:2*c for t,c in p.items()},2*L
                rem = {t:4*c for t,c in rem.items()}
            return dict(degree=m,D=D,L=L,p=p,rem=rem,params=params)
        bound = 1+abs(rem.get('t'*(m-1),0))//a
        scaled = {term:c*bound for term,c in p.items()}
        err = {'t'+term:c for term,c in rem.items()}
        signs = [p,add(scaled,err),add(scaled,err,-1)]
        for i in range(33):
            start = 2**i
            if all(positive(shift(g,start)) for g in signs):
                return dict(degree=m,D=D,L=L,p=p,rem=rem,bound=bound,start=start,
                            weight=(m+1)*bound*(2*D*a+1))


def shift(p,n):
    return substitute(p,{'t':{'t':1,'':n}})


def emit(poly,cert):
    if not cert or cert!=plan(poly):
        raise ValueError('incorrect spacing certificate')
    if 'params' in cert:
        return symbolic(poly,cert)
    m,D,L,p,r,C,N,W = (cert[k] for k in ('degree','D','L','p','rem','bound','start','weight'))
    A,B,_ = quadratic(poly)
    hit = f'(fun t : ℤ => ∃ y : ℤ, {expr(poly)}=0)'
    ns = 'Adynatos.RootSpacing'
    suffix = '' if m==3 else str(m)
    prop = f'{ns}.Spaced{suffix} {hit} {N} {W}'
    coefs = ' '.join(f'({v}:=({p.get("t"*(3-i),0)}))' for i,v in enumerate('abcd') if 3-i<=m)
    pc = '+'.join(f'({p.get("t"*i,0)})'+['','*t','*t^2','*t^3'][i] for i in range(m,-1,-1))
    proof = [f'apply {ns}.sparse{suffix} (D:={D}) (C:={C}) {coefs}',
             '  (by decide) (by decide +kernel) (by decide) (by decide)',
             'rintro t ht ⟨y,eq⟩',
             f'have nonneg : 0≤t-{N} := by omega',
             f'let z := {L}*(2*({expr(A)})*y+({expr(B)}))',
             f'have remainder : z^2-{D}*({expr(p)})^2={expr(r)} := by',
             f'  unfold z; linear_combination 4*{L}^2*({expr(A)})*eq',
             f'change 0<({pc} : ℤ) ∧ ∃ w : ℤ, t*|w^2-{D}*({pc})^2|≤{C}*({pc})',
             f'rw [show {pc}={expr(p)} by ring]',
             'refine ⟨?_,z,?_⟩']
    def prove(g):
        witness = expr(shift(g,N)).replace('t',f'(t-{N})')
        return f'exact lt_of_lt_of_eq (show (0:ℤ)<{witness} by positivity) (by ring)'
    proof += ['· '+prove(p),
              f'· rw [remainder,show t*|{expr(r)}|=|t*({expr(r)})| by',
              '    rw [abs_mul t,abs_of_nonneg (show 0≤t by omega)],abs_le]',
              '  constructor']
    scaled = {term:c*C for term,c in p.items()}
    for sign in (1,-1):
        gap = add(scaled,{'t'+term:c for term,c in r.items()},sign)
        proof += ['  · apply le_of_lt; rw [← sub_pos]', '    '+prove(gap)]
    return prop,'\n  '.join(proof)


def bounds(cert):
    D,p,r = (cert[k] for k in ('D','p','rem'))
    def coeff(g,n):
        return expr({m.replace('t',''):c for m,c in g.items() if m.count('t')==n})
    a,b,c,d = [coeff(p,i) for i in range(3,-1,-1)]
    f,g,h = [coeff(r,i) for i in range(2,-1,-1)]
    ns = 'Adynatos.RootSpacing'
    start = f'({ns}.start ({b}) ({c}) ({d}))'
    weight = f'(4*{ns}.start ({f}) ({g}) ({h})*(2*{D}*{a}+1))'
    return start,weight


def symbolic(poly,cert):
    """Allow arbitrary integer parameters in the lower sextic coefficients."""
    D,L,params = (cert[k] for k in ('D','L','params'))
    a = cert['p']['ttt']
    A,B,_ = quadratic(poly)
    ns = 'Adynatos.RootSpacing'
    hit = f'(fun t : ℤ => ∃ y : ℤ, {expr(poly)}=0)'
    start,weight = bounds(cert)
    args = ' '.join(params)
    prop = f'∀ {args} : ℤ, {ns}.Spaced {hit} {start} {weight}'
    proof = [f'intro {args}',f'apply {ns}.symbolic (D:={D}) (a:={a})',
             '  (by decide) (by decide +kernel) (by decide)',
             'rintro t ⟨y,eq⟩',
             f'refine ⟨{L}*(2*({expr(A)})*y+({expr(B)})),?_⟩',
             f'linear_combination 4*{L}^2*({expr(A)})*eq']
    return prop,'\n  '.join(proof)


def submit(cases,out):
    from pathlib import Path
    from leanpipe import certify
    root = Path(__file__).resolve().parents[1]
    claims,goals = {},{}
    for i,(tag,poly) in enumerate(cases.items()):
        goals[tag] = dict(status='UNKNOWN',remaining='settle individual integral roots')
        if cert:=plan(poly):
            claims[tag] = (f'RootSpacingClaim{i}',*emit(poly,cert))
    if not claims:
        raise ValueError('no spacing certificates')
    return certify(cases,out,{'RootSpacing':root/'lean/RootSpacing.lean'},claims,goals)


if __name__=='__main__':
    import argparse
    import json
    from pathlib import Path
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cases',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True)
    args = parser.parse_args()
    audit = submit(json.loads(args.cases.read_text()),args.out)
    print(audit['lean'],audit['nanoda'],len(audit['roots']),'spacing bounds')
