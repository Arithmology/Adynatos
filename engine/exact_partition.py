"""Discover a divisor and a bounded quotient on s ≥ H > 0, 0 < a ≤ b."""
from math import isqrt
from jump import add,expr,substitute


def value(poly,**xs):
    def term(m,c):
        for v in m:
            c *= xs[v]
        return c
    return sum(term(m,c) for m,c in poly.items())


def directions(poly,minimum):
    """Try d=b+u*a. Retain a residual P(s) and a quadratic in a for fixed s,d."""
    for u in range(5):
        f = substitute(poly,{'b':{'b':1,'a':-u}})
        if any(t.count('a')>2 or ('a' in t and 'b' not in t) for t in f):
            continue
        p = {t:c for t,c in f.items() if 'b' not in t}
        if not p or not any('aa' in t for t in f):
            continue
        m = next((m for m in range(2,33) if all(value(p,s=i)%m for i in range(m))),None)
        if not m:
            continue
        top = max(map(len,p))
        scales = (1,-1,2,-2,4,-4,8,-8,16,-16,32,-32) if top else (1,-1)
        for L in range(1,17):
            # Here b denotes the new divisor. Expand in a-1, d-a and s-L*d.
            d = {'':1,'a':1,'b':1}
            subs = {'a':{'':1,'a':1},'b':d,'s':add({'s':1},d,L)}
            for signed in scales:
                h = {t:c*signed for t,c in f.items()}
                if abs(signed)>1:
                    h = add(h,{'s'*top:-1,'':minimum**top})
                cone = substitute(h,subs)
                if cone.get('',0)>0 and min(cone.values())>0:
                    yield dict(shear=u,limit=L,scale=signed,cone=cone,modulus=m,
                               residual=[p.get('s'*i,0) for i in range(top+1)],
                               terms=[{t.replace('a','').replace('b','',1):-c
                                       for t,c in f.items() if 'b' in t and t.count('a')==i}
                                      for i in (2,1,0)])
                    break
            else:
                continue
            break


def divisors(n):
    for i in range(1,isqrt(n)+1):
        if n%i==0:
            yield i
            if i*i!=n:
                yield n//i


def survivors(plan,r):
    """Replay the relaxed cell. A hit need not satisfy the original order after a shear."""
    P = plan['residual']
    L = plan['limit']
    residual = sum(c*r**i for i,c in enumerate(P))
    for d in divisors(abs(residual)):
        if not -d<=2*r<d:
            continue
        for q in range(L+1):
            s = q*d+r
            if not plan['minimum']<=s<L*d:
                continue
            A,B,C = (d*value(poly,s=s,b=d) for poly in plan['terms'])
            C -= sum(c*s**i for i,c in enumerate(P))
            D = B*B-4*A*C
            if not A:
                yield s,d,q,None
            elif D>=0 and (t:=isqrt(D))**2==D:
                for w in sorted({t,-t}):
                    a = (w-B)//(2*A)
                    if 1<=a<=d and A*a*a+B*a+C==0:
                        yield s,d,q,a


def plan(poly,minimum=1,radius=32):
    if (not isinstance(poly,dict) or not poly or any(
            not isinstance(t,str) or len(t)>8 or not set(t)<=set('abs') or
            t!=''.join(sorted(t)) or type(c) is not int or not c for t,c in poly.items())
            or type(minimum) is not int or minimum<1 or type(radius) is not int or radius<0):
        raise ValueError('expected a polynomial in a,b,s, a positive minimum and a natural radius')
    best = None
    for layout in directions(poly,minimum):
        p = layout['residual']
        stop = min(radius,abs(p[0])//2) if len(p)==1 else radius
        result = dict(layout,minimum=minimum,requested=radius)
        for i in range(stop+1):
            if any(next(survivors(result,r),None) for r in {i,-i}):
                stop = i-1
                break
        result.update(radius=stop,complete=len(p)==1 and 2*stop+1>=abs(p[0]))
        if result['complete']:
            return result
        if not best or stop>best['radius']:
            best = result
    return best


def emit(poly,cert):
    """Emit the implication from the original polynomial, including the cone proof."""
    if not isinstance(cert,dict) or cert!=plan(poly,cert.get('minimum'),cert.get('requested')):
        raise ValueError('incorrect partition certificate')
    u,L,H,R = (cert[k] for k in ('shear','limit','minimum','radius'))
    P,m,k = (cert[t] for t in ('residual','modulus','scale'))
    ns = 'Adynatos.ExactPartition'
    d = f'(b+{u}*a)' if u else 'b'
    def coefficient(t):
        names = ' '.join(v if any(v in m for m in t) else '_' for v in 'sb')
        return f'(fun {names} => {expr(t)})'
    terms = ', '.join(map(coefficient,cert['terms']))
    f = f'(⟨{P}, {terms}⟩ : {ns}.Form)'
    goal = f'{ns}.Cell {f} {L} s {d}'
    if R>=0:
        goal += f' ∧ ({R}:ℤ) < |{ns}.offset s {d}|'
    if cert['complete']:
        goal = 'False'
    prop = f'∀ s b a : ℤ, {H}≤s → 0<a → a≤b → {expr(poly)}=0 → {goal}'
    cone = expr(cert['cone'],{'a':'(a-1)','b':f'({d}-a)','s':f'(s-{L}*{d})'})
    proof = ['intro s b a hs ha hab eq', f'let f := {f}',
             f'have order : a≤{d} := by omega',
             f'have converted : {ns}.Eqn f s {d} a := by',
             f'  simp only [{ns}.Eqn,f,Adynatos.evalPoly]',
             '  linear_combination eq',
             f'have bound : s<{L}*{d} := by',
             '  by_contra! h',
             '  have low : 0≤a-1 := by omega',
             f'  have mid : 0≤{d}-a := by omega',
             f'  have high : 0≤s-{L}*{d} := by omega',
             f'  have pos : 0<{cone} := by positivity']
    if abs(k)>1 and len(P)>1:
        proof += [f'  have extra := pow_le_pow_left₀ (by decide : (0:ℤ)≤{H}) hs {len(P)-1}',
                  f'  linarith only [pos,extra,eq]']
    else:
        proof += ['  linarith only [pos,eq]']
    proof += [f'have cell := {ns}.cover (by omega : 0<s) (by omega : 0<{d}) (L:={L})',
              f'  bound ({ns}.nonzero (p:=f.P) (m:={m}) (by decide) (by decide +kernel)) converted']
    if R<0:
        proof.append('exact cell')
    else:
        proof += [f'have gap := {ns}.exclude (H:={H}) (R:={R}) hs ha order bound converted cell',
                  '  (by decide +kernel)']
        if cert['complete']:
            proof += ['obtain ⟨_,lo,hi,_,size⟩ := cell',
                      f'have cap : {d}.toNat ≤ {abs(P[0])} := by simpa [{ns}.Form.P,f,Adynatos.evalPoly] using size',
                      f'rcases abs_choice ({ns}.offset s {d}) with h|h <;> omega']
        else:
            proof.append('exact ⟨cell,gap⟩')
    return prop,'\n  '.join(proof)


def submit(cases,out,radius=32):
    from pathlib import Path
    from leanpipe import ROOT,certify,require,write_json
    require(isinstance(cases,dict) and cases,'expected named polynomials')
    inputs,claims,goals = {},{},{}
    for i,(tag,poly) in enumerate(cases.items()):
        cert = plan(poly,radius=radius)
        inputs[tag] = dict(poly=poly,plan=cert)
        if cert:
            claims[tag] = (f'ExactCases.case{i}',*emit(poly,cert))
        if not cert or not cert['complete']:
            goals[tag] = dict(status='UNKNOWN',reason='unexcluded cells' if cert else 'no partition')
    if claims:
        libs = {m:ROOT/'lean'/(m+'.lean') for m in ['Reduction','Sieve','Rules','ExactPartition']}
        certify(inputs,out,libs,claims,goals)
    else:
        folder = Path(out)
        require(not folder.exists() or not any(folder.iterdir()),'expected a fresh output directory')
        folder.mkdir(parents=True,exist_ok=True)
        write_json(folder/'inputs.json',inputs)
        write_json(folder/'obligations.json',goals)
    return {tag:'UNKNOWN' if tag in goals else 'PROVED' for tag in cases}


if __name__=='__main__':
    import argparse
    import json
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cases',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--radius',type=int,default=32)
    args = parser.parse_args()
    for tag,status in submit(json.loads(args.cases.read_text()),args.out,args.radius).items():
        print(tag,status)
