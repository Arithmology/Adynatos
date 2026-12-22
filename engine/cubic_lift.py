"""Search for local lifts of y²=(ax³+bx+k)²−4c². Never infer global existence."""
from math import gcd

PRIMES = (2,3,5,7,11,13)


def line(a,b,k,c,p):
    def attempt(kind,point,coefs):
        q = gcd(*coefs)
        if q:
            terms = [v//q for v in coefs]
            if terms[-2]%p and not terms[-1]%p:
                return kind,[*point,q,*terms,pow(terms[-2],-1,p)]
    for m in (1,p,p*p):
        for x in range(4*p):
            g = a*x**3+b*x+k
            for s in (-1,1):
                f = [a*m**3,3*a*x*m*m,(3*a*x*x+b)*m,g-2*c*s]
                if proof:=attempt('left',[x,m,s],f):
                    return proof
            for y in range(4*p):
                f = [m*m,2*y*m,y*y-g*g+4*c*c]
                if proof:=attempt('right',[x,y,m],f):
                    return proof


def plan(a,b,k,c):
    # The finite-field bound needs nonvanishing leading and linear terms.
    for t in (abs(a),abs(b)):
        if not t or t>64:
            return
        for p in PRIMES:
            while t%p==0:
                t //= p
        if t!=1:
            return
    lifts = {p:line(a,b,k,c,p) for p in PRIMES}
    if all(lifts.values()):
        return lifts


def emit(a,b,k,c):
    lifts = plan(a,b,k,c)
    if not lifts:
        return
    lines = ['apply Adynatos.CubicImage.allModuli','· intro p hp big','  constructor']
    for v in (a,b):
        dv = 'h' if v>0 else '(dvd_neg.mp h)'
        lines += ['  · intro h',f'    have bd := Int.le_of_dvd (by decide : (0:ℤ)<{abs(v)}) {dv}']
        if abs(v)<=13:
            lines.append('    omega')
        else:
            lines += [f'    have dn : p ∣ {abs(v)} := Int.ofNat_dvd.mp {dv}',
                      '    apply (show ¬ p.Prime from ?_) hp',
                      '    revert dn','    have cases : '+' ∨ '.join(f'p={j}' for j in range(14,abs(v)+1))+' := by omega',
                      '    rcases cases with '+'|'.join(['rfl']*(abs(v)-13))+' <;> decide']
    lines += ['intro p hp small n','have cases : '+' ∨ '.join(f'p={j}' for j in range(14))+' := by omega',
              'rcases cases with '+'|'.join(['rfl']*14)]
    for p in range(14):
        if p not in lifts:
            lines.append(f'· exact False.elim ((by decide : ¬ Nat.Prime {p}) hp)')
            continue
        kind,args = lifts[p]
        sg = '(by decide) ' if kind=='left' else ''
        terms = ' '.join(f'({v})' for v in args)
        lines.append(f'· exact Adynatos.CubicImage.{kind} hp.one_lt n {terms} {sg}'
                     '(by intro;ring) (by decide) (by decide)')
    return '\n'.join(lines)
