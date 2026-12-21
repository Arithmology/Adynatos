"""Find large explicit coordinates for the joint test in Joint.lean."""
from math import gcd

from forced import inverse, map_proof, primes


def products(roots,primes,count,t=0,r=1):
    """Reuse the CRT solution on a prefix of each prime tuple."""
    for i in range(len(primes)-count+1):
        p = primes[i]
        u = t+r*((roots[p]-t)*pow(r,-1,p)%p)
        if count==1:
            yield (p,),u,r*p
        else:
            for tail,v,m in products(roots,primes[i+1:],count-1,u,r*p):
                yield (p,*tail),v,m


def generate(k):
    D = k//3
    eps = 1 if k%9==3 else -1
    # Use moderate primes to keep the nine individual primality proofs small.
    roots = {p:pow(k,pow(3,-1,p-1),p) for p in primes(650) if p>=101 and p%3==2 and k%p}
    for factors,t,r in products(roots,list(roots),9):
        s = r*eps
        if (s-D-eps)%9:
            continue
        z = t if s<0 else t-r
        if (z-eps)%9 or (z+s)%D or gcd(z,D)!=1:
            continue
        residual = k-z**3
        # Avoid examples already killed by small inert primes or parity.
        if gcd(residual,2*5*11*17*23*29*41*47)!=1:
            continue
        if residual%7 in (3,4) or r**3>4*abs(residual):
            continue
        q = next((q for q in primes(31)
                  if all((x**3+(s-x)**3-residual)%q for x in range(q))),None)
        if q is None:
            continue
        # The target congruence is checked at 81k = 243D.
        for u in range(D%9,243,9):
            x = u+243*((-u)*pow(243,-1,D)%D)
            y = s-x
            if (x**3+y**3-residual)%(81*k)==0:
                return dict(k=k,z=z,r=r,factors=factors,s=s,x=x,y=y,q=q)
    raise ValueError(f'No joint example found for {k}')


def example(row,pairs):
    k,z,r,s,x,y,q = (row[key] for key in ('k','z','r','s','x','y','q'))
    eps = 1 if k%9==3 else -1
    V = 27*k
    inv = pow(y*y,-1,V)
    residual = k-z**3
    a,b = pairs(9)[residual%9]
    c,d = pairs(7)[residual%7]
    factor_map = None
    for p in row['factors']:
        new = map_proof(inverse(3,p),3)
        if factor_map is None:
            factor_map = new
        else:
            factor_map = f'Adynatos.Forced.join (by decide +kernel) ({factor_map}) ({new})'
    prop = f'Adynatos.Offset.Example {k} {k//3} ({eps}) ({x}) ({y}) ({z}) ({s}) {r} {q} {V}'
    proof = (f'refine Adynatos.Offset.exampleOf {inv} ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_\n'
             f'  · exact {factor_map}\n'
             '  · unfold Adynatos.Offset.SymbolInputs; decide +kernel\n'
             '  all_goals try decide +kernel\n'
             f'  exact ⟨⟨{a},{b},by decide,by decide⟩,⟨{c},{d},by decide,by decide⟩⟩')
    return f'Checked.example{k}',prop,proof
