"""General finite obstructions for a homogeneous binary form equal to a constant."""
from math import gcd,isqrt
from norms import factors,bez


def divisors(n):
    ds=[1]
    for p,e in factors(abs(n)).items():
        ds=[d*p**j for d in ds for j in range(e+1)]
    return ds


def evaluate(F,x,y):
    # Coefficients in descending order of the first variable.
    a=F[0]
    t=y
    for b in F[1:]:
        a=a*x+b*t
        t*=y
    return a


def factors_linear(F):
    # Return one primitive linear divisor L=m*x+n*y of the homogeneous form.
    if not F[0]:
        return (0,1)
    if not F[-1]:
        return (1,0)
    if max(abs(F[0]),abs(F[-1]))>10**10:
        return None
    for m in divisors(F[0]):
        for n in divisors(F[-1]):
            if gcd(m,n)!=1:
                continue
            for b in [n,-n]:
                if evaluate(F,-b,m)==0:
                    return (m,b)


def quadratic(A,B,C):
    if not A:
        if B:
            return [] if C%B else [-C//B]
        return [] if C else None
    D=B*B-4*A*C
    if D<0 or isqrt(D)**2!=D:
        return []
    return sorted({v//(2*A) for v in [-B+isqrt(D),-B-isqrt(D)] if v%(2*A)==0})


def line_proof(F,G,T,M):
    """Expand the necessary equations on the finite list of possible parallel lines."""
    if len(F)!=4 or not T:
        return None
    line=factors_linear(F)
    if line is None:
        return None
    p,q=line
    _,a,b=bez(p,q)
    rows=[]
    for d in divisors(T):
        for j in (d,-d):
            def point(z):
                return (a*j+q*z,b*j-p*z)
            def value(z):
                return evaluate(F,*point(z))-T
            # F vanishes in direction (q,-p), leaving a quadratic or lower.
            C=value(0)
            B=(value(1)-value(-1))//2
            A=value(1)-B-C
            zs=quadratic(A,B,C)
            if zs is None or any(evaluate(G,*point(z))%M==0 for z in zs):
                return None
            rows.append([j,A,B,C,zs])
    return dict(rule='linear-factor',line=list(line),lines=rows)


def blocked(F,G,T,M,m):
    l=gcd(M,m)
    for x in range(m):
        for y in range(m):
            if (evaluate(F,x,y)-T)%m==0 and evaluate(G,x,y)%l==0:
                return False
    return True


def close(F,G,T,M):
    p=line_proof(F,G,T,M)
    if p:
        return p
    if (any(F) and T%gcd(*F)) or (not any(F) and T!=0):
        return dict(rule='content')
    moduli={2,3,4,5,7,8,9,11,13,16,19,25,27,31,37,43,49,61,64,67,73,79,81,97}
    for p,e in factors(M).items():
        if p**e<=512:
            moduli.add(p**e)
    for m in sorted(moduli):
        if blocked(F,G,T,M,m):
            return dict(rule='residue',modulus=m)
    return dict(rule='open')
