"""Arithmetic search for a*b*(a+b+L(t))=N(t) and divisor assignments."""
from math import isqrt


def evaluate(coefs,t,m):
    r=0
    for v in reversed(coefs):
        r=(r*t+v)%m
    return r


def witness(p,m,t):
    l=evaluate(p['offset'],t,m)
    n=evaluate(p['product'],t,m)
    if n==0:
        return (0,0)
    for a in range(1,m):
        for b in range(a,m):
            if a*b*(a+b+l)%m==n:
                return (a,b)
    return None


def support(p,m):
    return [t for t in range(m) if witness(p,m,t) is not None]


def search(p):
    L,N=p['offset'],p['product']
    if not L or not N or not all(type(v)==int for v in L+N):
        raise ValueError('bad polynomials')
    samples=[]
    for m in p.get('moduli',[]):
        if type(m)!=int or m<2:
            raise ValueError('bad modulus')
        for t in range(m):
            pair=witness(p,m,t)
            if pair is not None:
                samples.append([m,t,*pair])
                break
        else:
            return dict(rule='balance',modulus=m)
    return dict(rule='open',samples=samples)


def assignment(p):
    L,R,M=(p[k] for k in ('offset','divisor','quotient'))
    if not all(type(v)==int for v in (L,R,M)) or L<0 or min(R,M)<=0:
        raise ValueError('expected nonnegative offset and positive divisor and quotient')
    H=(L+isqrt(L*L+8*M*R))//(2*R)
    if H>10000:
        return dict(rule='open')
    for h in range(1,H+1):
        m,r=divmod(M,h)
        if r:
            continue
        for disc in ((h*R-L)**2-4*m,(h*R+L)**2+4*m):
            if disc>=0 and isqrt(disc)**2==disc:
                return dict(rule='open')
    return dict(rule='assignment',limit=H)
