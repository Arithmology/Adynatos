"""Checked finite reduction for a quadratic norm equal to a scaled odd power.
No benchmark inputs, task-specific constants, or remote dependencies.
"""
from itertools import product
from math import gcd,isqrt,comb
from functools import lru_cache


def insist(ok, message):
    if not ok:
        raise ArithmeticError(message)


def factors(n):
    if n<=0:
        raise ValueError(n)
    out={}
    p=2
    while p*p<=n:
        while n%p==0:
            out[p]=out.get(p,0)+1
            n//=p
        p=3 if p==2 else p+2
    if n>1:
        out[n]=1
    return out


def bez(a,b):
    # Return coefficients s,t with s*a+t*b=gcd(a,b).
    x,y,u,v=1,0,0,1
    while b:
        m=a//b
        x,y,u,v=u,v,x-m*u,y-m*v
        a,b=b,a-m*b
    return (a,x,y) if a>=0 else (-a,-x,-y)


@lru_cache(maxsize=3)
def primes(limit):
    f=bytearray([1])*(limit+1)
    for p in range(2,isqrt(limit)+1):
        if f[p]:
            f[p*p::p]=bytes(1+(limit-p*p)//p)
    return [p for p in range(2,limit+1) if f[p]]


def odd_roots(a,p):
    """Roots of x^2=a over the prime field."""
    a%=p
    if not a:
        return [0]
    if pow(a,(p-1)//2,p)!=1:
        return []
    if p%4==3:
        x=pow(a,(p+1)//4,p)
    else:
        e=0
        q=p-1
        while q%2==0:
            e+=1
            q//=2
        b=2
        while pow(b,(p-1)//2,p)==1:
            b+=1
        c=pow(b,q,p)
        x=pow(a,(q+1)//2,p)
        t=pow(a,q,p)
        while t!=1:
            i=0
            r=t
            while r!=1:
                r=r*r%p
                i+=1
            d=pow(c,1<<(e-i-1),p)
            x=x*d%p
            t=t*d*d%p
            c=d*d%p
            e=i
    insist(x*x%p==a,'root')
    return [x,p-x]


ONE=((1,0),(0,1))


class Order:
    """Full ring of integers in Q(sqrt(-h)), h squarefree, h != -1."""

    def __init__(self,h):
        self.h=h
        self.t=int(h%4==3)
        self.c=(h+1)//4 if self.t else h
        self.disc=self.t-4*self.c
        self.bound=isqrt((-self.disc)//3) if h>0 else isqrt(self.disc)

    def norm(self,v):
        x,y=v
        return x*x+self.t*x*y+self.c*y*y

    def mul(self,v,u):
        a,b=v
        c,d=u
        return (a*c-self.c*b*d, a*d+b*c+self.t*b*d)

    def roots(self,p):
        if p==2:
            return [r for r in (0,1) if self.norm((r,1))%p==0]
        return [((x-self.t)*((p+1)//2))%p for x in odd_roots(self.disc,p)]

    def compose(self,I,J):
        """Hermite basis from products of basis vectors and the product index."""
        if I==ONE:
            return J
        if J==ONE:
            return I
        (a,_),(b,g)=I
        (u,_),(v,w)=J
        term=b*w+g*v+self.t*g*w
        j=gcd(a*w,u*g)
        k,m,n=bez(j,term)
        # A combination of the middle two vectors with vertical coordinate j.
        if n*term==k:
            r=0
        else:
            _,p,q=bez(a*w,u*g)
            r=m*(p*a*v+q*u*b)
        width=a*g*u*w//k
        r=(r+n*(b*v-self.c*g*w))%width
        return ((width,0),(r,k))

    def power(self,I,n):
        J=ONE
        for _ in range(n):
            J=self.compose(J,I)
        return J

    def generator(self,I):
        """A shortest vector by two-dimensional integral Gauss reduction."""
        u,v=I
        index=u[0]*v[1]
        a=self.norm(u)
        b=self.norm(v)
        while True:
            if b<a:
                a,b,u,v=b,a,v,u
            x,y=u
            r,s=v
            dot=2*x*r+self.t*(x*s+y*r)+2*self.c*y*s
            if abs(dot)<=a:
                return u if a==index else None
            m=(dot+a)//(2*a)
            v=(r-m*x,s-m*y)
            b=self.norm(v)

    def units_mod_powers(self):
        # +/-1 are odd powers. Include all remaining units up to sign.
        if self.h==1:
            return [(1,0),(0,1)]
        if self.h==3:
            return [(1,0),(0,1),(-1,1)]
        return [(1,0)]

    def candidates(self):
        """Primitive ideal bases up to the reduction bound, before the shape test."""
        L=self.bound
        valid=[]
        for p in primes(L):
            roots=self.roots(p)
            if roots:
                valid.append((p,roots))
        def walk(idx,a,r):
            yield (a,r)
            for j in range(idx,len(valid)):
                p,roots=valid[j]
                if a*p>L:
                    break
                for root in roots:
                    m=p
                    x=root
                    while m*a<=L:
                        s=r+a*((x-r)*pow(a,-1,m)%m)
                        yield from walk(j+1,a*m,s)
                        if m*a*p>L or len(roots)==1:
                            break
                        x+=m*((-self.norm((x,1))//m)*pow(2*x+self.t,-1,p)%p)
                        m*=p
        yield from walk(0,1,0)

    def reduced(self):
        for a,r in self.candidates():
            B=2*r+self.t
            if B>a:
                B-=2*a
            if self.h<0 or B*B-self.disc>=4*a*a:
                yield ((a,0),(r,1))

    def small_unit(self):
        for y in range(1,501):
            for norm in (1,-1):
                square=self.disc*y*y+4*norm
                trace=isqrt(square)
                if trace*trace==square and (trace-self.t*y)%2==0:
                    return ((trace-self.t*y)//2,y)

    def real_generators(self,L,unit,n):
        (a,_),(r,g)=L
        N=a*g
        upper=2*unit[0]+self.t*unit[1]+1
        top=isqrt((4*N*upper)//self.disc)
        for y in range(0,top+1,g):
            for signed in (4*N,-4*N):
                sq=self.disc*y*y+signed
                if sq<0 or isqrt(sq)**2!=sq:
                    continue
                for trace in sorted({isqrt(sq),-isqrt(sq)}):
                    if (trace-self.t*y)%2:
                        continue
                    x=(trace-self.t*y)//2
                    if (x-r*(y//g))%a:
                        continue
                    d=(x,y)
                    for _ in range(n):
                        yield d
                        d=self.mul(d,unit)

    def exceptions(self,N,target,n):
        """All possible exponent residues for (alpha) modulo n-th powers."""
        choices=[ONE]
        nf=factors(N)
        for p in sorted(set(nf)|set(factors(target))):
            roots=self.roots(p)
            e=nf.get(p,0)
            if not roots:
                j=e*pow(2,-1,n)%n
                options=[((p**j,0),(0,p**j))]
            elif len(roots)==1:
                options=[self.power(((p,0),(roots[0],1)),e%n)]
            else:
                P,Q=[((p,0),(r,1)) for r in roots]
                options=[]
                for i in range(n):
                    j=(e-i)%n
                    if i*j and target%p:
                        continue
                    options.append(self.compose(self.power(P,i),self.power(Q,j)))
            choices=[self.compose(I,J) for I,J in product(choices,options)]
        return sorted(set(choices))

    def forms(self,I,delta,n):
        """Return coefficients of the omega coordinate and the trace."""
        (a,_),(r,_)=I
        v=(r+self.t,-1)
        w=delta
        imag=[]
        trace=[]
        for i in range(n+1):
            x,y=w
            f=comb(n,i)
            insist(f*x%(a**i)==0 and f*y%(a**i)==0,'integrality')
            imag.append(f*y//a**i)
            trace.append(f*(2*x+self.t*y)//a**i)
            w=self.mul(w,v)
        return tuple(imag),tuple(trace)


def reduction(a,b,c,n,limit=250000):
    if not all(type(v)==int for v in (a,b,c,n)) or min(a,c)<1 or not b or n<3 or n%2==0:
        raise ValueError('positive a,c, nonzero b and odd exponent >=3 required')
    h=s=1
    for p,e in factors(abs(a*b)).items():
        h*=p**(e%2)
        s*=p**(e//2)
    if b<0:
        h=-h
    if h==-1:
        return None
    R=Order(h)
    if R.bound>limit:
        return None
    scale=2 if R.t and a*c%4==0 else 1
    target=s*(1+R.t)//scale
    js=R.exceptions(a*c//(scale*scale),target,n)
    if h<0:
        unit=R.small_unit()
        if unit is None or n>3 or R.bound>500 or len(js)>20:
            return None
    leaves=set()
    ideals=0
    for I in R.reduced():
        ideals+=1
        power=R.power(I,n)
        for J in js:
            if h<0:
                for delta in R.real_generators(R.compose(J,power),unit,n):
                    f,g=R.forms(I,delta,n)
                    leaves.add(min((f,g),(tuple(-i for i in f),tuple(-i for i in g))))
                continue
            delta=R.generator(R.compose(J,power))
            if delta is not None:
                for unit in R.units_mod_powers():
                    leaves.add(R.forms(I,R.mul(delta,unit),n))
    return dict(h=h,s=s,limit=R.bound,representatives=ideals,exceptions=len(js),
                unit=list(unit) if h<0 else None,
                target=target,trace_mod=2*a//scale,forms=sorted(leaves))
