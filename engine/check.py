"""Replay certificates. The candidate stream is untrusted and checked for completeness."""
from math import gcd,isqrt,comb,prod
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys
import json
from norms import Order
import refine


def need(v,what):
    if not v:
        raise ValueError(what)


def factor(N):
    d={}
    for i in range(2,isqrt(N)+1):
        if i*i>N:
            break
        if N%i==0:
            e=0
            while N%i==0:
                e+=1
                N//=i
            d[i]=e
    if N>1:
        d[N]=1
    return d


def divisors(N):
    ds=set()
    for x in range(1,isqrt(abs(N))+1):
        if N%x==0:
            ds.update((x,abs(N)//x))
    return ds


def count_roots(delta,L):
    # Number of ideal residues for each modulus, by prime-power multiplicativity.
    count=[1]*(L+1)
    composite=bytearray(L+1)
    for p in range(2,L+1):
        if composite[p]:
            continue
        if p*p<=L:
            composite[p*p::p]=bytes([1])*(1+(L-p*p)//p)
        if delta%p==0:
            for a in range(p*p,L+1,p*p):
                count[a]=0
        else:
            split=(delta%8==1 if p==2 else pow(delta,(p-1)//2,p)==1)
            for a in range(p,L+1,p):
                count[a]*=2 if split else 0
    return count


class Replay:
    def __init__(self,a,b,c,n):
        self.a=a
        self.n=n
        dec=factor(abs(a*b))
        self.h=h=prod(p for p,e in dec.items() if e%2)*(1 if b>0 else -1)
        need(h!=-1,'split algebra')
        self.s=s=isqrt(a*b//h)
        need(s*s*h==a*b,'decomposition')
        self.t=int(h%4==3)
        self.C=(h+1)//4 if self.t else h
        self.delta=self.t-4*self.C
        self.L=isqrt(-self.delta//3) if h>0 else isqrt(self.delta)
        scale=2 if self.t==1 and (a*c)%4==0 else 1
        self.T=(1+self.t)*s//scale
        self.M=2*a//scale
        self.N=a*c//(scale*scale)

    def norm(self,x,y):
        return x*x+self.t*x*y+self.C*y*y

    def times(self,P,Q):
        x,y=P
        a,b=Q
        return (a*x-b*y*self.C,a*y+b*x+b*y*self.t)

    def bases(self):
        # The proposal mechanism may be replaced by any stream. Check every
        # element, reject duplicates, and verify counts for every norm.
        counts=count_roots(self.delta,self.L)
        seen=set()
        for a,r in Order(self.h).candidates():
            need(1<=a<=self.L and 0<=r<a and self.norm(r,1)%a==0,'bad basis')
            need((a,r) not in seen,'duplicate')
            seen.add((a,r))
            counts[a]-=1
            q=r if 2*r+self.t<=a else r-a
            if self.h<0 or self.norm(q,1)>=a*a:
                yield a,r
        need(not any(counts[1:]),'missing ideal candidates')

    def lattice(self,vs,index):
        # Compute a basis from generators by repeated vertical gcd.
        x=y=0
        for u,v in vs:
            if v==0:
                continue
            if not y:
                x,y=(u,v) if v>0 else (-u,-v)
            else:
                g=gcd(y,v)
                l=pow(v//g,-1,y//g) if y>g else 0
                x,y=x*((g-l*v)//y)+u*l,g
            if y==1:
                break
        need(index%y==0,'index')
        width=index//y
        need(all(v%y==0 and (u-x*(v//y))%width==0 for u,v in vs),'containment')
        return (width,0),(x%width,y)

    def exceptional(self):
        fs=factor(self.N)
        n=self.n
        pieces=[(((1,0),(0,1)),1)]
        for p in sorted(set(fs)|set(factor(self.T))):
            rs=[r for r in range(p) if self.norm(r,1)%p==0]
            options=[]
            for e in product(range(n),repeat=max(1,len(rs))):
                if (sum(e)*(1 if rs else 2)-fs.get(p,0))%n:
                    continue
                if len(rs)==2 and min(e)>0 and self.T%p:
                    continue
                if not rs:
                    w=p**e[0]
                    options.append((((w,0),(0,w)),w*w))
                    continue
                L=((1,0),(0,1))
                size=1
                for r,i in zip(rs,e):
                    for _ in range(i):
                        size*=p
                        L=self.lattice([self.times(x,y) for x in L for y in ((p,0),(r,1))],size)
                options.append((L,size))
            pieces=[(self.lattice([self.times(x,y) for x in U for y in V],a*b),a*b)
                    for (U,a),(V,b) in product(pieces,options)]
        return set(pieces)

    def shortest(self,U,V):
        x,y=U
        u,v=V
        while True:
            l=self.norm(x,y)
            m=self.norm(u,v)
            if l<m:
                x,y,u,v=u,v,x,y
                m=l
            dot=x*(2*u+self.t*v)+y*(self.t*u+2*self.C*v)
            if abs(dot)<=m:
                return u,v
            z=(abs(dot)+m)//(2*m)
            if dot<0:
                z=-z
            x,y=x-z*u,y-z*v

    def generators(self,basis,norm,unit):
        if self.h>0:
            need(unit is None,'unit')
            v=self.shortest(*basis)
            if self.norm(*v)==norm:
                for i,j in product(range(-1,2),repeat=2):
                    if (i,j)>(0,0) and self.norm(i,j)==1:
                        yield self.times(v,(i,j))
            return
        x,y=unit
        t=2*x+self.t*y
        need(t>0 and y>0 and abs(self.norm(x,y))==1,'real unit')
        (a,_),(r,g)=basis
        ceiling=4*(t+1)*norm
        for j in range(1+isqrt(ceiling//self.delta)//g):
            v=j*g
            for sign in (-1,1):
                square=4*sign*norm+v*v*self.delta
                if square<0:
                    continue
                l=isqrt(square)
                if l*l!=square:
                    continue
                for tr in {l,-l}:
                    u,rem=divmod(tr-v*self.t,2)
                    if rem or (u-j*r)%a:
                        continue
                    z=(u,v)
                    for _ in range(self.n):
                        yield z
                        z=self.times(z,unit)

    def compute(self,unit):
        n=self.n
        reps=0
        fs=set()
        exceptional=self.exceptional()
        for a,r in self.bases():
            reps+=1
            gens=[(a**n,0)]
            power=(1,0)
            for i in range(1,n+1):
                power=self.times(power,(r,1))
                gens.append(tuple(j*a**(n-i) for j in power))
            for J,size in exceptional:
                norm=size*a**n
                vectors=gens if size==1 else [self.times(x,y) for x in gens for y in J]
                for v in self.generators(self.lattice(vectors,norm),norm,unit):
                    F,G=[],[]
                    for l,(x,y) in enumerate(gens):
                        R,S=self.times(v,(x+self.t*y,-y))
                        k=comb(n,l)
                        need(k*R%a**n==k*S%a**n==0,'nonintegral')
                        F.append(k*S//a**n)
                        G.append(k*(2*R+self.t*S)//a**n)
                    fs.add(canonical(F,G))
        return dict(h=self.h,s=self.s,limit=self.L,representatives=reps,exceptions=len(exceptional),unit=unit,
                    target=self.T,trace_mod=self.M),fs


def canonical(F,G):
    z=tuple(F)+tuple(G)
    return min(z,tuple(-v for v in z))


def value(F,x,y):
    return sum(c*x**(len(F)-1-i)*y**i for i,c in enumerate(F))


def verify_leaf(leaf,T,M):
    F=leaf['F']
    G=leaf['G']
    p=leaf['proof']
    typ=p['rule']
    if typ=='open':
        return False
    if typ=='content':
        need(not any(F) or T%gcd(*F)!=0,'content')
    elif typ=='residue':
        m=p['modulus']
        need(m>=2 and all((value(F,x,y)-T)%m or value(G,x,y)%gcd(m,M)
                          for x,y in product(range(m),repeat=2)),'false obstruction')
    else:
        need(typ=='linear-factor' and len(F)==4,'unrecognized terminal')
        m,n=p['line']
        need(gcd(m,n)==1 and value(F,n,-m)==0,'false factor')
        ds=divisors(T)
        need({row[0] for row in p['lines']}==ds|{-v for v in ds},'missing divisor')
        # Use a new particular solution. Compare discriminants and exact roots.
        for j,L,Q,R,solutions in p['lines']:
            if n:
                x=(j*pow(m,-1,abs(n)))%abs(n) if abs(n)>1 else 0
                y=(j-m*x)//n
            else:
                x,y=j//m,0
            def evalat(z):
                return value(F,x+n*z,y-m*z)-T
            c=evalat(0)
            b=(evalat(1)-evalat(-1))//2
            a=evalat(1)-b-c
            disc=b*b-4*a*c
            need(L==a and disc==Q*Q-4*L*R,'wrong discriminant')
            if a:
                roots=[] if disc<0 or isqrt(disc)**2!=disc else [
                    h//(2*a) for h in {-b+isqrt(disc),-b-isqrt(disc)} if h%(2*a)==0]
            elif b:
                roots=[] if c%b else [-c//b]
            else:
                need(c!=0,'free solution')
                roots=[]
            need(len(roots)==len(solutions) and all(value(G,x+n*z,y-m*z)%M for z in roots),
                 'surviving root')
    return True

def check(p,t,report):
    typ=t['rule']
    if typ=='open':
        return False
    if p['kind']=='finite':
        need(typ=='invariant' and refine.verify(p,dict(verdict='IMPOSSIBLE',closed=t['closed'])),'invariant')
        return True
    if p['kind']=='any':
        need(typ=='cover' and len(p['cases'])==len(t['children']),'missing case')
        return all([check(p0,t0,report) for p0,t0 in zip(p['cases'],t['children'])])
    if p['kind']=='balance':
        L,N=p['offset'],p['product']
        m=t['modulus']
        need(typ=='balance' and m>=2,'balance modulus')
        for i in range(m):
            l,n=(sum(c*i**d for d,c in enumerate(poly)) for poly in (L,N))
            need(all((a*b*(a+b+l)-n)%m for a in range(m) for b in range(m)),'balance witness')
        return True
    if p['kind']=='assignment':
        L,R,M,H=p['offset'],p['divisor'],p['quotient'],t['limit']
        v=H+1
        need(typ=='assignment' and min(H,L)>=0 and min(R,M)>0 and L<v*R
             and 2*M<v*(v*R-L),'assignment bound')
        for h in range(1,v):
            if M%h==0:
                for s in (-1,1):
                    q=(h*R+s*L)**2+4*s*(M//h)
                    need(q<0 or isqrt(q)**2!=q,'surviving discriminant')
        return True
    if p['kind']=='product':
        L,N,g,m,lo=(p[x] for x in ('offset','product','common','cofactor','min'))
        need(typ=='spread' and min(g,m,lo)>0,'product inputs')
        a,b=t['offset'],t['margin']
        need(min(a)>=0 and min(b)>=0 and b[0]>0,'product signs')
        def val(row,x):
            return sum(c*x**i for i,c in enumerate(row))
        # Values at degree + 1 distinct points determine a polynomial.
        for j in range(max(len(a),len(b),2*len(L),len(N))):
            h=val(L,lo+j)
            need(val(a,j)==h and val(b,j)==val(N,lo+j)-m*g*(m+1)*(h+g*m)**2,
                 'product identity')
        return True
    if p['kind']=='polynomial':
        A,B,lo=p['A'],p['B'],p['min']
        if typ=='ray':
            a,e,h=(t[k] for k in ('centre','order','cutoff'))
            need(A==[1] and 1<=lo<=h and 0<=e<min(len(a),len(B)),'square ray input')
            need(not any(a[:e]+B[:e]),'shared divisor')
            def at(poly,x):
                return sum(c*x**i for i,c in enumerate(poly))
            for x in range(lo,h):
                y=at(B,x)
                need(y<0 or isqrt(y)**2!=y,'initial square')
            # Independent verification in the Newton basis. Nonnegative forward
            # differences at h certify positivity at all integers >= h.
            sign=1 if at(a,h)**2>at(B,h) else -1
            rows=[]
            for x in range(h,h+1+max(4*len(a),2*len(B))):
                n,g=at(a,x),x**e
                delta=n*n-at(B,x)
                rows.append([n,n*n-4*g,sign*delta,9*g*n*n-4*delta*delta])
            for seq in zip(*rows):
                need(seq[0]>0,'nonpositive start')
                while seq:
                    need(seq[0]>=0,'negative difference')
                    seq=[y-x for x,y in zip(seq,seq[1:])]
            return True
        need(typ=='divisors' and lo>=1 and A[0]==0 and B[0]!=0,'polynomial hypotheses')
        ds={x for x in divisors(B[0]) if x>=lo}
        need(ds==set(t['values']),'polynomial coverage')
        for d in ds:
            a,b=(sum(c*d**j for j,c in enumerate(P)) for P in [A,B])
            if not a:
                need(b!=0,'free variable')
            else:
                q,r=divmod(b,a)
                need(r or q<0 or isqrt(q)**2!=q,'square')
        return True
    need(p['kind']=='power','bad type')
    a,b,c,n=(p[key] for key in ('a','b','c','n'))
    need(min(a,c)>0 and n%2==1 and n>=3,'power hypotheses')
    if typ=='residue':
        m=t['modulus']
        need(m>=2 and all((a*y*y+b-c*x**n)%m for x in range(m) for y in range(m)),'residue')
        return True
    need(b!=0 and typ=='norm','norm hypotheses')
    params,fs=Replay(a,b,c,n).compute(t['params']['unit'])
    need(params==t['params'],'metadata')
    need(fs=={canonical(l['F'],l['G']) for l in t['leaves']},'form coverage')
    need(all(len(l['F'])==len(l['G'])==n+1 for l in t['leaves']),'degree')
    report['ideals']+=params['representatives']
    report['norms']+=1
    return all([verify_leaf(l,params['target'],params['trace_mod']) for l in t['leaves']])


def graph_check(t,proof):
    states={'open':{}}
    edges=[]
    def visit(t,path):
        states[path]={}
        if t['rule']=='open':
            edges.append([path,'open'])
        sub=t.get('children',[]) if t['rule']=='cover' else (
            [v['proof'] for v in t['leaves']] if t['rule']=='norm' else [])
        for i,v in enumerate(sub):
            nxt=path+'.'+str(i)
            edges.append([path,nxt])
            visit(v,nxt)
    visit(t,'root')
    model=dict(kind='finite',states=states,start=['root'],goal=['open'],edges=edges)
    need(refine.verify(model,proof),'frontier graph')


def verify(problems,evidence):
    need(problems.keys()==evidence.keys(),'task coverage')
    report=dict(ideals=0,norms=0)
    for name,p in problems.items():
        cert=evidence[name]
        closed=check(p,cert['tree'],report)
        graph_check(cert['tree'],cert['graph'])
        need(cert['status']==('IMPOSSIBLE' if closed else 'UNKNOWN') and
             cert['graph']['verdict']==('IMPOSSIBLE' if closed else 'POSSIBLE'),'status')
        print(name,cert['status'],'verified',flush=True)
    print(report,flush=True)


if __name__=='__main__':
    verify(*(json.loads(Path(path).read_text()) for path in sys.argv[1:]))
