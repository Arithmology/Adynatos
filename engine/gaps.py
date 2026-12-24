"""Produce untrusted arithmetic hints for the Lean checker, without a model or network."""
from math import isqrt,gcd


def reduction(a,b):
    if not (a>0 and b>0 and a%3==0):
        raise ValueError('inapplicable quadratic reduction')
    L=isqrt(a*b//3)
    M=isqrt(4*L**3//b)
    V=isqrt(L//a)
    roots=[u for u in range(a) if (4*u**3-b)%a==0]
    if not roots:
        raise ValueError('use a direct residue certificate')
    r=roots[0]
    units=[]
    for u in roots:
        q=next((x for x in range(a) if (r*x*x-u)%a==0 and (x**3-1)%(3*a)==0),None)
        if q is None:
            raise ValueError('no covering multiplier')
        units.append(q)
    if any(i**3%a==0 for i in range(1,a)) or any((b-4*v**3)%(3*a)==0 for v in range(-V,V+1)):
        raise ValueError('zero branch remains open')
    return L,M,V,r,units


def local(a,b,p,f,m):
    st=[(s,t) for s in range(m) for t in range(m) if gcd(s,t,m)==1]
    for u in range(m):
        for w in range(m):
            if (a*w*w+b-4*u**3)%m:
                continue
            for s,t in st:
                if (u*s*s+a*w*s*t+a*u*u*t*t-p)%m==0:
                    g=-s**3+3*a*u*s*t*t+a*a*w*t**3
                    if (g-f)%m==0 or (g+f)%m==0:
                        return False
    return True


def hints(a,b,L,M,r):
    extra={}
    cert=[]
    for i in range(a):
        p0=r*i*i%a
        row=[]
        size=0
        for f in range(i**3%(3*a),M+1,3*a):
            if not f:
                row.append(0)
                continue
            cut=0
            while 4*(p0+a*cut)**3 < b*f*f:
                cut+=1
            if cut>=65536:
                raise ValueError('gap hint overflow')
            word=cut
            for j,p in enumerate(range(p0+a*cut,L+1,a)):
                z=4*p**3-b*f*f
                v=isqrt(z//a)
                if z==a*v*v and (p,f) not in extra:
                    m=next((m for m in (2,3,4,5,7,8,9,11,13,16,19,23,25,27,31)
                            if local(a,b,p,f,m)),None)
                    if m is None:
                        raise ValueError(f'open reduced pair {(p,f)}')
                    extra[p,f]=m
                if v>=2**24:
                    raise ValueError('square hint overflow')
                word+=v<<(16+24*j)
                size+=1
            row.append(word)
        cert.append((row,size))
    return cert,extra


def joint(names):
    if len(names)==1:
        return names[0]
    i=len(names)//2
    return f'(join {joint(names[:i])} {joint(names[i:])})'


def blocks(a,b,tag,limit=4000):
    L,M,V,r,units=reduction(a,b)
    cert,extra=hints(a,b,L,M,r)
    mods=sorted(set(extra.values()))
    head=['import SquareCube','open Adynatos','set_option maxHeartbeats 0','set_option maxRecDepth 100000',f'namespace {tag}']
    pieces=[]
    names=[]
    lo=0
    batch=[]
    size=0
    for i,(row,work) in enumerate(cert):
        batch.append('['+','.join(hex(v) for v in row)+']')
        size+=work
        if size<limit and i+1<a and len(batch)<60:
            continue
        hi=i+1
        name=f'chunk{lo}'
        names.append(name)
        pieces.append(f"private def hints{lo} : List (List Nat) := [\n"+',\n'.join(batch)+']')
        pieces.append(f"theorem {name} : Span {a} {b} {L} {M} {r} {mods} {lo} {hi} := by\n"
                      f"  exact batch_ok (data := hints{lo}) (by decide) (by decide +kernel)")
        lo=hi
        batch=[]
        size=0
    tail=[f"""theorem excluded : ∀ u w : ℤ, {a}*w^2+{b} ≠ 4*u^3 := by
  exact sound (a:={a}) (b:={b}) (L:={L}) (M:={M}) (V:={V})
    (r:={r}) (units:={units}) (mods:={mods})
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    {joint(names)}
#print axioms excluded
end {tag}"""]
    return '\n\n'.join(head+pieces+tail)+'\n',dict(a=a,b=b,L=L,M=M,V=V,r=r,
        blocks=len(names),gaps=sum(s for _,s in cert),local=[[p,f,m] for (p,f),m in extra.items()])
