"""Discover a polynomial square centre, a shared divisor and an infinite tail."""
from math import comb,isqrt


def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c


def sub(a,b,s=1,t=1):
    return [s*(a[i] if i<len(a) else 0)-t*(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]


def shift(a,h):
    return [sum(c*comb(i,j)*h**(i-j) for i,c in enumerate(a) if i>=j)
            for j in range(len(a))]


def order(a):
    return next(i for i,c in enumerate(a) if c)


def centres(b):
    # Successive integral truncations of the square root at infinity.
    if len(b)%2==0 or b[-1]<=0 or isqrt(b[-1])**2!=b[-1]:
        return
    m=len(b)//2
    a=[0]*m+[isqrt(b[-1])]
    yield a[:]
    for j in reversed(range(m)):
        q,r=divmod(b[m+j]-mul(a,a)[m+j],2*a[m])
        if r:
            return
        if q:
            a[j]=q
            yield a[:]


def conditions(b,a,e):
    sq=mul(a,a)
    diff=sub(sq,b)
    sign=next((1 if x>0 else -1 for x in reversed(diff) if x),0)
    return [a,sub(sq,[0]*e+[4]),[sign*x for x in diff],
            sub([0]*e+sq,mul(diff,diff),9,4)]


def discover(b,lo):
    b=b[:]
    while b and not b[-1]:
        b.pop()
    if not b or len(b)>17 or lo<1:
        return dict(rule='open')
    candidates=[]
    for a in centres(b):
        e=min(order(a),order(b))
        tests=conditions(b,a,e)
        if any(next((x for x in reversed(p) if x),0)<=0 for p in tests):
            continue
        for offset in [0]+[1<<i for i in range(13)]:
            h=lo+offset
            polys=[shift(p,h) for p in tests]
            if all(p[0]>0 and min(p)>=0 for p in polys):
                candidates.append((h,a,e))
                break
    if not candidates:
        return dict(rule='open')
    h,a,e=min(candidates)
    for x in range(lo,h):
        y2=sum(c*x**i for i,c in enumerate(b))
        if y2>=0 and isqrt(y2)**2==y2:
            return dict(rule='open')
    return dict(rule='ray',centre=a,order=e,cutoff=h)


def expr(a,t='t'):
    return '('+(' + '.join(f'({c})*{t}^{i}' for i,c in enumerate(a) if c) or '0')+')'


def emit(b,lo,cert,name):
    a,e,h=(cert[k] for k in ('centre','order','cutoff'))
    n=expr(a)
    g=f'(t^{e})'
    tests=conditions(b,a,e)
    gap=f'({n}^2 - {expr(b)})'
    direction=1 if shift(sub(mul(a,a),b),h)[0]>0 else -1
    goals=[n,f'{n}^2 - 4*{g}',f'({direction})*{gap}',f'9*{g}*{n}^2 - 4*{gap}^2']
    steps=[]
    for i,(goal,p) in enumerate(zip(goals,tests,strict=True)):
        pos=expr(shift(p,h),f'(t-{h})')
        steps.append(f'  have h{i} : 0 < {goal} := by\n'
                     f'    rw [show {goal} = {pos} by ring]\n    positivity')
    return f"""import Gap
open Adynatos
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem {name}.excluded : PolyExcluded [1] {b} {lo} := by
  apply ray (H:={h}) (by decide +kernel)
  intro t ht
  have tx : 0 < t := by omega
  have tn : 0 ≤ t-{h} := by omega
{chr(10).join(steps)}
  refine ⟨{n},{g},h0,by positivity,by linarith only [h1],?_,?_,?_,?_⟩
  · exact ⟨{expr(a[e:])},by ring⟩
  · refine ⟨{expr(b[e:])},?_⟩
    simp only [evalPoly]
    ring
  · intro eq
    simp only [evalPoly] at eq
    linarith only [eq,h2]
  · simp only [evalPoly]
    linarith only [h3]
"""
