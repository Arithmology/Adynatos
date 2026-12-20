"""Transfer factors through a power map and compare with a certified size bound.

Search proposes an exponent, a product of distinct primes and a sum of
nonnegative monomials. The generated proof checks each item in Lean.
"""
from functools import lru_cache
from math import comb, gcd, isqrt

import jump


@lru_cache(maxsize=8)
def primes(limit):
    return tuple(p for p in range(2,limit+1) if all(p%d for d in range(2,isqrt(p)+1)))


def inverse(n,p):
    """Propose n*e=1+s*(p-1), including p=2."""
    if p<2 or gcd(n,p-1)!=1:
        return None
    e = pow(n,-1,p-1) or 1
    return dict(p=p,e=e,s=(n*e-1)//(p-1))


def bound(n):
    if type(n) is not int or n<3 or n%2==0:
        raise ValueError('an odd degree of at least three is required')
    # Add the expansions at (x+y)+(x-y) and (x+y)-(x-y).
    return dict(n=n,scale=2**(n-1),terms=[(comb(n,i),n-1-i,i) for i in range(2,n,2)])


def bound_proof(plan):
    terms = '+'.join(f'{c}*((x+y)^{a})*((x-y)^{b})' for c,a,b in plan['terms'])
    return (f"Adynatos.Forced.bound (m:={plan['n']//2}) (by decide) "
            f"(fun x y => {terms}) (by intros; positivity) (by intros; ring)")


def map_proof(step,n):
    return (f"Adynatos.Forced.primeMap (n:={n}) (p:={step['p']}) (e:={step['e']}) (s:={step['s']}) "
            "(by decide +kernel) (by decide)")


def family(n,k):
    """Choose two independent fixed factors and a gap between consecutive powers."""
    if n not in primes(31) or n<3 or type(k) is not int or k<=0:
        return None
    lo,hi = 0,1
    while hi**n<k:
        lo,hi = hi,2*hi
    while hi-lo>1:
        t = (lo+hi)//2
        if t**n<k:
            lo=t
        else:
            hi=t
    if hi**n==k:
        return None
    maps = [inverse(n,p) for p in primes(31) if gcd(n,p-1)==1 and p!=n]
    return dict(bound=bound(n),k=k,lower=lo,maps=maps[:2])


def family_claim(name,plan):
    b = plan['bound']
    n,k = b['n'],plan['k']
    a,d = plan['maps']
    prop = f"Adynatos.Forced.Result {n} {k} {b['scale']}"
    lines = [f"apply Adynatos.Forced.result (a:={a['p']}) (b:={d['p']})",
             f"  (by decide) (by exact ⟨{n//2},by decide⟩) (by decide)",
             "  (by decide) (by decide) (by decide)",
             f"  ({map_proof(a,n)}) ({map_proof(d,n)})",
             f"  ({bound_proof(b)}) (by decide)",
             f"exact Adynatos.Forced.notPower (l:={plan['lower']}) (by decide) (by decide)"]
    return name,prop,'\n  '.join(lines)


def sweep(n,target,limit=128,prime_limit=1024):
    """Cover every possible sum of the two bases. Search limits never bound the bases."""
    if type(target) is not int or target==0 or type(limit) is not int or limit<0:
        return None
    b = bound(n)
    size = abs(target)
    cap = b['scale']*size
    r = 1
    maps = []
    for p in primes(prime_limit):
        if size%p==0 and gcd(n,p-1)==1:
            maps.append(inverse(n,p))
            r *= p
            if r**n>cap:
                break
    if ((limit+1)*r)**n<=cap:
        return None
    plan = dict(bound=b,target=target,r=r,maps=maps,rows=[],closed=False)
    for i in range(1,limit+1):
        d = i*r
        if d**n>cap:
            break
        if size%d:
            plan['rows'].append(0)
            continue

        def value(j):
            w = d%2+2*j
            return ((d+w)**n+(d-w)**n)//2

        lo,hi = 0,1
        while value(hi)<=cap:
            lo,hi = hi,hi*2
        while hi-lo>1:
            mid = (lo+hi)//2
            if value(mid)<=cap:
                lo=mid
            else:
                hi=mid
        if value(lo)==cap:
            w = d%2+2*lo
            sign = 1 if target>0 else -1
            plan['solution'] = [sign*((d+w)//2),sign*((d-w)//2)]
            return plan
        plan['rows'].append(lo)
    plan['closed']=True
    return plan


def discover(trees):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree,binders)
        except ValueError:
            continue
        if len(binders)!=2 or len(poly)!=3 or '' not in poly:
            continue
        n = max(map(len,poly))
        sign = poly.get('a'*n)
        if n<3 or n%2==0 or sign not in (1,-1) or poly.get('b'*n)!=sign:
            continue
        plan = sweep(n,-sign*poly[''])
        if plan and plan['closed']:
            return dict(method='forced',poly=poly,variables='ab',args=list(binders),plan=plan)


def emit(poly,variables,plan):
    if not plan['closed']:
        raise ValueError('incomplete divisor sweep')
    b = plan['bound']
    n,c = b['n'],b['scale']
    target,r = plan['target'],plan['r']
    if variables!='ab' or poly not in ({'a'*n:s,'b'*n:s,'':-s*target} for s in (1,-1)):
        raise ValueError('plan does not match the polynomial')
    prop = f'∀ a b : ℤ, a^{n}+b^{n}=({target}:ℤ) → False'
    lines = ['intro a b eq']
    perm = None
    for i,step in enumerate(plan['maps']):
        expr = map_proof(step,n)
        if perm:
            expr = f'Adynatos.Forced.join (by decide) {perm} ({expr})'
        perm = f'perm{i}'
        lines.append(f'have {perm} := {expr}')
    if not perm:
        perm = f'(Adynatos.Forced.trivialMap {n})'
    terms = [(1,n-1,0),*b['terms']]
    def expansion(d,w):
        return '+'.join(f'{a}*({d})^{i}*({w})^{j}' for a,i,j in terms)
    lines += [f'have bd : Adynatos.Forced.Bound {n} {c} := {bound_proof(b)}',
              f'let f : ℤ → ℤ → ℤ := fun d w => d*({expansion("d","w")})',
              f'apply Adynatos.Forced.sweep (r:={r}) (rows:={plan["rows"]}) (f:=f)',
              f'  (by exact ⟨{n//2},by decide⟩) {perm} bd (by decide) (by decide) (by decide)',
              '  (by decide +kernel) _ _ _ a b eq',
              '· intro x y',
              f'  have h : {c}*(x^{n}+y^{n})=(x+y)*({expansion("x+y","x-y")}) := by ring',
              '  have v := congrArg (fun t : ℤ => |t|) h',
              f'  have pos : 0 ≤ {expansion("x+y","x-y")} := by positivity',
              f'  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<{c}),abs_mul,abs_of_nonneg pos] at v',
              '  unfold f']
    for i in range(2,n,2):
        lines += [f'  have even{i} (t : ℤ) : |t|^{i}=t^{i} := by',
                  f'    rw [show {i}=2*{i//2} by decide,pow_mul,sq_abs,pow_mul]']
    lines += ['  simpa only [pow_zero,'+','.join(f'even{i}' for i in range(2,n,2))+'] using v',
              '· intro d i j hd hi le',
              '  apply mul_le_mul_of_nonneg_left _ hd']
    for _,_,j in reversed(terms[1:]):
        lines += ['  apply add_le_add _',
                  f'    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi le {j}) (by positivity))']
    lines += ['  simp only [pow_zero,le_refl]','· unfold f; decide +kernel']
    return prop,'\n'.join(lines)
