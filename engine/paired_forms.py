"""Discover signed integer embeddings of diagonal forms into equal cubic norms."""
from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd,lcm

import affine_image
import exhaustive
import jump
from pure_order import norm


@dataclass(frozen=True)
class Law:
    d: int
    e: int
    h: int
    modulus: int
    first: Callable[[int,int,int],int]
    second: Callable[[int,int,int],int]
    theorem: str
    module: str


def cube_root(n):
    lo,hi = 0,1
    while hi**3 < abs(n):
        hi *= 2
    while hi-lo>1:
        mid = (lo+hi)//2
        if mid**3 < abs(n):
            lo = mid
        else:
            hi = mid
    if hi**3==abs(n):
        return hi if n>0 else -hi


def direction(a,b,d):
    """Find b/a = rho^3 d^j. Multiplication by rho*T^j kills mixed terms."""
    for j in (1,2):
        t = Fraction(b,a*d**j)
        p,q = cube_root(t.numerator),cube_root(t.denominator)
        if p and q:
            return j,p,q


def forced(coefficients):
    """All single-coordinate progressions certified by small residue tables."""
    rows = [[(0,1,())] for _ in range(3)]
    a,b,c,k = coefficients
    for m in (3,4,5,7,8,9):
        residues = [set() for _ in rows]
        for x,y,z in product(range(m),repeat=3):
            if (a*x**3+b*y**3+c*z**3+k)%m==0:
                for s,t in zip(residues,(x,y,z),strict=True):
                    s.add(t)
        if not residues[0]:
            return  # A direct modular contradiction belongs to the simpler rule.
        for options,s in zip(rows,residues,strict=True):
            first = min(s)
            d = gcd(m,*(i-first for i in s))
            for r,n,proof in options[:]:
                step = lcm(n,d)
                if any(step==v[1] for v in options):
                    continue
                t = next((t for t in range(r,step,n) if (t-first)%d==0),None)
                if t is not None:
                    options.append((t if t*2<=step else t-step,step,proof+((m,d,first%d),)))
    return sorted(product(*rows),key=lambda q:q[0][1]*q[1][1]*q[2][1])


@lru_cache(maxsize=6)
def multipliers(d,bound):
    """Index small multipliers of binary norm forms, never original triples."""
    result = {}
    for u in product(range(-bound,bound+1),repeat=3):
        value = norm(d,*u)
        if value:
            result.setdefault(value,[]).append(u)
    for group in result.values():
        group.sort(key=lambda t:(sum(map(abs,t)),t))
    return result


def maps(d,ratio,target,first,second,bound):
    """Columns of a linear map on the forced lattice, including its offset."""
    j,p,q = ratio
    r,s,_ = first
    t,w,_ = second
    for u in multipliers(d,bound).get(target,()):
        a,b,c = u
        rotate = (d*c,a,b) if j==1 else (d*b,d*c,a)
        v = tuple(p*e for e in rotate)
        offset = tuple(q*r*i+t*k for i,k in zip(u,v,strict=True))
        last = tuple(w*i for i in v)
        if any(i%(s*q) for i in offset+last):
            continue
        yield tuple(i//(s*q) for i in offset),u,tuple(i//(s*q) for i in last)


def bezout(polys,degree):
    """Solve sum w_i(X) f_i(X) = 1 exactly over Z, using coefficient rows."""
    size = max(map(len,polys))+degree
    n = degree+1
    columns = [[0]*i+list(p)+[0]*(size-len(p)-i) for p in polys for i in range(degree+1)]
    image = affine_image.discover(zip(*columns,strict=True),[0]*size)
    solution = image.preimage([1]+[0]*(size-1))
    if solution is not None:
        return tuple(solution[i*n:(i+1)*n] for i in range(len(polys)))


def adjugate(d,columns):
    (a,b,c),(r,s,t),_ = columns
    return ((a*a-d*b*c,2*a*r-d*(b*t+c*s),r*r-d*s*t),
            (d*c*c-a*b,2*d*c*t-a*s-b*r,d*t*t-r*s),
            (b*b-a*c,2*b*s-a*t-c*r,s*s-r*t))


def values(columns,m,rad,read):
    base,a,b = columns
    steps = product(range(m),range(m) if any(b) else [0])
    for i,j in steps:
        v = tuple((x+i*y+j*z)%m for x,y,z in zip(base,a,b,strict=True))
        yield norm(rad,*v)%m,read(*v)%3


def excludes(law,left,right):
    m = law.modulus
    first = set(values(left,m,law.d,law.first))
    return not any((n,(-c)%3) in first for n,c in values(right,m,law.e,law.second))


def attempts(law,coeffs,axes,ratios,progressions,bound):
    i,j,k = axes
    a,b,c = coeffs[i],coeffs[j],coeffs[k]
    for domain in progressions:
        row,col,last = (domain[v] for v in axes)
        r,s,_ = row
        nums = (a*r**3+coeffs[3],3*a*r*r*s,3*a*r*s*s,a*s**3)
        common = gcd(*nums,b*col[1]**3,c*last[1]**3)
        for scale in range(1,min(common,48)+1):
            if common%scale:
                continue
            n = tuple(v//scale for v in nums)
            if gcd(n[0],law.h)!=1:
                continue
            if any(t%law.h for t in n[1:]):
                continue
            inv = pow(n[0],-1,law.h)
            cofactor = tuple((int(power==0)-inv*t)//law.h for power,t in enumerate(n))
            for left in maps(law.d,ratios[0],n[3],row,(1,0,()),bound):
                polys = adjugate(law.d,left)
                proof = next((p for deg in range(3) if (p:=bezout(polys,deg))),None)
                if proof is None:
                    continue
                for right in maps(law.e,ratios[1],-b*col[1]**3//scale,col,last,bound):
                    yield dict(module=law.module,theorem=law.theorem,d=law.d,e=law.e,
                               modulus=law.modulus,axes=axes,domain=domain,scale=scale,
                               left=left,right=right,adjugate=proof,inv=inv,cofactor=cofactor)


def search(poly,laws,bound=18):
    """No built-in equations. The field facts are an explicit input."""
    if set(poly)!={'aaa','bbb','ccc',''} or any(type(c) is not int or
            not 0<abs(c)<=10**8 for c in poly.values()):
        return
    content = gcd(*poly.values())
    coeffs = tuple(poly[t]//content for t in ('aaa','bbb','ccc',''))
    domains = None
    for law in laws:
        for i in range(3):
            first = direction(coeffs[i],coeffs[3],law.d)
            if not first:
                continue
            for j in range(3):
                if i==j:
                    continue
                k = 3-i-j
                second = direction(coeffs[j],coeffs[k],law.e)
                if not second:
                    continue
                if domains is None:
                    domains = forced(coeffs)
                if not domains:
                    return
                for plan in attempts(law,coeffs,(i,j,k),(first,second),domains,bound):
                    if excludes(law,plan['left'],plan['right']):
                        return dict(**plan,content=content)


def discover(trees,laws):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree,binders)
        except ValueError:
            continue
        if len(binders)==3 and (plan:=search(poly,laws)):
            return dict(method='paired_forms',poly=poly,variables=''.join(binders.values()),
                        args=list(binders),plan=plan)


def progression_tests(poly,variables,plan):
    """Entail every progression before making a substitution on that branch."""
    lines = []
    content = plan['content']
    base = {k:v//content for k,v in poly.items()}
    expr = jump.expr(base)
    if content!=1:
        lines += [f'have eq : ({expr} : ℤ) = 0 := by',
                  f'  apply mul_left_cancel₀ (by decide : ({content} : ℤ) ≠ 0)',
                  '  linear_combination original']
    else:
        lines.append('have eq := original')
    vs = ' '.join(variables)
    args = ' '.join(f'(↑{x})' for x in variables)
    for x,(_,_,tests) in zip(variables,plan['domain'],strict=True):
        for m,d,r in tests:
            cond = f'{m//d}*({x}-{r})'
            lines += [f'have forced{x}{m} : ({m}:ℤ) ∣ {cond} := by',
                      f'  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ {m}).mp',
                      '  push_cast',
                      f'  have check : ∀ {vs} : ZMod {m}, {expr} = 0 → {cond} = 0 := by decide +kernel',
                      f'  apply check {args}',
                      f'  simpa using congrArg (Int.castRingHom (ZMod {m})) eq']
    names = []
    for x,(r,n,_) in zip(variables,plan['domain'],strict=True):
        name = 't'+x if n!=1 else x
        if n!=1:
            lines += [f'obtain ⟨{name},rfl⟩ : ∃ t : ℤ, {x} = ({r})+{n}*t :=',
                      f'  ⟨({x}-({r}))/{n},by omega⟩']
        names.append(name)
    return lines,names


def triple(xs):
    return '⟨'+','.join(xs)+'⟩'


def vector(columns,u,v):
    return triple(affine_image.form((b,c),(u,v),a) for a,b,c in zip(*columns,strict=True))


def emit(poly,variables,plan):
    prop = f"∀ {' '.join(variables)} : ℤ, {exhaustive.equation(poly)} → False"
    lines,names = progression_tests(poly,variables,plan)
    lines.insert(0,"intro "+' '.join(variables)+' original')
    x,y,z = [names[i] for i in plan['axes']]
    left = vector(plan['left'],x,'0')
    right = vector(plan['right'],y,z)
    def term(coeffs):
        return jump.expr({'a'*i:c for i,c in enumerate(coeffs) if c},{'a':x})
    w = triple(term(p) for p in plan['adjugate'])
    m,scale = plan['modulus'],plan['scale']
    ns = 'Adynatos.Pure.'
    lines += [f"refine {ns}PairLaw.exclude {plan['theorem']} {left} {right}",
              f"  {w} {plan['inv']} ({term(plan['cofactor'])}) (by decide) ?_ ?_ ?_ ?_",
              f'· simp only [{ns}N];ring',
              f'· simp only [{ns}adj];ring',
              f'· apply mul_left_cancel₀ (by decide : ({scale} : ℤ) ≠ 0)',
              f'  simp only [{ns}N]',
              '  linear_combination eq',
              f'· simp only [{ns}red]',
              '  push_cast',
              f'  generalize ({x} : ZMod {m}) = X',
              f'  generalize ({y} : ZMod {m}) = Y',
              f'  generalize ({z} : ZMod {m}) = Z',
              '  revert X Y Z',
              '  decide +kernel']
    return prop,'\n'.join(lines)
