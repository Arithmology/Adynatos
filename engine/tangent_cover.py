"""Eliminate entire families of integral tangent directions on sums of cubes.

All bounds on the search limit discovery. A successful exclusion covers
every point and every direction satisfying the supplied linear relation.
Binary forms are lists of coefficients in ascending powers of u.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import comb, gcd, isqrt, lcm

from tangent import axes, vector


def plane(h):
    """Choose one graph w = r*u+s*v up to permutation and sign."""
    options = [(-a//c,-b//c) for a,b,c in permutations(h) if abs(c)==1]
    return min(options,key=lambda t:(t[0]!=0,t[0]<0,t)) if options else None


def factor(r,s):
    """Remove a shared linear factor with the coordinate product, if present."""
    cubic = [1+s**3,3*s*s*r,3*s*r*r,1+r**3]
    for a,b in [(1,0),(0,1),(r,s)]:
        if not (a or b):
            continue
        g = gcd(a,b)
        a,b = a//g,b//g
        if a:
            z = Fraction(cubic[3],a)
            y = (cubic[2]-b*z)/a
            x = (cubic[1]-b*y)/a
        else:
            x,y,z = [Fraction(c,b) for c in cubic[:3]]
        if [b*x,a*x+b*y,a*y+b*z,a*z]!=cubic:
            continue
        # The positive definite case permits a second, bounded check.
        if y*y>=4*x*z or any(c.denominator!=1 for c in (x,y,z)):
            continue
        content = gcd(int(x),int(y),int(z))*(1 if x>0 else -1)
        q = [int(c)//content for c in (x,y,z)]
        if (4*q[2]-1)*(4*q[0]-1)>=(2*q[1])**2:
            return q,(a*content,b*content)
    return cubic,None


def eliminate(q,r,s):
    """Clear the inverse of the Sylvester matrix for Q and u*v*(ru+sv).

    Each column gives an identity C*u^i*v^(n-i) = Q*A + u*v*(ru+sv)*B.
    Their binomial combination applies to any primitive pair by Bézout.
    """
    return sylvester(q,[0,s,r,0])


def sylvester(first,second):
    """Integer multiple of the inverse for two homogeneous coefficient lists."""
    n = len(first)+len(second)-3
    cols = []
    for f in (first,second):
        for i in range(n-len(f)+2):
            cols.append([0]*i+f+[0]*(n+1-i-len(f)))
    rows = [list(map(Fraction,row))+[int(i==j) for j in range(n+1)]
            for i,row in enumerate(zip(*cols))]
    for i in range(n+1):
        pivot = next((j for j in range(i,n+1) if rows[j][i]),None)
        if pivot is None:
            return None
        rows[i],rows[pivot] = rows[pivot],rows[i]
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for j in range(n+1):
            if i!=j:
                rows[j] = [x-rows[j][i]*y for x,y in zip(rows[j],rows[i])]
    scale = lcm(*(x.denominator for row in rows for x in row[n+1:]))
    return dict(scale=scale,matrix=[[int(x*scale) for x in row[n+1:]] for row in rows])


def prime(m):
    return next((i for i in range(2,isqrt(m)+1) if m%i==0),m)


@lru_cache(None)
def project(m,k):
    """Possible denominators modulo m from tangency and exact division."""
    p = prime(m)
    triples = list(product(range(m),repeat=3))
    def cube(v):
        return sum(i**3 for i in v)
    points = [x for x in triples if (cube(x)-k)%m==0]
    found = set()
    for a,b,c in triples:
        d = cube((a,b,c))%m
        if d in found or gcd(a,b,c,p)>1:
            continue
        if any((a*x*x+b*y*y+c*z*z)%m==0 and 3*(a*a*x+b*b*y+c*c*z)%gcd(m,d)==0
               for x,y,z in points):
            found.add(d)
    return sorted(found)


@lru_cache(None)
def cube_project(m,k):
    """Project cubes using (A³+B³+C³)³ = 27(ABC)³ when A+B+C=0."""
    cs = sorted({i**3%m for i in range(m)})
    if len(cs)>10 or any(i**3%m==0 for i in range(1,m)) or k%m**3==0:
        return []
    ds = set()
    for a,b,c in product(cs,repeat=3):
        if not (a or b or c) or (a+b+c-k)%m:
            continue
        for u,v,w in product(cs,repeat=3):
            i,j,l = a*a*u,b*b*v,c*c*w
            if ((i+j+l)**3-27*i*j*l)%m==0:
                ds.add((u+v+w)%m)
    return sorted(ds)


def power_test(m,s):
    if (m-1)%3:
        return False
    n = (m-1)//3
    return (pow(-(1+s**3),n,m) not in (0,1) and
            all(pow(i,3*n,m)==1 for i in range(1,m)))


def pair_residues(r,s,q,m,allowed):
    p = prime(m)
    out = set()
    for u,v in product(range(m),repeat=2):
        if gcd(u,v,p)>1:
            continue
        d = u**3+v**3+(r*u+s*v)**3
        if allowed and d%m not in allowed:
            continue
        val = q[0]*v*v+q[1]*u*v+q[2]*u*u if len(q)==3 else d
        out.add(val%m)
    return sorted(out)


def small(q,r,s,d):
    """Exclude a small positive definite value by a proved sublevel box."""
    c,b,a = q
    if 4*a<=1 or (4*a-1)*(4*c-1)<(2*b)**2 or d>64:
        return False
    bound = isqrt(4*d)
    for u,v in product(range(-bound,bound+1),repeat=2):
        w = r*u+s*v
        if (a*u*u+b*u*v+c*v*v==d and u**3+v**3+w**3 and
                min(u,v,w)<=0<=max(u,v,w)):
            return False
    return True


def search_plane(k,r,s,moduli):
    q,linear = factor(r,s)
    elim = eliminate(q,r,s)
    rows = []
    if elim:
        M = 3*k*elim['scale']
        left = {e for i in range(1,isqrt(M)+1) if M%i==0 for e in (i,M//i)}
    else:
        left = None
    for m in moduli:
        if left and r==0 and len(q)==4 and any(d%m==0 for d in left) and power_test(m,s):
            rows.append((m,[],'nonzero'))
            left = {d for d in left if d%m}
            if not left:
                break
            if k%m:
                continue
        if m>64:
            continue
        if m==27:
            ds = sorted({2*k%27,-2*k%27})
        elif m<=8:
            ds = project(m,k%m)
        else:
            ds = cube_project(m,k) if k%m==0 else []
        if len(ds)==m:
            ds = []
        values = pair_residues(r,s,q,m,ds)
        if not values:
            return dict(r=r,s=s,q=q,rows=[(m,ds,values)],closed=True)
        if left is None:
            continue
        next_set = {n for n in left if n%m in values or len(q)==4 and -n%m in values}
        if left!=next_set:
            rows.append((m,ds,values))
            left = next_set
        if not left:
            break
    if left is None:
        return dict(r=r,s=s,closed=False)
    boxes = sorted(n for n in left if linear and small(q,r,s,n))
    left -= set(boxes)
    return dict(r=r,s=s,q=q,linear=linear,elim=elim,rows=rows,boxes=boxes,
                remaining=sorted(left),closed=not left)


def search(k,bound=2,moduli=(27,4,8,7,5,11,13,19,31,37,43,61)):
    if type(k) is not int or k<=0:
        raise ValueError('expected a positive integer level')
    aligned = k%9 in (3,6)  # all three coordinates agree and are nonzero modulo three
    if not aligned:
        moduli = tuple(m for m in moduli if m!=27)
    if any(type(m) is not int or m<2 for m in moduli):
        raise ValueError('expected integer moduli greater than one')
    # Also try bounded divisors of the level as power tests.
    moduli = tuple(moduli)+tuple(p for p in range(65,513) if k%p==0 and p not in moduli)
    normals = [h for h in axes(bound) if not aligned or sum(h)%3==0]
    families = {plane(h) for h in normals}
    plans = {p:search_plane(k,*p,moduli) for p in sorted(families-{None})}
    blocked = [h for h in normals if plans.get(plane(h),{}).get('closed')]
    return dict(target=k,bound=bound,blocked=blocked,remaining=[h for h in normals if h not in blocked],
                plans=list(plans.values()))

def identity(elim):
    """Render the two integer cofactors of C*(a*u+b*v)^n."""
    rows = elim['matrix']
    n = len(rows)-1
    def terms(block):
        d = len(block)-1
        return ' + '.join(f'({a*comb(n,j)})*u^{i}*v^{d-i}*a^{j}*b^{n-j}'
                          for i,row in enumerate(block)
                          for j,a in enumerate(row) if a) or '0'
    return terms(rows[:3]),terms(rows[3:])


def emit_cut(k,plan,index,inputs):
    r,s = plan['r'],plan['s']
    q = plan['q']
    quad = len(q)==3
    shape = '(some '+vector(q[::-1])+')' if quad else 'none'
    val = f'value ({r}) ({s}) {shape} u v'
    lines = [f'have cut{index} : Cut {k} R ({r}) ({s}) := by','  intro u v f']
    checks = []
    facts = []
    for i,(m,ds,values) in enumerate(plan['rows']):
        if values=='nonzero':
            lines += [f'  have row{i} := powerBlock (m:={m}) (n:={(m-1)//3}) f',
                      '    (by decide) (by decide +kernel) (by decide +kernel)']
            checks.append(f'd%{m}≠0')
            facts.append(f'row{i}')
            continue
        branch = 'Or.inl rfl' if not ds else 'Or.inr f.tests'+inputs[m]
        lines += [f'  have row{i} := projectedPair (m:={m}) (p:={prime(m)}) (q:={shape})',
                  f'    (ds:={ds}) (qs:={values}) f (by decide) (by decide) (by decide)',
                  f'    ({branch}) (by decide +kernel)']
        if not values:
            return lines+[f'  exact List.not_mem_nil row{i}']
        checks.append(f'd%{m} ∈ {values}')
        facts.append(f'row{i}')
    C = plan['elim']['scale']
    M = 3*k*C
    a,b = identity(plan['elim'])
    factor = ('⟨1,by simp [value]⟩' if not quad else
              f"⟨({plan['linear'][0]})*u+({plan['linear'][1]})*v,by simp only [value,cube];ring⟩")
    lines += [f'  have div : {val} ∣ 3*({k}:ℤ)*{C} := by',
              f'    apply eliminate (n:={len(q)+1}) f ({factor})',
              '    intro a b',f'    refine ⟨{a}, {b},?_⟩',
              '    simp only [value]' if quad else '    simp only [value,cube]', '    ring']
    if quad:
        c,b,a = q
        A = 4*a-1
        lines += [f'  have bound : u^2+v^2≤4*{val} := by',
                  '    simp only [value]',
                  f'    nlinarith [sq_nonneg ({A}*u+({2*b})*v),sq_nonneg v]',
                  f'  have pos : 0≤{val} := by nlinarith only [bound,sq_nonneg u,sq_nonneg v]']
        checks.append('0≤d')
        facts.append('pos')
        for d in plan['boxes']:
            lines += [f'  have ex{d} := outside (b:={isqrt(4*d)}) (d:={d}) f bound',
                      '    (by decide) (by decide +kernel)']
            checks.append(f'd≠{d}')
            facts.append(f'ex{d}')
    predicate = ' ∧ '.join(checks)
    evidence = '⟨'+','.join(facts)+'⟩' if len(facts)>1 else facts[0]
    lines += [f'  exact noneLeft (M:={M}) (B:={isqrt(M)})',
              f'    (ok:=fun d => decide ({predicate}))',
              f'    (by decide) (by decide) (by decide +kernel) div (decide_eq_true {evidence})']
    return lines


def claim(tag,trial):
    plans = [p for p in trial['plans'] if p['closed']]
    if not plans:
        return None
    k = trial['target']
    tests = {m:ds for p in plans for m,ds,ys in p['rows'] if ds}
    predicates,proofs,inputs = [],[],{}
    for i,(m,ds) in enumerate(tests.items()):
        predicates.append(f'd%{m} ∈ {ds}')
        inputs[m] = '.2'*i+('.1' if i<len(tests)-1 else '')
        if m==27:
            proofs.append('by rcases level (by decide +kernel) (by decide +kernel) eq ok pr with h|h <;> rw [h] <;> decide')
        elif m>8:
            cs = sorted({i**3%m for i in range(m)})
            proofs.append(f'cubeProjected (cs:={cs}) (by decide) (by decide) '
                          '(by decide +kernel) (by decide +kernel) eq ok')
        else:
            proofs.append(f'projected (p:={prime(m)}) (by decide) (by decide) (by decide) (by decide +kernel) eq ok pr')
    rules = ' ∧ '.join(predicates) or 'True'
    lines = [f'let R : ℤ → Prop := fun d => {rules}']
    for i,plan in enumerate(plans):
        lines += emit_cut(k,plan,i,inputs)
    cuts = '['+','.join(vector((p['r'],p['s'])) for p in plans)+']'
    lines += [f'apply excluded (R:=R) (cuts:={cuts}) (by decide) _ _ (by decide +kernel)',
              '· intro x v eq ok pr','  unfold R']
    if len(proofs)>1:
        lines.append('  exact ⟨'+',\n    '.join(proofs)+'⟩')
    else:
        lines.append('  exact '+(proofs or ['True.intro'])[0])
    lines += ['· intro rs mem','  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem',
              '  rcases mem with '+'|'.join('rfl' for _ in plans)]
    lines += [f'  · exact cut{i}' for i in range(len(plans))]
    hs = '['+','.join(map(vector,trial['blocked']))+']'
    left = '['+','.join(map(vector,trial['remaining']))+']'
    statement = f"Adynatos.Tangent.Cover.Remaining {k} {trial['bound']} {left}"
    if k%9 in (3,6):
        lines.insert(0,f'apply cover (hs:={hs}) (by decide +kernel) (by decide +kernel)')
    else:
        lines = [f'suffices blocked : Excluded {k} {hs} by',
                 '  intro x v eq ok h mem orth',
                 f"  have part : (Adynatos.Tangent.axes {trial['bound']}).all "
                 f'(fun z => decide (z ∈ {hs} ∨ z ∈ {left}))=true := by decide +kernel',
                 '  exact (of_decide_eq_true (List.all_eq_true.mp part _ mem)).resolve_left',
                 '    (fun bad => blocked x v eq ok h bad orth)']+lines
    return tag,statement,'open Adynatos.Tangent Adynatos.Tangent.Cover in\n    '+'\n    '.join(lines)
