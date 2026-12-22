"""Cover the possible signs and residues of a parameter by several divisors."""
from itertools import combinations
from math import isqrt, prod

import conic
import exhaustive
import jump
import norm_factor as norm
from jump import add, multiply as mul
from norm_factor import negative_symbol, scale, value


def split(poly, d, x):
    """Divide by a monic polynomial in x, keeping the other variables formal."""
    q = {}
    degree = max(map(len,d))
    while poly and (t:=max(poly,key=lambda t:t.count(x))).count(x)>=degree:
        part = {t.replace(x,'',degree):poly[t]}
        q = add(q,part)
        poly = add(poly,mul(part,d),-1)
    return q,poly


def roots(poly, x, y, z, delta):
    """Where the discriminant vanishes, one completed square can suffice."""
    A,B,_,D,E,_ = conic.coefficients(poly,x,y,z)
    u = add(add(scale(mul(A,{y:1}),2),mul(B,{z:1})),D)
    for d,_ in conic.factors(delta,x):
        if d[max(d,key=len)]!=1 or split(add(mul(B,D),mul(A,E),-2),d,x)[1]:
            continue
        for w in ({'':1},{x:1,'':-1},{x:1,'':1}):
            root = split(mul(u,w),d,x)[1]
            coeff = split(scale(mul(A,mul(w,w)),4),d,x)[1]
            q,rem = split(add(mul(root,root),mul(coeff,poly),-1),d,x)
            if set(rem)!={''}:
                continue
            c = rem['']
            # c = a*(l*r)^2. Cancel l from the root only when l² divides d.
            for s in range(min(32,isqrt(abs(c))),0,-1):
                if c%(s*s):
                    continue
                a = c//(s*s)
                if a==1 or abs(a)>16:
                    break
                l = prod(p for p in norm.prime_factors(s) if negative_symbol(a,p))
                yield dict(d=d,a=a,l=l,r=s//l,root=root,coeff=coeff,q=q)
                break
            if x+x not in d:
                break


def candidates(poly, x, y, z):
    seen = set()
    for j,k in ((y,z),(z,y)):
        form = conic.norm(poly,x,j,k)
        if not form:
            continue
        for p in roots(poly,x,j,k,form[0]):
            key = (tuple(sorted(p['d'].items())),p['a'],p['l'])
            if key not in seen:
                seen.add(key)
                yield p
        for p in conic.reductions(x,form,16):
            key = (tuple(sorted(p['d'].items())),p['a'],0)
            if key not in seen:
                seen.add(key)
                yield p


def obstruction(p, x, i, m, side):
    """An entire progression of d must give the same odd quotient class."""
    a,d = p['a'],p['d']
    period = 4*abs(a)
    linear = x+x not in d
    step = m*(d[x] if linear else 1)
    n = value(d,{x:i}) if linear else i
    sign = side if a<0 else 1
    root = 'root' in p
    for g in ((1,2,3,4,8) if root else (1,2,4,8)):
        scale = g*p['l']**2 if root else g
        if step%(period*scale) or n%scale:
            continue
        j = sign*n//scale%period
        if negative_symbol(a,j) and (a<0 or negative_symbol(a,-j%period)):
            return g,j


def cover(x, steps, tables, form):
    """Each signed class needs a witness. Share the residue tables across steps."""
    m = prod(n for n,_ in tables)
    rs = [i for i in range(m) if all(i%n in allowed for n,allowed in tables)]
    if not rs:
        return
    quad = x+x in steps[0]['d']
    # Match the order of the nested rcases on the two residue tables.
    rs.sort(key=lambda i:tuple(i%n for n,_ in tables))
    steps = sorted(steps,key=lambda p:p['a']<0)
    hits = [set() for _ in steps]
    branches = []
    for i in rs:
        pair = []
        for side in ([1] if quad else [1,-1]):
            for j,p in enumerate(steps):
                if hit:=obstruction(p,x,i,m,side):
                    hits[j].add(hit)
                    pair.append((j,hit[0]))
                    break
            else:
                return
        branches.append(pair)
    if not all(hits):
        return
    chosen = [dict(p,hits=sorted(row)) for p,row in zip(steps,hits)]
    # With negative numerators the assumed common sign may fail between the roots.
    exceptions = []
    if not quad and any(p['a']<0 for p in steps):
        cuts = [(-p['d'].get('',0))//p['d'][x] for p in steps if p['a']<0]
        D,_,_,f,_ = form
        for i in range(min(cuts),max(cuts)+1):
            if i%m not in rs:
                continue
            if value(D,{x:i})>=0 or value(f,{x:i})>=0:
                return
            exceptions.append(i)
    return dict(x=x,d=steps[0]['d'] if quad else {x:1},tables=tables,steps=chosen,
                branches=branches,middle=exceptions,form=form if exceptions else None)


def search(poly, vs):
    for x in vs:
        y,z = vs.replace(x,'')
        form = conic.norm(poly,x,y,z) or conic.norm(poly,x,z,y)
        if not form:
            continue
        options = list(candidates(poly,x,y,z))
        lines = [p for p in options if x+x not in p['d']]
        groups = [(p,) for p in options if x+x in p['d'] and norm.positive(p['d'],x)]
        groups += [g for n in (1,2,3) for g in combinations(lines,n)]
        if not groups:
            continue
        cache = {}
        for mods in ((8,),(16,),(8,9),(16,9)):
            for n in mods:
                if n not in cache:
                    cache[n] = norm.parameters_at(poly,vs,x,n)
            for group in groups:
                d = group[0]['d'] if x+x in group[0]['d'] else {x:1}
                tables = [(n,sorted({value(d,{x:i})%n for i in cache[n]})) for n in mods]
                if plan:=cover(x,group,tables,form):
                    return plan


def discover(trees):
    return conic.discover(trees,search,'divisor_cover')


def denial(p, idx):
    """Prove a local exclusion once, independently of its use in the cover."""
    a,d,l = p['a'],jump.expr(p['d']),p['l']
    period = 4*abs(a)
    classes = {j for g,j in p['hits']}
    if a>0:
        classes |= {-j%period for j in classes}
    hit = ' ∨ '.join(f'n % {period} = {j}' for j in sorted(classes))
    start = f'have deny{idx} (n : ℕ) (g : ℤ) (strip : ({d} : ℤ)=n*g'
    if 'root' in p:
        u,q,c = (jump.expr(p[k]) for k in ('root','q','coeff'))
        r = p['r']
        lines = [f'{start}*{l}^2) (hit : {hit}) : False := by',
                 f'  have div : ({d}) ∣ ({u})^2-({a})*({l}*{r})^2 := by',
                 f'    refine ⟨{q}, ?_⟩; linear_combination ({c})*eq',
                 f'  refine Adynatos.NormFactor.squareDivisor (r:={r}) (l:={l}) div strip (by decide) (by omega) ?_ ?_']
    else:
        r = jump.expr(p['r'])
        lines = [f'{start}) (small : g ∣ 2^3) (hit : {hit}) : False := by']
        lines += ['  '+t for t in conic.identities(p)+norm.exclusion(p)]
        lines += [f'  refine Adynatos.NormFactor.variableNormPow (m:=3) (a:=({a})) (l:={l}) (r:={r})',
                  '    fac red comb strip small (by omega) ?_ (by simp only [one_mul] at exclude; exact exclude)']
    if len(classes)==1:
        lines.append('  · norm_num [hit]')
    else:
        lines.append('  · rcases hit with '+'|'.join('h' for _ in classes)+' <;> norm_num [h]')
    if 'root' in p:
        lines += ['  · intro p hp ne pd',f'    have le : p ≤ {r} := Nat.le_of_dvd (by decide) pd',
                  '    interval_cases p <;> norm_num at *']
    return lines


def emit(poly, variables, plan):
    prop = f'∀ {" ".join(variables)} : ℤ, {exhaustive.equation(poly)} → False'
    x = plan['x']
    lines = [f'intro {" ".join(variables)} eq']
    for i in plan['middle']:
        D,u,v,f,c = (jump.expr(h,{x:f'({i})'}) for h in plan['form'])
        lines += [f'have gap : {x} ≠ ({i}) := by',f'  intro he; subst {x}',
                  f'  have fac : ({f} : ℤ)=({u})^2-({D})*({v})^2 := by linear_combination ({c})*eq',
                  f'  nlinarith only [fac,sq_nonneg ({u} : ℤ),sq_nonneg ({v} : ℤ)]']
    for idx,p in enumerate(plan['steps']):
        lines += denial(p,idx)
    quad = x+x in plan['d']
    if quad:
        lines += [f'let d : ℤ := {jump.expr(plan["d"])}']
        lines += conic.sign_proof(dict(pos=dict(squares=norm.positive(plan['d'],x))))
    splits = []
    for n,rs in plan['tables']:
        lines += norm.table_proof(poly,variables,dict(plan,tables=[(n,rs)]),'d' if quad else f'1*{x}')
        lines.append(f'have r{n} := mem')
        lines.append('clear mem')
        if len(rs)>1:
            splits.append(f'rcases r{n} with '+'|'.join(f'h{n}' for _ in rs))
    if quad:
        lines.append('dsimp [d] at *')
    if splits:
        lines.append(' <;> '.join(splits))
    def apply(choice,sign):
        j,g = choice
        p = plan['steps'][j]
        d = jump.expr(p['d'])
        scale = g*p['l']**2 if 'root' in p else g
        small = '' if 'root' in p else ' (by decide)'
        return f'exact deny{j} ((({sign})*({d}) : ℤ)/{scale}).toNat ({sign*g}) (by omega){small} (by omega)'
    for pair in plan['branches']:
        if quad:
            lines.append('· '+apply(pair[0],1))
        else:
            pos,neg = pair
            d = jump.expr(plan['steps'][pos[0]]['d'])
            lines += [f'· by_cases hs : 0 ≤ ({d} : ℤ)','  · '+apply(pos,1),'  · '+apply(neg,-1)]
    return prop,'\n'.join(lines)
