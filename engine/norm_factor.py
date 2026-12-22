"""Complete two squares and look for a factor incompatible with the norm."""
from itertools import product
from math import gcd, isqrt

import dilation
import exhaustive
import jump
from jump import add, multiply
from quadratic_divisor import negative_symbol, restriction, value


def scale(poly, n):
    return add({},poly,n)


def divide(poly, d):
    """Division by a monic quadratic in the sole variable."""
    q = {}
    while poly and len(term:=max(poly,key=len))>=2:
        t = term[2:]
        q[t] = poly[term]
        poly = add(poly,multiply({t:q[t]},d),-1)
    return q,poly


def factors(poly, x):
    """Find poly=g*d*e and a constant combination s*d+t*e=k."""
    g = gcd(*poly.values())*(1 if poly[max(poly,key=len)]>0 else -1)
    primitive = {t:c//g for t,c in poly.items()}
    for b,c in product(range(-8,9),repeat=2):
        d = {t:n for t,n in [(x+x,1),(x,b),('',c)] if n}
        e,rest = divide(primitive,d)
        if rest:
            continue
        # For e = h*d + r*x + w, eliminate the linear remainder using d.
        h,rem = divide(e,d)
        r,w = rem.get(x,0),rem.get('',0)
        t = add({x:-r},{'':w-r*b}) if r else {'':1}
        s = add({'':r*r},multiply(t,h),-1)
        k = w*w-r*b*w+r*r*c if r else w
        if k and abs(g*k)<=512:
            yield g,d,e,k,s,t


def norms(poly, vs):
    """For each parameter x, complete the independent squares in y and z."""
    for x in vs:
        y,z = vs.replace(x,'')
        a,c = poly.get(y+y),poly.get(z+z)
        if not a or not c or any(len(t.replace(x,''))>=2 and t not in (y+y,z+z) for t in poly):
            continue
        b = {t.replace(y,''):v for t,v in poly.items() if y in t and t!=y+y}
        d = {t.replace(z,''):v for t,v in poly.items() if z in t and t!=z+z}
        e = {t:v for t,v in poly.items() if y not in t and z not in t}
        rad,step = -a*c,1
        if rad%4==0:
            rad,step = rad//4,2
        if abs(rad)>2 or max(map(len,[*b,*d]),default=0)>4:
            continue
        u = scale(add({y:2*a},b),c)
        v = scale(add({z:2*c},d),step)
        coeff = -4*a*c*c
        h = add(add(scale(multiply(b,b),c*c),multiply(d,d),a*c),e,coeff)
        if h and max(map(len,h))>=3:
            yield x,rad,u,v,coeff,h


def positive(poly, x):
    """Squares that certify positivity of a univariate factor."""
    form = exhaustive.complete_squares(poly,x)
    if form and form['multiplier']>0 and form['n']<0:
        _,a,b = form['parts'][x]
        return [f'{a}*{x}+({b})']
    if '' in poly and all(c>0 and len(t)%2==0 for t,c in poly.items()):
        return ['*'.join(t[:len(t)//2]) for t in poly if t]


def sides(poly, z):
    """Split the equation into f(x,y) = h(x,z)."""
    return ({t:c for t,c in poly.items() if z not in t},
            {t:-c for t,c in poly.items() if z in t})


def parameters(poly, vs, x, m):
    y,z = vs.replace(x,'')
    lhs,rhs = sides(poly,z)
    for r in range(m):
        left = {value(lhs,{x:r,y:i})%m for i in range(m)}
        if any(value(rhs,{x:r,z:j})%m in left for j in range(m)):
            yield r


def prime_factors(n):
    primes = []
    for p in range(2,n+1):
        while n%p==0:
            primes.append(p)
            n //= p
    return primes


def exceptions(a,g,k,d,e,x):
    """Every odd prime in the combination must split or miss a factor."""
    primes,miss = prime_factors(abs(g*k)),[]
    for p in sorted(set(primes)-{2}):
        if not negative_symbol(a,p):
            miss.append((p,None))
            continue
        for index,f in enumerate((d,e)):
            if p<=16 and all(g*value(f,{x:i})%p for i in range(p)):
                miss.append((p,index))
                break
        else:
            return None
    return primes,miss


def search(poly, vs):
    if len(vs)!=3:
        return None
    for x,a,u,v,coeff,h in norms(poly,vs):
        solutions = {}
        for g,d,e,k,s,t in factors(h,x):
            if not positive(d,x):
                if not positive(e,x):
                    continue
                d,e,s,t = e,d,t,s
            test = exceptions(a,g,k,d,e,x)
            if not test:
                continue
            period = 4*abs(a)
            for m in (period,2*period,4*period):
                if m>16:
                    break
                if m not in solutions:
                    solutions[m] = list(parameters(poly,vs,x,m))
                rs = solutions[m]
                if not rs:
                    continue
                ds,es = set(),set()
                for r in rs:
                    i,j = value(d,{x:r})%m,value(e,{x:r})%m
                    if negative_symbol(a,i):
                        ds.add(i)
                    elif negative_symbol(a,j):
                        es.add(j)
                    else:
                        break
                else:
                    pos = [positive(f,x) for f in (d,e)]
                    if es and not pos[1] and not (a<0 and g>0):
                        continue
                    return dict(x=x,a=a,u=u,v=v,coeff=coeff,g=g,d=d,e=e,k=k,s=s,t=t,
                                m=m,rs=rs,ds=sorted(ds),es=sorted(es),pos=pos,
                                primes=test[0],miss=test[1])


def shifted(poly, vs):
    """At x=r look for (±(x-r))*e = y²+v² with v a positive constant."""
    if len(vs) not in (2,3):
        return
    solutions = None
    squares = {z+z for z in vs}
    for x in vs:
        alternatives = []
        for r in (0,1,-1,2,-2,3,-3,4,-4):
            f = {'':r} if r else {}
            rest = jump.substitute(poly,{x:f})
            y = exhaustive.variables(rest)
            if len(y)!=1 or set(rest)!={y+y,''} or abs(rest[y+y])!=1:
                continue
            n = rest[y+y]*rest['']
            if n<=0 or (v:=isqrt(n))**2!=n:
                continue
            if solutions is None:
                rows = (dict(zip(vs,row)) for row in product(range(8),repeat=len(vs)))
                solutions = [row for row in rows if value(poly,row)%8==0]
            rs = sorted({row[x] for row in solutions})
            if not rs:
                return
            for h in (1,-1):
                if any(h*(i-r)%8 not in (3,6,7) for i in rs):
                    continue
                d = scale(add({x:1},f,-1),h)
                e = scale(exhaustive.divided_difference(poly,x,f),-h*rest[y+y])
                # If e(r)=k is coprime to v, lift t*k+w*v=1 to s*d+t*e+w*v=1.
                s,t,w = {},0,1
                if v!=1:
                    k = jump.substitute(e,{x:f})
                    if set(k)!={''} or gcd(k[''],v)!=1:
                        continue
                    t = pow(k[''],-1,v)
                    w = (1-t*k[''])//v
                    s = scale(exhaustive.divided_difference(e,x,f),-h*t)
                step = dict(d=d,e=e,s=s,t=t,w=w,y=y,v=v,coeff=-rest[y+y])
                # On d≤0 expand e in -d and squares. Otherwise try two
                # oppositely oriented shifts whose sum is a positive constant.
                terms = jump.substitute(e,{x:add(f,{x:-h})})
                if all(c>0 and (m in ('',x) or m in squares) for m,c in terms.items()):
                    return dict(x=x,rs=rs,shifts=[step])
                for other in alternatives:
                    total = add(d,other['d'])
                    if set(total)=={''} and total['']>0:
                        return dict(x=x,rs=rs,shifts=[other,step])
                alternatives.append(step)


def parameters_at(poly, vs, x, n):
    y,z = vs.replace(x,'')
    if not any(y in t and z in t for t in poly):
        return list(parameters(poly,vs,x,n))
    rows = (dict(zip(vs,row)) for row in product(range(n),repeat=3))
    return sorted({row[x] for row in rows if value(poly,row)%n==0})


def refinement(poly, vs, x, d, b, cache, limit=1024):
    """Cover every possible divisor by an odd quotient with negative symbol."""
    y,z = vs.replace(x,'')
    separate = not any(y in t and z in t for t in poly)
    period = 4*abs(b)
    for factor in (1,2,3,4,8):
        m = period*factor
        if m>64:
            break
        # Check the two-power and odd parts independently.
        power = m & -m
        mods = [n for n in (power,m//power) if n>1]
        if not separate and max(mods)**3>limit:
            continue
        for n in mods:
            if n not in cache:
                cache[n] = parameters_at(poly,vs,x,n)
        tables = [(n,sorted({value(d,{x:i})%n for i in cache[n]})) for n in mods]
        cases = set()
        for i in range(m):
            if not all(i%n in rs for n,rs in tables):
                continue
            s = gcd(i,factor)
            j = i//s%period
            if not negative_symbol(b,j) or b>0 and not negative_symbol(b,-j%period):
                break
            cases.add((s,j))
        else:
            if cases:
                return tables,sorted(cases)


def refined(poly, vs):
    """At x=r look for a square minus a constant, then refine the linear divisor."""
    if len(vs)!=3 or exhaustive.variables(poly)!=vs:
        return
    for x in vs:
        y,z = vs.replace(x,'')
        cache = {}
        for r in (0,1,-1,2,-2):
            f = {'':r} if r else {}
            rest = jump.substitute(poly,{x:f})
            # At the shift require exactly ±(u²-rad), u a linear form.
            if not rest.get(y+y):
                y,z = z,y
            a = rest.get(y+y,0)
            if abs(a)!=1:
                continue
            cross = rest.get(''.join(sorted(y+z)),0)
            u = add({y:1},{z:a*cross//2})
            rad = -a*rest.get('',0)
            b = rad//4 if rad%4==0 else rad
            if not 0<abs(b)<=4 or scale(rest,a)!=add(multiply(u,u),{'':-rad}):
                continue
            line = add({x:1},f,-1)
            h = 1
            if b<0:
                # A positive sum of squares equals |k|*d*z², hence d>0.
                k = a*poly.get(''.join(sorted(x+z+z)),0)
                rem = add(scale(poly,a),multiply(line,{z+z:k}),-1)
                if not k or rem.get('',0)<=0 or any(c<0 or t and t not in (x+x,y+y,z+z) for t,c in rem.items()):
                    continue
                h = -1 if k>0 else 1
            d = scale(line,h)
            if plan:=refinement(poly,vs,x,d,b,cache):
                e = scale(exhaustive.divided_difference(poly,x,f),-a*h)
                return dict(x=x,z=z,d=d,e=e,u=u,a=a,rad=rad,b=b,tables=plan[0],cases=plan[1])


def discover(trees):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree,binders)
        except ValueError:
            continue
        vs = ''.join(binders.values())
        if len(poly)<=24 and (plan:=search(poly,vs) or shifted(poly,vs) or refined(poly,vs)):
            return dict(method='norm_factor',poly=poly,variables=vs,args=list(binders),plan=plan)


def exclusion(p):
    """Certify the complete prime list, then reject each odd candidate."""
    a,g,k,x = (p[v] for v in ('a','g','k','x'))
    n = abs(g*k)
    lines = [f'have exclude : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ {n} →',
             f'    (p:ℤ) ∣ ({g})*d → (p:ℤ) ∣ ({g})*e → jacobiSym ({a}) p ≠ -1 := by',
             '  intro p hp ne pk pd pe bad']
    if n==1:
        return lines+['  exact hp.not_dvd_one pk']
    lines += [f'  have mem := (Nat.mem_primeFactorsList (n:={n}) (by decide)).mpr ⟨hp,pk⟩',
              f'  rw [show Nat.primeFactorsList {n} = {p["primes"]} by decide +kernel] at mem',
              '  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem']
    for prime,index in p['miss']:
        lines += [f'  by_cases hit : p={prime}', '  · subst p']
        if index is None:
            lines += ['    norm_num at bad']
        else:
            name = 'de'[index]
            lhs = dilation.expression(scale(p[name],g),x+'w')
            rhs = dilation.expression({'w':prime},x+'w')
            lines += [f'    obtain ⟨w,hw⟩ := p{name}',
                      f'    exact Adynatos.Residues.rejectShared {prime} {lhs} {rhs} [{x},w]',
                      '      (by decide) (by simp only [List.length_cons,List.length_nil]; decide +kernel)',
                      f'      (by change {jump.expr(scale(p[name],g))} = {prime}*w',
                      f'          dsimp [{name}] at hw; linear_combination hw)']
    return lines+['  omega']


def reject(p, index):
    name = 'de'[index]
    a = p['a']
    mod = 4*abs(a)
    rs = sorted({r%mod for r in p[name+'s']})
    cases = ' ∨ '.join(f'{name}.natAbs % {mod} = {r}' for r in rs)
    if index==0:
        args = 'fac comb hd.le (by omega) ?_ exclude'
    else:
        args = ('((mul_right_comm _ _ _).trans fac) ((add_comm _ _).trans comb) he '
                '(by omega) ?_ (fun p hp ne pk pe pd => exclude p hp ne pk pd pe)')
    lines = [f'refine Adynatos.NormFactor.reject {args}',
             f'have cover : {cases} := by omega']
    if len(rs)==1:
        return lines+['norm_num [cover]']
    return lines+['rcases cover with '+'|'.join('hit' for _ in rs)+' <;> norm_num [hit]']


def emit_shifted(poly, vs, plan):
    x,rs,steps = plan['x'],plan['rs'],plan['shifts']
    lines = restriction(poly,vs,{x:1},f'1*{x}',8,rs)
    if len(steps)==2:
        cases = ' ∨ '.join(f'0 < ({jump.expr(a["d"])} : ℤ)' for a in steps)
        lines += [f'have cases : {cases} := by omega','rcases cases with hd|hd']
    for a in steps:
        d,e,s = (jump.expr(a[k]) for k in ('d','e','s'))
        y,v = a['y'],a['v']
        proof = [f'have fac : ({d})*({e}) = {y}^2+{v}^2 := by linear_combination ({a["coeff"]})*eq']
        if len(steps)==1:
            squares = ', '.join(f'sq_nonneg ({d if z==x else z})' for z in vs)
            proof += [f'have hd : 0 < ({d} : ℤ) := by','  by_contra! h',
                      f'  have he : 0 ≤ ({e} : ℤ) := by linarith only [h, {squares}]',
                      '  have le := mul_nonpos_of_nonpos_of_nonneg h he',
                      f'  nlinarith only [fac, le, sq_nonneg {y}]']
        proof += [f'exact Adynatos.NormFactor.rejectSum (s:={s}) (t:={a["t"]}) (w:={a["w"]})',
                  '  fac (by ring) hd (by omega)']
        if len(steps)==2:
            lines.append('· '+'\n  '.join(proof))
        else:
            lines += proof
    return lines


def emit_refined(poly, vs, p):
    x,b = p['x'],p['b']
    d,e,u = (jump.expr(p[k]) for k in ('d','e','u'))
    lines = [f'let divisor : ℤ := {d}',
             f'have div : divisor ∣ ({u})^2-({p["rad"]}) := by',
             f'  refine ⟨{e},?_⟩',f'  dsimp [divisor]; linear_combination ({p["a"]})*eq']
    if b<0:
        squares = ', '.join(f'sq_nonneg {v}' for v in vs)
        lines += ['have hd : 0 < divisor := by','  by_contra! h',
                  f'  have le := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg {p["z"]})',
                  '  dsimp [divisor] at le',f'  nlinarith only [eq, le, {squares}]']
    lines += table_proof(poly,vs,p)
    period = 4*abs(b)
    classes = {j for _,j in p['cases']}
    if b>0:
        classes |= {-j%period for j in classes}
    cover = ' ∨ '.join(f't.natAbs % {period} = {j}' for j in sorted(classes))
    lines += [f'have reject (t : ℤ) (sub : t ∣ divisor) (hit : {cover}) : False := by',
              f'  apply Adynatos.QuadraticDivisor.reject (b:=({b})) (dvd_trans sub div) (by omega) (by decide)']
    if len(classes)==1:
        lines.append('  norm_num [hit]')
    else:
        lines.append('  rcases hit with '+'|'.join('k' for _ in classes)+' <;> norm_num [k]')
    split = ' ∨ '.join(f'divisor % {s*period} = {s*j}' for s,j in p['cases'])
    lines.append(f'have cases : {split} := by omega')
    if len(p['cases'])>1:
        lines.append('rcases cases with '+'|'.join('h' for _ in p['cases']))
    for s,_ in p['cases']:
        prefix = '· ' if len(p['cases'])>1 else ''
        lines.append(f'{prefix}exact reject (divisor/{s}) ⟨{s},by omega⟩ (by omega)')
    return lines


def table_proof(poly, vs, p, name='divisor'):
    x = p['x']
    y,z = vs.replace(x,'')
    lines = []
    for m,rs in p['tables']:
        if m**3<=1024 or any(y in t and z in t for t in poly):
            lines += restriction(poly,vs,p['d'],name,m,rs)
        else:
            lhs,rhs = sides(poly,z)
            lines += [f'have mem : {name} % {m} ∈ {rs} ∨ (0:ℤ) % {m} ∈ [] := Adynatos.NormFactor.choose {m}',
                      f'  {dilation.expression(lhs,x+y)} {dilation.expression(rhs,x+z)}',
                      f'  {dilation.expression(p["d"],x)} (.lit 0) {rs} [] {x} {y} {z} (by decide)',
                      f'  (by change {jump.expr(lhs)} = {jump.expr(rhs)}; linear_combination eq)',
                      '  (by decide +kernel)',
                      'simp only [List.mem_cons,List.not_mem_nil,or_false] at mem']
    return lines


def emit(poly, variables, plan):
    p = plan
    prop = f'∀ {" ".join(variables)} : ℤ, {exhaustive.equation(poly)} → False'
    if 'shifts' in p or 'tables' in p:
        emit_plan = emit_shifted if 'shifts' in p else emit_refined
        lines = [f'intro {" ".join(variables)} eq'] + emit_plan(poly,variables,p)
        return prop,'\n'.join(lines)
    x,m,ds,es = (p[v] for v in ('x','m','ds','es'))
    y,z = variables.replace(x,'')
    lhs,rhs = sides(poly,z)
    d,e,s,t,u,v = (jump.expr(p[k]) for k in ('d','e','s','t','u','v'))
    lines = [f'intro {" ".join(variables)} eq',f'let d : ℤ := {d}',f'let e : ℤ := {e}',
             f'have fac : ({p["g"]})*d*e = ({u})^2-({p["a"]})*({v})^2 := by',
             f'  dsimp [d,e]; linear_combination ({p["coeff"]})*eq',
             f'have comb : ({s})*d+({t})*e = ({p["k"]}) := by dsimp [d,e]; ring']
    lines += exclusion(p)
    for name,squares in zip('de',p['pos']):
        if name=='e' and not es:
            continue
        if squares:
            facts = ', '.join(f'sq_nonneg ({term})' for term in squares)
            rel = '<' if name=='d' else '≤'
            lines += [f'have h{name} : 0 {rel} {name} := by dsimp [{name}]; nlinarith only [{facts}]']
        else:
            lines += ['have he : 0 ≤ e := by','  by_contra! neg',
                      f'  nlinarith only [fac, mul_neg_of_pos_of_neg hd neg, sq_nonneg ({u}), sq_nonneg ({v})]']
    lines += [f'have cases : d % {m} ∈ {ds} ∨ e % {m} ∈ {es} := Adynatos.NormFactor.choose {m}',
              f'  {dilation.expression(lhs,x+y)} {dilation.expression(rhs,x+z)}',
              f'  {dilation.expression(p["d"],x)} {dilation.expression(p["e"],x)}',
              f'  {ds} {es} {x} {y} {z} (by decide)',
              f'  (by change {jump.expr(lhs)} = {jump.expr(rhs)}; linear_combination eq)',
              '  (by decide +kernel)',
              'simp only [List.mem_cons,List.not_mem_nil'+
              (',or_false,false_or' if not ds else ',or_false')+'] at cases']
    if ds and es:
        lines += ['rcases cases with left|right']
        for index in (0,1):
            lines.append('· '+'\n  '.join(reject(p,index)))
    else:
        lines += reject(p,0 if ds else 1)
    return prop,'\n'.join(lines)
