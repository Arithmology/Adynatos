"""Turn polynomial equations into square tests and discover descent through norms."""
from math import gcd,isqrt

from jump import add,multiply,read_tree
from power_gap import centers,expr,power
from quadratic_divisor import negative_symbol


def validate(poly):
    if (not isinstance(poly,dict) or not poly or len(poly)>80 or any(
            type(c) is not int or not c or not isinstance(m,str) or len(m)>8 or
            not set(m)<=set('abcdefghijklmnopqrstuvwxyz') or m!=''.join(sorted(m))
            for m,c in poly.items())):
        raise ValueError('expected sorted monomials with nonzero integer coefficients')


def square(poly,y):
    """Produce Z²-F = L*poly for a quadratic in any positive power of y."""
    validate(poly)
    if not isinstance(y,str) or len(y)!=1 or y not in 'abcdefghijklmnopqrstuvwxyz':
        raise ValueError('expected one variable')
    n = max(m.count(y) for m in poly)
    if not n or n%2 or any(m.count(y) not in (0,n//2,n) for m in poly):
        return
    a,b,c = [{m.replace(y,''):v for m,v in poly.items() if m.count(y)==i}
             for i in (n,n//2,0)]
    k = 2 if any(v%2 for v in b.values()) else 1
    half = {m:k*v//2 for m,v in b.items()}
    z = add(half,multiply(a,{y*(n//2):k}))
    L = add({},a,k*k)
    # Cancel in the polynomial identity itself, before evaluating any parameter.
    # This remains valid even when the common monomial vanishes.
    for v in sorted(set(''.join(L))):
        e = min(min(m.count(v) for m in L)//2,min(m.count(v) for m in z))
        if e:
            L = {m.replace(v,'',2*e):a for m,a in L.items()}
            z = {m.replace(v,'',e):a for m,a in z.items()}
            half = {m.replace(v,'',e):a for m,a in half.items()}
    f = add(multiply(half,half),multiply(L,c),-1)
    return dict(z=z,f=f,L=L)


def fourth_parts(f):
    """Peel two rational fourth powers using each variable as leading axis."""
    for axis in sorted(set(''.join(f))):
        top = min(f,key=lambda t:(-t.count(axis),-len(t),t))
        if top.count(axis)%4 or any(top.count(v)%4 for v in set(top)):
            continue
        a = abs(f[top])
        if a>4096:
            continue
        sign = 1 if f[top]>0 else -1
        for L,x in centers(add({},f,sign),a,4,axis=axis):
            tail = add(add({},power(x,4),a),f,-sign*L**4)
            if not tail or any(axis in t for t in tail):
                continue
            b = tail[min(tail,key=lambda t:(-len(t),t))]
            if b<=0:
                break
            for M,z in centers(tail,b,4):
                if not add(add({},tail,M**4),power(z,4),-b):
                    yield sign,a,b,L*M,add({},x,M),z
            break


def norm(poly):
    """Seek X⁴−qZ⁴=cW² with a certified obstruction to a nonzero solution."""
    validate(poly)
    for y in sorted(set(''.join(poly))):
        try:
            s = square(poly,y)
            if not s:
                continue
            for sign,a,b,L,x,z in fourth_parts(s['f']):
                # b*a³=q*v⁴ and a=|c|*h², with c squarefree.
                h = max(i for i in range(1,isqrt(a)+1) if a%(i*i)==0)
                c = sign*(a//(h*h))
                for q in range(17,1025,8):
                    if b*a**3%q or any(q%i==0 for i in range(2,isqrt(q)+1)):
                        continue
                    v = isqrt(isqrt(b*a**3//q))
                    if q*v**4!=b*a**3:
                        continue
                    r = next((i for i in range(1,q) if (i*i-c)%q==0 and negative_symbol(i,q)),None)
                    if r:
                        return dict(q=q,c=c,r=r,x=x,z=z,w=s['z'],scales=[a,v,a*h*L**2],
                                    multiplier=add({},s['L'],-sign*a**3*L**4))
        except ValueError:
            continue  # Respect the shared degree and term limits.


def divide(f,d):
    """Seek F=d*Q+r with a constant remainder. Stop on any nonintegral step."""
    def lead(p):
        return max(p,key=lambda t:(len(t),t))
    top = lead(d)
    terms = {}
    while f and (m:=lead(f)):
        if len(terms)>=40 or f[m]%d[top]:
            return
        t = m
        for v in top:
            if v not in t:
                return
            t = t.replace(v,'',1)
        terms[t] = f[m]//d[top]
        f = add(f,multiply(d,{t:terms[t]}),-1)
    return terms,f.get('',0)


def coefficient(poly):
    """Find a polynomial divisor whose entire range has negative symbol."""
    validate(poly)
    for y in sorted(set(''.join(poly))):
        try:
            s = square(poly,y)
            if not s:
                continue
            f = s['f']
            for v in sorted(set(''.join(f))):
                for i in sorted({m.count(v) for m in f}-{0}):
                    group = {m.replace(v,''):c for m,c in f.items() if m.count(v)==i}
                    if len(group)<2 or '' not in group:
                        continue
                    scale = gcd(*group.values())*(1 if group['']>0 else -1)
                    d = {m:c//scale for m,c in group.items()}
                    if d['']%2==0:
                        continue
                    split = divide(f,d)
                    if not split:
                        continue
                    e,r = split
                    P = 4*abs(r)
                    if not 0<P<=4096 or any(c%P for t,c in d.items() if t):
                        continue
                    if not negative_symbol(r,d['']%P):
                        continue
                    positive = all(c>0 and all(t.count(x)%2==0 for x in set(t))
                                   for t,c in d.items())
                    if positive or negative_symbol(r,-d['']%P):
                        return dict(kind='coefficient',d=d,e=e,r=r,positive=positive,**s)
        except ValueError:
            continue


def discover(trees):
    for tree in trees:
        binders = {}
        try:
            poly = read_tree(tree,binders)
        except ValueError:
            continue
        if poly and (p:=norm(poly) or coefficient(poly)):
            return dict(method='root_obstruction',poly=poly,plan=p,
                        variables=''.join(binders.values()),args=list(binders))


def coefficient_proof(poly,variables,p):
    d,r = p['d'],p['r']
    P = 4*abs(r)
    tail = {t:c//P for t,c in d.items() if t}
    args = ' '.join(variables)
    lines = [f'intro {args} eq',f'let dd : ℤ := {expr(d)}',
             f'have sq : ({expr(p["z"])})^2={expr(p["f"])} := by',
             f'  linear_combination ({expr(p["L"])})*eq',
             f'have rem : dd ∣ ({expr(p["f"])})-({r}) := by',
             f'  refine ⟨{expr(p["e"])},?_⟩; unfold dd; ring',
             f'have cls : dd%{P}={d[""]%P} := by',
             f'  rw [show dd={d[""]}+{P}*({expr(tail)}) by unfold dd; ring,Int.add_mul_emod_self_left]',
             '  decide']
    def reject(sign,div):
        return [f'apply Adynatos.RootObstruction.lift (r:=({r})) (s:={sign*d[""]%P}) sq {div}',
                '  (by omega) (by omega) (by norm_num; omega) (by norm_num)']
    if p['positive']:
        lines += ['have hd : 0<dd := by unfold dd; positivity',*reject(1,'rem')]
    else:
        lines += ['by_cases hd : 0<dd','· '+reject(1,'rem')[0],'  '+reject(1,'rem')[1],
                  *reject(-1,'(neg_dvd.mpr rem)')]
    return f'∀ {args} : ℤ, {expr(poly)}=0 → False','\n'.join(lines)


def emit(poly,variables,cert):
    if (not cert or not isinstance(variables,str) or not 'abcde'.startswith(variables) or
            not set(''.join(poly))<=set(variables) or cert!=(norm(poly) or coefficient(poly))):
        raise ValueError('incorrect norm descent certificate')
    if cert.get('kind')=='coefficient':
        return coefficient_proof(poly,variables,cert)
    q,c,r = (cert[k] for k in ('q','c','r'))
    parts = [cert[k] for k in ('x','z','w')]
    values = [f'({k}*({expr(p)}))' for k,p in zip(cert['scales'],parts)]
    args = ' '.join(variables)
    end = ' ∧ '.join(f'({expr(p)} : ℤ)=0' for p in parts)
    impossible = any(set(p)=={''} for p in parts)
    if impossible:
        end = 'False'
    prop = f'∀ {args} : ℤ, {expr(poly)}=0 → {end}'
    proof = [f'intro {args} eq',
             f'have key : {values[0]}^4-{q}*{values[1]}^4=({c})*{values[2]}^2 := by',
             f'  linear_combination ({expr(cert["multiplier"])})*eq',
             f'obtain ⟨hx,hz,hw⟩ := Adynatos.RootObstruction.descent (q:={q}) (c:=({c})) (b:={r})',
             '  (by decide +kernel) (by decide) (by norm_num) (by norm_num)',
             '  (by decide +kernel) (by norm_num) (by decide +kernel)',
             '  '+' '.join(values)+' key']
    if impossible:
        proof.append('norm_num at '+next(h for p,h in zip(parts,['hx','hz','hw']) if set(p)=={''}))
    else:
        proof.append('exact ⟨by linarith only [hx],by linarith only [hz],by linarith only [hw]⟩')
    return prop,'\n'.join(proof)


def obstruction(poly,y,anchor):
    """At a parameter point, search for infinitely many obstructing moduli."""
    from quadratic_divisor import value
    s = square(poly,y)
    if not s:
        return
    vs = sorted(set(''.join(poly))-{y})
    if not isinstance(anchor,dict) or set(anchor)!=set(vs) or any(
            type(n) is not int for n in anchor.values()):
        raise ValueError('supply one integer per parameter')
    r = value(s['f'],anchor)
    if not r:
        return
    for i in range(3,min(1024,4*abs(r)),2):
        if negative_symbol(r,i):
            return dict(r=r,period=4*abs(r),residue=i)


def witness(poly,y,parameters,offsets=(0,1,-1,2,-2)):
    """Find a concrete obstructing divisor without searching for the missing root."""
    from quadratic_divisor import value
    s = square(poly,y)
    if not s:
        return
    vs = sorted(set(''.join(poly))-{y})
    if set(parameters)!=set(vs) or any(type(n) is not int for n in parameters.values()):
        raise ValueError('supply one integer per parameter')
    f = value(s['f'],parameters)
    gaps = [abs(parameters[v]-k) for v in vs for k in offsets]
    candidates = gaps+[gcd(a,b) for i,a in enumerate(gaps) for b in gaps[:i]]
    for d in candidates:
        if d:
            d //= d & -d
            if negative_symbol(f,d):
                return d


def project(poly,y,anchor=None):
    """Always prove the variable-divisor test. Optionally lift a bad residue class."""
    from exhaustive import divided_difference
    from jump import substitute
    s = square(poly,y)
    if not s:
        raise ValueError('expected a quadratic in a power of the named variable')
    args = ' '.join(sorted(set(''.join(poly))))
    f = s['f']
    prop = f'∀ {args} dd : ℤ, {expr(poly)}=0 → '
    ls = [f'intro {args} dd eq',f'have sq : ({expr(s["z"])})^2={expr(f)} := by',
          f'  linear_combination ({expr(s["L"])})*eq']
    if anchor is None:
        prop += f'∀ rr : ℤ, dd ∣ ({expr(f)})-rr → jacobiSym rr dd.natAbs ≠ -1'
        ls += ['intro rr div','exact Adynatos.RootObstruction.test sq div']
        return prop,'\n'.join(ls)
    cert = obstruction(poly,y,anchor)
    if not cert:
        raise ValueError('no negative symbol found at this point')
    rs,period,i = (cert[k] for k in ('r','period','residue'))
    prop += f'0<dd → dd%2=1 → dd%{period}={i} → '
    ls.append('intro hd odd cls')
    terms,comb = [],[]
    for v,k in sorted(anchor.items()):
        prop += f'dd ∣ {v}-({k}) → '
        ls.append(f'rintro ⟨step{v},h{v}⟩')
        val = {'':k} if k else {}
        q = divided_difference(f,v,val)
        f = substitute(f,{v:val})
        terms.append(f'({expr(q)})*step{v}')
        comb.append(f'({expr(q)})*h{v}')
    prop += 'False'
    ls += [f'apply Adynatos.RootObstruction.lift (r:=({rs})) (s:={i}) sq _ hd odd',
           '  (by norm_num; exact cls) (by norm_num)',
           f'refine ⟨{" + ".join(terms) or "0"},?_⟩',
           'linear_combination '+' + '.join(comb) if comb else 'ring']
    return prop,'\n'.join(ls)


def exclude(poly,y,parameters,offsets=(0,1,-1,2,-2)):
    """Return a Lean proof for one rejected parameter tuple, or None."""
    from jump import substitute
    from quadratic_divisor import value
    d = witness(poly,y,parameters,offsets)
    if d is None:
        return
    s = square(poly,y)
    subs = {v:{'':n} for v,n in parameters.items()}
    f = value(s['f'],parameters)
    z = expr(substitute(s['z'],subs))
    L = value(s['L'],parameters)
    prop = f'∀ {y} : ℤ, ({expr(substitute(poly,subs))} : ℤ)=0 → False'
    proof = [f'intro {y} eq',f'have sq : ({z} : ℤ)^2=({f}) := by',
             f'  linear_combination ({L})*eq',
             f'exact Adynatos.RootObstruction.test (r:={f%d}) (d:={d}) sq',
             '  (by decide +kernel) (by norm_num)']
    return prop,'\n'.join(proof)
