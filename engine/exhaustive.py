"""Find finite, necessary alternatives over unbounded integers.

Substitutions reduce the number of variables. Search budgets bound
discovery only. Lean checks the domain of every split and all its leaves.
"""
from itertools import permutations, product
from math import isqrt, lcm, prod

import dilation
import jump
import quotient


def variables(poly):
    return ''.join(sorted(set(''.join(poly))))


def divided_difference(poly,x,f):
    """Compute (P(x)-P(f))/(x-f) by differences of powers."""
    q = {}
    for term,c in poly.items():
        power = term.count(x)
        part = {term.replace(x,''):c}
        for i in range(power):
            q = jump.add(q,jump.multiply(part,{x*(power-i-1):1}))
            part = jump.multiply(part,f)
    return q


def primitive_split(poly,limit=4):
    """Find P(u,v)=L*Q and Q=L*T+C*v^n for a primitive input pair."""
    if variables(poly)!='uv' or max(map(len,poly))>8:
        return None
    for r in range(-limit,limit+1):
        f = {'v':r} if r else {}
        if jump.substitute(poly,{'u':f}):
            continue
        q = divided_difference(poly,'u',f)
        rest = jump.substitute(q,{'u':f})
        if len(rest)!=1:
            continue
        term,c = next(iter(rest.items()))
        return dict(r=r,q=q,t=divided_difference(q,'u',f),c=c,n=len(term))


def signed_splits(poly, vs):
    """If P(f)=c≠0, every integral root satisfies x-f | c."""
    for x in vs:
        for y in [None, '', *(v for v in vs if v!=x)]:
            for sign in ([1] if y is None else [1,-1]):
                f = {} if y is None else {y:sign}
                rest = jump.substitute(poly,{x:f})
                if set(rest)!={''} or abs(rest[''])>256:
                    continue
                n = rest['']
                ds = [d for i in range(1,abs(n)+1) if n%i==0 for d in (i,-i)]
                if len(ds)>16:
                    continue
                q = divided_difference(poly,x,f)
                yield dict(rule='divisors',x=x,f=f,constant=n,quotient=q,values=ds)


def complete_squares(poly, vs):
    """Write multiplier * poly as a sum of weighted squares minus n."""
    if not vs or any(x+x not in poly for x in vs) or any(
            t and (len(t)>2 or t[0]!=t[-1]) for t in poly):
        return None
    sign = 1 if poly[vs[0]*2]>0 else -1
    a = {x:sign*poly[x+x] for x in vs}
    if min(a.values())<=0:
        return None
    scale = lcm(*a.values())
    parts = {x:(scale//a[x],2*a[x],sign*poly.get(x,0)) for x in vs}
    n = sum(w*b*b for w,_,b in parts.values())-4*scale*sign*poly.get('',0)
    return dict(parts=parts,n=n,multiplier=4*scale*sign)


def squares(poly, vs):
    """Complete every square and bound the shortest coordinate interval."""
    base = complete_squares(poly,vs)
    if not base:
        return None
    parts,n = base['parts'],base['n']
    if n<0:
        return dict(rule='negative',**base)
    if len(vs)==1 and isqrt(n)**2!=n:
        return dict(rule='gap',**base)
    intervals = []
    for x,(w,a,b) in parts.items():
        t = isqrt(n//w)
        lo,hi = -((t+b)//a),(t-b)//a
        if hi-lo<12:
            intervals.append((hi-lo,x,t,lo,hi))
    if intervals:
        _,x,t,lo,hi = min(intervals)
        return dict(rule='interval',x=x,t=t,values=list(range(lo,hi+1)),**base)


def small_roots(poly, vs):
    """Find a bounded root of a monic quadratic, possibly the other root."""
    for x in vs:
        a = poly.get(x+x)
        if a not in (1,-1) or any(t.count(x)>=2 and t!=x+x for t in poly):
            continue
        b = {t.replace(x,''):a*k for t,k in poly.items() if t.count(x)==1}
        c = {t:a*k for t,k in poly.items() if x not in t}
        for sign in (1,-1):
            # Lower bounds on both sign*b ± c give a lower bound on |b|-|c|.
            bounds, shifts = [], []
            for side in (1,-1):
                gap = jump.add(jump.add({},b,sign),c,side)
                if not variables(gap):
                    bounds.append(gap.get('',0))
                    continue
                form = complete_squares(gap,variables(gap))
                if not form or form['multiplier']<0:
                    break
                bounds.append(-form['n']//form['multiplier'])
                shifts.extend((v,m,d) for v,(_,m,d) in form['parts'].items())
            else:
                # Stay within the existing interval budget of twelve values.
                for t in range(6):
                    if min(bounds)+t*t>1:
                        yield dict(rule='smallRoot',x=x,a=a,b=b,c=c,t=t,sign=sign,
                                   shifts=shifts,values=list(range(-t,t+1)))
                        break


def residue(poly, vs, limit=32, assignments=128):
    for m in range(2,limit+1):
        if m**len(vs)>assignments:
            break
        for row in product(range(m),repeat=len(vs)):
            env = dict(zip(vs,row))
            if sum(c*prod(env[v] for v in t) for t,c in poly.items())%m==0:
                break
        else:
            return m


def search(poly, budget, root=False):
    """Keep the best partial partition for inspection, never as a proof."""
    unknown = dict(poly=poly,rule='open',closed=False)
    if not poly or budget[0]<=0:
        return unknown
    budget[0] -= 1
    vs = variables(poly)
    split = squares(poly,vs)
    if split and split['rule']!='interval':
        return dict(poly=poly,closed=True,**split)
    if not root:
        if not vs:
            return dict(poly=poly,rule='constant',closed=True)
        if len(vs)==2:
            norm = quotient.norm(jump.substitute(poly,{x:{v:1} for x,v in zip(vs,'ab')}))
            if norm:
                return dict(poly=poly,rule='norm',plan=norm,closed=True)
        if not split:
            m = residue(poly,vs)
            if m:
                return dict(poly=poly,rule='residue',m=m,closed=True)
    choices = [split] if split else sorted(signed_splits(poly,vs), key=lambda s:len(s['values']))
    if not choices:
        choices = small_roots(poly,vs)
    best = unknown
    for case in choices:
        children = []
        for d in case['values']:
            value = jump.add(case.get('f',{}),{'':d})
            reduced = jump.substitute(poly,{case['x']:value})
            children.append(search(reduced,budget))
        node = dict(poly=poly,children=children,closed=all(c['closed'] for c in children),**case)
        if node['closed']:
            return node
        if best is unknown or sum(c['closed'] for c in children)>sum(c['closed'] for c in best['children']):
            best = node
        if budget[0]<=0:
            break
    return best


def vieta(poly, budget):
    """Descend in the largest eligible coordinate, then cover the boundary."""
    vs = variables(poly)
    if len(vs)!=3:
        return None
    n = abs(poly.get('',0))
    mixed = set(poly)-{'',*(v+v for v in vs)}
    if len(mixed)!=1:
        return None
    term = mixed.pop()
    if set(term)!=set(vs):
        return None
    r = abs(poly[term])
    # Each axis costs 2*t-1 signed branches. Share the remaining nodes
    # equally, keeping the original small thresholds for partial traces.
    thresholds = range(1,max(6,(budget[0]//3+1)//2)+1)
    if term==vs and all(abs(poly.get(v+v,0))==1 for v in vs):
        axes = vs
        sizes = [(t,t) for t in thresholds if n < (r*t-3)*t*t]
    elif len(term)==4:
        x = next(v for v in vs if term.count(v)==2)
        axes = vs.replace(x,'')
        if any(abs(poly.get(v+v,0))!=1 for v in axes):
            return None
        d = abs(poly.get(x+x,0))
        sizes = [(u,t) for u,t in product(thresholds,repeat=2)
                 if r*u*u>=2 and r*t*t>=d and d*u*u+n < (r*u*u-2)*t*t]
    else:
        return None
    if not sizes:
        return None
    u,t = min(sizes,key=lambda pair:pair[0]+2*pair[1])
    bounds = {v:t if v in axes else u for v in vs}
    children = []
    for v,limit in bounds.items():
        for i in range(1-limit,limit):
            q = jump.substitute(poly,{v:{'':i} if i else {}})
            child = search(q,budget)
            if not child['closed'] and budget[0]>0:
                # A mixed binary quadratic at the boundary can be definite.
                a,b = vs.replace(v,'')
                A,B,C = q.get(a+a,0),q.get(a+b,0),q.get(b+b,0)
                if (set(q)<={'',a+a,a+b,b+b} and A*q.get('',0)>0 and 4*A*C>=B*B):
                    child = dict(rule='definite',poly=q,closed=True)
                elif m:=residue(q,variables(q),assignments=32**2):
                    child = dict(rule='residue',poly=q,m=m,closed=True)
            children.append(child)
    return dict(rule='vieta',poly=poly,axes=axes,bounds=bounds,term=term,
                children=children,closed=all(c['closed'] for c in children))


def discover(trees, trace=None):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree,binders)
        except ValueError:
            continue
        if not 1<=len(binders)<=4 or not 1<=len(poly)<=24:
            continue
        # Leave simple congruence contradictions to the cheaper built-in tactic.
        if residue(poly,variables(poly),16):
            continue
        budget = [160]
        plan = search(poly,budget,root=True)
        if not plan['closed']:
            plan = vieta(poly,budget) or plan
        if (not plan['closed'] and tree[0]=='-' and tree[2]==0 and
                isinstance(tree[1],list) and tree[1][0]=='*'):
            factors = [jump.read_tree(t,binders) for t in tree[1][1:]]
            children = [search(p,budget) for p in factors]
            plan = dict(rule='product',poly=poly,children=children,closed=all(c['closed'] for c in children))
        seed = dict(method='exhaustive',poly=poly,variables=''.join(binders.values()),
                    args=list(binders),plan=plan)
        if trace is not None and plan['rule']!='open':
            trace.append(seed)
        if plan['closed']:
            return seed


def equation(poly):
    return f'({jump.expr(poly)} : ℤ) = 0'


def vieta_certificate(node, depth):
    poly,axes,bounds,term = (node[k] for k in ('poly','axes','bounds','term'))
    vs = variables(poly)
    eq,nxt = f'eq{depth}',f'eq{depth+1}'
    lines = [f'obtain ⟨{",".join(vs)},{eq},least⟩ := Adynatos.Coverage.least',
             f'  (P:=fun {" ".join(vs)} : ℤ => {equation(poly)}) {eq}']
    children = iter(node['children'])
    for v,limit in bounds.items():
        values = range(1-limit,limit)
        cases = ' ∨ '.join(f'{v}=({i})' for i in values)
        lines += [f'have lo{v} : {limit} ≤ |{v}| := by',
                  '  by_contra! h','  have := abs_lt.mp h']
        if limit==1:
            lines.append(f'  have hit : {cases} := by omega')
        else:
            lines += [f'  have cases : {cases} := by omega',
                      '  rcases cases with '+'|'.join('hit' for _ in values)]
        for _ in values:
            child = next(children)
            branch = [f'rw [hit] at {eq}',
                      f'have {nxt} : {equation(child["poly"])} := by linear_combination {eq}']
            lines.append('  · '+'\n'.join(branch+certificate(child,depth+1)).replace('\n','\n    '))

    fixed = ''.join(v for v in vs if v not in axes)
    orders = [fixed+''.join(p) for p in permutations(axes)]
    triple = len(axes)==3
    tests = [f'(|{x}| ≤ |{y}| ∧ |{y}| ≤ |{z}|)' if triple else f'|{y}| ≤ |{z}|'
             for x,y,z in orders]
    lines += ['have orders : '+' ∨ '.join(tests)+' := by omega',
              'rcases orders with '+'|'.join('⟨xy,yz⟩' if triple else 'yz' for _ in orders)]
    for x,y,z in orders:
        sign = poly[z+z]
        c = jump.expr({t:sign*k for t,k in poly.items() if z not in t})
        p = f'({sign*poly[term]})*{x}' + ('' if triple else '^2')
        args = f'(n:={abs(poly.get("",0))}) (r:={abs(poly[term])})'
        if triple:
            bound = f'productGap {args} lo{x} xy'+4*' (by decide)'
        else:
            d = abs(poly.get(x+x,0))
            bound = f'squareGap {args} (d:={d}) lo{x} lo{y}'+6*' (by decide)'
        new = ' '.join('w' if v==z else v for v in vs)
        lines += [f'· have gap := Adynatos.Coverage.{bound}',
                  f'  obtain ⟨w,lt,root⟩ := Adynatos.Coverage.smaller (p:={p}) (c:={c}) yz',
                  '    (by rw [abs_lt]; norm_num [abs_mul,abs_pow,sq_abs]',
                  f'        constructor <;> nlinarith only [gap,sq_nonneg {x},sq_nonneg {y}])',
                  f'    (by linear_combination ({sign})*{eq})',
                  f'  have := least {new} (by linear_combination ({sign})*root)',
                  '  omega']
    return lines


def certificate(node, depth):
    if not node['closed']:
        raise ValueError('unresolved branch')
    poly,rule = node['poly'],node['rule']
    vs = variables(poly)
    eq,nxt = f'eq{depth}',f'eq{depth+1}'
    if rule=='vieta':
        return vieta_certificate(node,depth)
    if rule=='definite':
        a,b = vs
        A,B = poly[a+a],poly.get(a+b,0)
        return [f'nlinarith only [{eq},sq_nonneg (2*({A})*{a}+({B})*{b}),sq_nonneg {b}]']
    if rule=='constant':
        return [f'exact (by decide : ({poly[""]}:ℤ) ≠ 0) {eq}']
    if rule=='norm':
        prop,proof = quotient.emit_norm(node['plan'])
        sign = 1 if poly['']>0 else -1
        return [f'have exclude : {prop} := by','  '+proof.replace('\n','\n  '),
                f'exact exclude {" ".join(vs)} (by linear_combination ({sign})*{eq})']
    if rule=='residue':
        form = dilation.expression(poly,vs)
        return [f'exact Adynatos.Residues.rejectShared {node["m"]} {form} (.lit 0) [{",".join(vs)}]',
                f'  (by decide) (by simp only [List.length_cons,List.length_nil]; decide +kernel) {eq}']

    def bullet(block):
        return '· '+'\n'.join(block).replace('\n','\n  ')

    if rule=='product':
        a,b = (jump.expr(c['poly']) for c in node['children'])
        lines = [f'have fact : ({a}) * ({b}) = (0:ℤ) := by linear_combination {eq}',
                 f'rcases mul_eq_zero.mp fact with {nxt}|{nxt}']
        for c in node['children']:
            lines.append(bullet(certificate(c,depth+1)))
        return lines
    if rule=='divisors':
        x = node['x']
        f = jump.expr(node['f'])
        lines = [f'have div : ({x}-({f})) ∣ ({node["constant"]}:ℤ) := by',
                 f'  refine ⟨-({jump.expr(node["quotient"])}),?_⟩',
                 f'  linear_combination {eq}',
                 f'have cover := Adynatos.Coverage.signed (ds:={node["values"]})',
                 '  (by decide) (by decide +kernel) div',
                 'simp only [List.mem_cons,List.not_mem_nil,or_false] at cover']
    elif rule=='smallRoot':
        b,c,t = jump.expr(node['b']),jump.expr(node['c']),node['t']
        bound = 'le_abs_self' if node['sign']==1 else 'neg_le_abs'
        facts = [f'{bound} ({b} : ℤ)']
        facts.extend(f'sq_nonneg ({m}*{v}+({d}))' for v,m,d in node['shifts'])
        x,f = f'r{depth}','0'
        lines = [f'obtain ⟨{x},bd,h{depth}⟩ := Adynatos.Coverage.smallRoot',
                 f'  (x:={node["x"]}) (b:={b}) (c:={c}) (t:={t}) (by decide)',
                 f'  (by rw [abs_lt]; constructor <;> nlinarith only [{", ".join(facts)}])',
                 f'  (by linear_combination ({node["a"]})*{eq})']
        eq = f'h{depth}'
    else:
        n = node['n']
        terms = {x:f'({a}*{x}+({b}))' for x,(_,a,b) in node['parts'].items()}
        total = '+'.join(f'{w}*{terms[x]}^2' for x,(w,_,_) in node['parts'].items())
        lines = [f'have total : {total}=({n}:ℤ) := by linear_combination ({node["multiplier"]})*{eq}']
        if rule=='gap':
            return lines+[f'exact Adynatos.Coverage.nonsquare (x:={terms[vs]}) (n:={n}) (t:={isqrt(n)})',
                          '  (by decide) (by decide) (by decide) (by simpa using total)']
        positive = ', '.join(f'sq_nonneg {z}' for z in terms.values())
        if rule=='negative':
            return lines+[f'nlinarith only [total, {positive}]']
        x,f = node['x'],'0'
        w,a,b = node['parts'][x]
        lines += [f'have le : {w}*{terms[x]}^2 ≤ {n} := by nlinarith only [total, {positive}]',
                  f'have bd := Adynatos.Coverage.bound (a:={a}) (x:={x}) (b:={b}) (c:={w}) (n:={n})',
                  f'  (t:={node["t"]}) (by decide) (by decide) (by decide) le']
        if not node['values']:
            return lines+['omega']
    if rule!='divisors':
        cases = ' ∨ '.join(f'{x}=({d})' for d in node['values'])
        lines.append(f'have cover : {cases} := by omega')
    lines.append('rcases cover with '+'|'.join('hit' for _ in node['values']))
    for d,child in zip(node['values'],node['children'],strict=True):
        branch = [f'have link : {x}=({f})+({d}) := by omega',f'rw [link] at {eq}',
                  f'have {nxt} : {equation(child["poly"])} := by linear_combination ({node.get("a",1)})*{eq}']
        lines.append(bullet(branch+certificate(child,depth+1)))
    return lines


def emit(poly, variables, plan):
    args = ' '.join(variables)
    return f'∀ {args} : ℤ, {equation(poly)} → False', '\n'.join(
        [f'intro {args} eq0',*certificate(plan,0)])
