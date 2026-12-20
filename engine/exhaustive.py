"""Find finite, necessary alternatives over unbounded integers.

Substitutions reduce the number of variables. Search budgets bound
discovery only. Lean checks the domain of every split and all its leaves.
"""
from itertools import product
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


def squares(poly, vs):
    """Complete every square and bound the shortest coordinate interval."""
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
    base = dict(parts=parts,n=n,multiplier=4*scale*sign)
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


def residue(poly, vs, limit=32):
    for m in range(2,limit+1):
        if m**len(vs)>128:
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


def certificate(node, depth):
    if not node['closed']:
        raise ValueError('unresolved branch')
    poly,rule = node['poly'],node['rule']
    vs = variables(poly)
    eq,nxt = f'eq{depth}',f'eq{depth+1}'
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
        cases = ' ∨ '.join(f'{x}=({d})' for d in node['values'])
        lines.append(f'have cover : {cases} := by omega')
    lines.append('rcases cover with '+'|'.join('hit' for _ in node['values']))
    for d,child in zip(node['values'],node['children'],strict=True):
        branch = [f'have link : {x}=({f})+({d}) := by omega',f'rw [link] at {eq}',
                  f'have {nxt} : {equation(child["poly"])} := by linear_combination {eq}']
        lines.append(bullet(branch+certificate(child,depth+1)))
    return lines


def emit(poly, variables, plan):
    args = ' '.join(variables)
    return f'∀ {args} : ℤ, {equation(poly)} → False', '\n'.join(
        [f'intro {args} eq0',*certificate(plan,0)])
