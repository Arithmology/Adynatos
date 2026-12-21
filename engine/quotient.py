"""Find variable divisors, prove exact division and search the lifted equation."""
from math import isqrt
import jump


def diagonal(poly):
    """Orient the equation as a*x²+c=b*y² with positive coefficients."""
    if set(poly) != {'aa','bb',''}:
        return None
    sign = 1 if poly['']>0 else -1
    a,b,c = sign*poly['aa'],-sign*poly['bb'],abs(poly[''])
    if a<0:
        a,b = -b,-a
        order = [1,0]
    else:
        order = [0,1]
    if min(a,b)<=0:
        return None
    return a,b,c,order


def norm(poly, limit=256, base_limit=32):
    """Match two conjugate factors. Reject any uncovered small height."""
    data = diagonal(poly)
    if not data:
        return None
    a,b,c,order = data
    for s in range(1,limit+1):
        r = isqrt(1+a*b*s*s)
        if r*r != 1+a*b*s*s:
            continue
        m = 1+isqrt(a*c*s*s//(r-1))
        if m>base_limit:
            return None
        gaps = []
        for y in range(1,m):
            n = b*y*y-c
            t = isqrt(max(0,n)//a)
            if a*t*t==n:
                return None
            gaps.append(t if n>=0 else None)
        return dict(kind='norm',a=a,b=b,c=c,r=r,s=s,m=m,order=order,gaps=gaps)
    return None


def cycle(poly, limit=64):
    """Force successive Euclidean quotients until the signed form repeats."""
    data = diagonal(poly)
    if not data:
        return None
    a,b,c,order = data
    state = a,0,b,-c
    seen,steps = {},[]
    while len(steps)<limit:
        seen[state] = len(steps)
        A,B,C,n = state
        q = (B+isqrt(B*B+4*A*C))//(2*A)
        lo = A*q*q-B*q-C
        hi = A*(q+1)**2-B*(q+1)-C
        if not (max(-C,lo)<min(0,n) and max(0,n)<hi):
            return None
        steps.append(q)
        state = -lo,2*A*q-B,A,-n
        if state in seen:
            i = seen[state]
            return dict(kind='cycle',a=a,b=b,c=c,order=order,start=list(state),
                        initial=steps[:i],loop=steps[i:])
    return None


def reduce_product(poly, a, e):
    """Compute N,T with poly = N + (a*x*y+e)*T in the integer polynomial ring."""
    rest, quotient = dict(poly), {}
    while True:
        t = next((t for t,c in rest.items() if 'a' in t and 'b' in t and c%a==0),None)
        if t is None:
            return rest,quotient
        u = t.replace('a','',1).replace('b','',1)
        factor = rest.pop(t)//a
        quotient = jump.add(quotient,{u:factor})
        rest = jump.add(rest,{u:-e*factor})


def lift(divisor, dividend):
    """Search monomial multipliers. Only a proved forward implication is needed."""
    if not set(divisor)<={'ab',''}:
        return None
    a,e = divisor.get('ab',0),divisor.get('',0)
    if a<=0 or a+e<=0:
        return None
    for multiplier in ('','a','b','aa','ab','bb'):
        product = {''.join(sorted(t+multiplier)):c for t,c in dividend.items()}
        n,t = reduce_product(product,a,e)
        if (not set(n)<={'aa','bb','ab',''} or
                n.get('aa')!=1 or n.get('bb')!=1):
            continue
        p = jump.add(n, {term+'k':-v for term,v in divisor.items()})
        plan = jump.search(p,'ab')
        if not plan:
            continue
        low = plan['lower']
        h,c = n.get('ab',0),n.get('',0)
        # Compare N - (low-2)D with (x-y)^2 on the positive quadrant.
        slope = h+2-(low-2)*a
        if plan['positive'] and low==1 and h==-2 and c==0:
            goal = 'equal'
        elif slope>=0 and slope+c-(low-2)*e>0:
            if plan['positive']:
                goal = 'constant'
            elif e==1 and c==0 and isqrt(low-1)**2==low-1:
                goal = 'square'
            else:
                continue
        else:
            continue
        return dict(kind='lift',multiplier=multiplier,remainder=n,correction=t,
                    lifted=p,descent=plan,goal=goal)
    return None


def render(tree, args):
    if type(tree) is int:
        return f'({tree})'
    op,x,*rest = tree
    if op=='var':
        return 'ab'[args.index(x)]
    return '('+render(x,args)+op+render(rest[0],args)+')'


def discover(trees, divides):
    for d,f in divides:
        args = {}
        try:
            den = jump.read_tree(d,args)
            num = jump.read_tree(f,args)
        except ValueError:
            continue
        if len(args)!=2:
            continue
        plan = lift(den,num)
        if plan:
            plan.update(divisor=render(d,list(args)),dividend=render(f,list(args)))
            return dict(method='quotient',poly=num,variables='ab',args=list(args),plan=plan)
    for tree in trees:
        args = {}
        try:
            poly = jump.read_tree(tree,args)
        except ValueError:
            continue
        if len(args)!=2:
            continue
        plan = norm(poly) or cycle(poly)
        if plan:
            return dict(method='quotient',poly=poly,variables='ab',args=list(args),plan=plan)
    return None


def emit_norm(plan):
    a,b,c = (plan[k] for k in ('a','b','c'))
    u,v = ('ab'[i] for i in plan['order'])
    prop = f'∀ a b : ℤ, {a}*{u}^2+{c}={b}*{v}^2 → False'
    if plan['kind']=='cycle':
        start = ','.join(map(str,plan['start']))
        return prop,(f'intro a b h\nexact Adynatos.Quotient.cycle ⟨{start}⟩ '
                     f'{plan["initial"]} {plan["loop"]} (by decide) (by decide) '
                     f'(by decide +kernel) (by decide +kernel) (by decide) {u} {v} h')
    r,s,m = (plan[k] for k in ('r','s','m'))
    lines = ['intro a b h',f'apply Adynatos.Quotient.norm (r:={r}) (s:={s}) (m:={m})',
             '  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)',
             f'  (by decide) (by decide) _ {u} {v} h',
             'intro x y hx hy lt eq']
    for i,t in enumerate(plan['gaps'],1):
        lines += [f'by_cases h{i} : y={i}',f'· rw [h{i}] at eq']
        if t is None:
            lines.append('  nlinarith [sq_nonneg x]')
        else:
            lines += [f'  exact Adynatos.Quotient.gap (t:={t}) (n:={b}*{i}^2-{c}) (a:={a})',
                      '    (by decide) (by decide) (by decide) (by decide) hx (by linarith)']
    lines.append('omega')
    return prop,'\n'.join(lines)


def emit(poly, variables, plan):
    if plan['kind'] in ('norm','cycle'):
        return emit_norm(plan)
    d,f = plan['divisor'],plan['dividend']
    n = jump.expr(plan['remainder'])
    mul = jump.expr({plan['multiplier']:1})
    t = jump.expr(plan['correction'])
    inner,proof = jump.emit(plan['lifted'],variables,plan['descent'])
    low = plan['descent']['lower']
    goal = plan['goal']
    end = {'equal':'a=b','constant':f'({n})={low-1}*{d}',
           'square':f'∃ z : ℤ, ({n})={d}*z^2'}[goal]
    prop = f'∀ a b : ℤ, 0<a → 0<b → {d} ∣ {f} → {end}'
    lines = ['intro a b ha hb given',f'have descent : {inner} := by',
             '  '+proof.replace('\n','\n  '),'obtain ⟨w,hw⟩ := given',
             f'have div : {d} ∣ ({n}) := by',
             f'  refine ⟨({mul})*w-({t}),?_⟩',f'  linear_combination ({mul})*hw',
             'obtain ⟨k,hk⟩ := div',
             'have ab : 1≤a*b := by nlinarith',
             f'have pos : 0<{d} := by linarith',
             f'by_cases big : {low}≤k']
    call = 'descent k a b big ⟨ha,hb⟩ (by linear_combination hk)'
    if goal=='square':
        lines += [f'· obtain ⟨z,_,hz⟩ := {call}', '  refine ⟨z,?_⟩',
                  '  linear_combination hk - '+d+'*hz']
    else:
        lines.append('· exact ('+call+').elim')
    if goal=='equal':
        lines += [f'have bd := mul_nonpos_of_nonneg_of_nonpos pos.le (by omega : k≤0)',
                  'nlinarith [sq_nonneg (a-b)]']
    else:
        lines += [f'have lower : {low-1}≤k := by', '  by_contra! h',
                  f'  have := mul_le_mul_of_nonneg_left (show k≤{low-2} by omega) pos.le',
                  '  linarith only [this,hk,sq_nonneg (a-b),ab]',
                  f'have val : k={low-1} := by omega', 'rw [val] at hk']
        lines.append('linear_combination hk' if goal=='constant' else
                     f'exact ⟨{isqrt(low-1)},by linear_combination hk⟩')
    return prop,'\n'.join(lines)
