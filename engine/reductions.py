"""Discover reductions from integer polynomials and certify their exact scope."""
import frames
import jump
import product_rules
from power_gap import expr
from rays import mul, shift, sub
from refutation import render

NS = 'Adynatos.Refutation.Product'
MODULES = ['Refutation','FiniteRules','ProductRules','ProjectionRules','FrameBounds']


def positive(f):
    return f[0]>0 and min(f)>=0


def tail(frame,B,direction):
    # Set t = ±(B+1+w). A positive constant and nonnegative higher
    # coefficients give a strict sign for every nonnegative w.
    def translate(f):
        return [v*direction**j for j,v in enumerate(shift(f,direction*(B+1)))]
    q = frame['scale']
    s,r = translate(frame['total']),translate(frame['rhs'])
    if positive([-v for v in s]):
        s,r = [-v for v in s],[-v for v in r]
        flip = True
    elif positive(s):
        flip = False
    else:
        return
    gap = sub(s,[2],q,q)
    if positive(sub(gap,r)) and positive(sub(gap,r,1,-1)):
        if positive(r) or positive([-v for v in r]):
            return dict(rule='small',flip=flip,positive=positive(r))
    if positive(sub(r,mul(mul(s,s),s),27,q)):
        return dict(rule='large',flip=flip)


def cut(frame,limit=64):
    for B in range(limit+1):
        tails = [tail(frame,B,d) for d in (1,-1)]
        if all(tails):
            return B,tails


def window(frame,B):
    return product_rules.attempt(frame['scale'],lambda t:frames.value(frame['total'],t),
                                 lambda t:frames.value(frame['rhs'],t),range(-B,B+1))


def bracket(frame,cut_at,d=32):
    """Trap the balancing point between adjacent rational slopes on both rays."""
    B,tails = cut_at
    if len(frame['rhs'])!=4 or any(t['rule']!='large' for t in tails):
        return
    q = frame['scale']
    def difference(direction,n):
        s = [direction*frame['total'][0],frame['total'][1]]
        r = [direction**(j+1)*v for j,v in enumerate(frame['rhs'])]
        p = [0,0,q*n*n*d*s[0],q*n*n*(d*s[1]+2*n)]
        return sub(p,r,1,d**3)
    for n in range(4*d):
        if difference(1,n)[-1]>=0 or difference(1,n+1)[-1]<=0:
            continue
        tests = [difference(j,n+1) for j in (1,-1)]
        tests += [[-x for x in difference(j,n)] for j in (1,-1)]
        for H in range(B,65):
            if all(positive(shift(g,H+1)) for g in tests):
                return H,n,d


def reduce_frame(frame):
    cut_at = cut(frame)
    if not cut_at:
        return
    B,tails = cut_at
    band = bracket(frame,cut_at)
    # Limit proof construction only. Both infinite tails are mandatory.
    for H in ([band[0],B] if band else [B]):
        if max(abs(frames.value(frame['rhs'],t)) for t in range(-H,H+1)) >= 1025**3*frame['scale']:
            continue
        D,r = window(frame,H)
        if r.tree is not None:
            return dict(rule='tails',frame=frame,B=H,D=D,tails=tails,
                        band=list(band[1:]) if band and H==band[0] else None,
                        closed=all(t['rule']=='small' for t in tails))


def modular(frame,m):
    return product_rules.project(frame['scale'],lambda t:frames.value(frame['total'],t),
                                 lambda t:frames.value(frame['rhs'],t),m)


def plan(poly):
    partial = None
    for frame in frames.frames(poly):
        strategy = reduce_frame(frame)
        if strategy and strategy['closed']:
            return strategy
        for m in range(2,10):
            if not modular(frame,m)[0]:
                return dict(rule='projection',frame=frame,m=m,closed=True)
        if strategy and (partial is None or partial['rule']=='identity'):
            partial = strategy
        elif partial is None:
            partial = dict(rule='identity',frame=frame,closed=False)
    return partial


def discover(trees,trace):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree,binders)
        except ValueError:
            continue
        if len(binders)!=3:
            continue
        p = plan(poly)
        if p:
            row = dict(method='reductions',poly=poly,variables='abc',args=list(binders),plan=p)
            trace.append(row)
            if p['closed']:
                return row


def series(coeffs,t):
    return '('+jump.expr({'t'*i:c for i,c in enumerate(coeffs) if c},{'t':t})+')'


def render_tail(frame,B,direction,side):
    arg = f'({direction}*({B+1}+w))'
    s,r = [series(frame[k],arg) for k in ('total','rhs')]
    if side['flip']:
        s,r = '(-'+s+')','(-'+r+')'
    return arg,s,r


def bridge(frame):
    T = '('+expr(frame['parameter'])+')'
    factors = ','.join('('+expr(f)+')' for f in frame['factors'])
    s,r = (series(frame[k],'t') for k in ('total','rhs'))
    q = frame['scale']
    form = f'⟨{q},fun t => {s},fun t => {r}⟩'
    proof = [f'let t : ℤ := {T}',f'let f : {NS}.Form := {form}',
             f'have h : {NS}.Has {q} {s} {r} := by',
             '  refine ⟨'+factors+',?_,?_⟩',
             '  · dsimp [t];ring',
             f'  dsimp [t];linear_combination ({frame["multiplier"]}) * eq']
    return T,proof


def projection_proof(f,m):
    keep,tree = modular(f,m)
    if keep:
        raise ValueError('uncovered projection')
    steps = [f'have stable : {NS}.Respects f {m} := by',
             '  intro x y he','  dsimp [f]', '  constructor']
    for k in ('total','rhs'):
        terms = []
        for j,c in enumerate(f[k]):
            if c:
                v = f'(Int.ModEq.refl ({c}:ℤ))'
                for _ in range(j):
                    v = f'({v}.mul he)'
                terms.append(v)
        acc = terms[0]
        for term in terms[1:]:
            acc = f'({acc}.add {term})'
        steps.append(f'  · exact {acc}')
    return steps+['obtain ⟨x,y,z,hs,hr⟩ := h',
                  f'have bad := {NS}.project (m:={m}) (by decide) stable [] {render(tree)}',
                  '  (by decide +kernel) t x y z hs (by rw [show f.scale*x*y*z=f.rhs t from hr])',
                  'simp at bad']


def emit(poly,variables,cert):
    if variables!='abc' or not cert or cert!=plan(poly):
        raise ValueError('inconsistent reduction')
    f = cert['frame']
    T,steps = bridge(f)
    q = f['scale']
    goal = 'False'
    if cert['rule']=='projection':
        steps += projection_proof(f,cert['m'])
    elif cert['rule']=='identity':
        goal = f'{NS}.Has {q} {series(f["total"],T)} {series(f["rhs"],T)}'
        steps += ['exact h']
    else:
        B,D = cert['B'],cert['D']
        _,result = window(f,B)
        alternatives = []
        branches = []
        for direction,side in zip((1,-1),cert['tails']):
            arg,s,r = render_tail(f,B,direction,side)
            if side['rule']=='large':
                goal = f'{NS}.Ordered {q} {s} {r}'
                if cert['band']:
                    n,d = cert['band']
                    goal = f'{NS}.Band {q} {s} {r} ({n}*({B+1}+w)) ({n+1}*({B+1}+w)) {d}'
                alternatives.append(f'(∃ w : ℤ, 0≤w ∧ {T}={arg} ∧ {goal})')
            branches.append((arg,s,r,side))
        if alternatives:
            goal = ' ∨ '.join(alternatives)
        steps += [f'by_cases core : |t|≤({B}:ℤ)',
                  '· obtain ⟨x,y,z,hs,hr⟩ := h',
                  f'  exact ({NS}.exclude (f:=f) (ts:={NS}.interval {B}) (D:={D})',
                  f'    (by decide +kernel) {render(result.tree)} (by decide +kernel)',
                  f'    t x y z ({NS}.mem_interval core) hs hr).elim',
                  f'have split : {B}<t ∨ t< -{B} := by',
                  '  by_contra! hbad','  exact core (abs_le.mpr (by omega))',
                  'rcases split with pos|neg']
        for i,(arg,s,r,side) in enumerate(branches):
            delta = 't' if not i else '-t'
            steps += [f'· let w := {delta}-{B+1}', '  have hw : 0≤w := by dsimp [w];omega',
                      f'  have ht : t={arg} := by dsimp [w];ring','  rw [ht] at h']
            var = f'({NS}.flip h)' if side['flip'] else 'h'
            if side['rule']=='small':
                steps += ['  exfalso',f'  refine {NS}.small (by decide) ?_ ?_ ?_ {var}',
                          '  · apply '+('ne_of_gt' if side['positive'] else 'ne_of_lt')+
                          ';rw [←sub_pos];ring_nf;positivity',
                          '  all_goals rw [←sub_pos];ring_nf;positivity']
            else:
                if len(alternatives)==2:
                    steps.append('  '+('right' if i else 'left'))
                steps += ['  refine ⟨w,hw,ht,?_⟩']
                if cert['band']:
                    steps += [f'  refine {NS}.band (by decide) ?_ (by decide) (by positivity) (by positivity) ?_ ?_ ?_',
                              '  · ring_nf;positivity',
                              '  · rw [←sub_pos];ring_nf;positivity',
                              '  · rw [←sub_pos];ring_nf;positivity']
                steps += [f'  refine {NS}.large (by decide) ?_ ?_ {var}',
                          '  · ring_nf;positivity','  rw [←sub_pos];ring_nf;positivity']
    return f'∀ a b c : ℤ, {expr(poly)} = 0 → {goal}', '\n'.join(['intro a b c eq',*steps])


def remaining(cert):
    """Emit the exact hypotheses needed to refute each surviving ordered ray."""
    if cert['rule']!='tails':
        return []
    f,B = cert['frame'],cert['B']
    q = f['scale']
    out = []
    for direction,side in zip((1,-1),cert['tails']):
        if side['rule']!='large':
            continue
        _,s,r = render_tail(f,B,direction,side)
        parts = ['0≤w','0<u','u≤v']
        if cert['band']:
            n,d = cert['band']
            parts.extend([f'{d}*u<{n+1}*({B+1}+w)',f'{n}*({B+1}+w)<{d}*v'])
        parts.extend([f'{q}*u*v*({s}+u+v)={r}',f'{q}*u^2*({s}+2*u)≤{r}',
                      f'({q}*u*({s}+u))^2+4*{q}*u*{r}=({q}*u*({s}+u+2*v))^2'])
        out.append('∀ w u v : ℤ, '+' → '.join(parts+['False']))
    return out


def conditional(poly,cert):
    """Lean checks the implication from exactly the generated next goals."""
    prop,proof = emit(poly,'abc',cert)
    goals = remaining(cert)
    if not goals:
        return prop,proof
    claim = f'∀ a b c : ℤ, {expr(poly)} = 0 → False'
    reduction = ''.join(f'({g}) → ' for g in goals)+claim
    names = [f'side{i}' for i in range(len(goals))]
    lines = [f'have necessary : {prop} := by','  '+proof.replace('\n','\n  '),
             'refine ⟨necessary,?_⟩',f'intro {" ".join(names)} a b c eq',
             'rcases necessary a b c eq with '+'|'.join('⟨w,hw,_,cut⟩' for _ in names)]
    for name in names:
        args = 'hu huv lo hi e lower sq' if cert['band'] else 'hu huv e lower sq'
        lines += ['· obtain ⟨u,v,'+args.replace(' ',',')+'⟩ := cut',f'  exact {name} w u v hw {args}']
    return f'({prop}) ∧ ({reduction})','\n'.join(lines)
