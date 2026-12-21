"""Discover integral descent by iterating forced affine substitutions.

If an equation returns up to a nonzero factor, the distance from the
affine fixed point gives an integer height. All residues and identities
are rechecked in Lean.
"""
from itertools import product
from math import gcd, prod
import jump


def forced(poly, variables, prime, modulus):
    """Common residues modulo prime among all solutions modulo modulus."""
    terms = [(c,tuple(variables.index(v) for v in term)) for term,c in poly.items()]
    common = None
    for row in product(range(modulus),repeat=len(variables)):
        if sum(c*prod(row[i] for i in indices) for c,indices in terms) % modulus:
            continue
        if common is None:
            common = {v:x%prime for v,x in zip(variables,row)}
        else:
            for v,x in zip(variables,row):
                if v in common and common[v]!=x%prime:
                    del common[v]
            if not common:
                break
    return common or {}


def chain(poly, variables, prime, rounds=6):
    """Keep the original equation separate from its primitive transforms."""
    current = poly
    scale = {v:1 for v in variables}
    shift = {v:0 for v in variables}
    steps = []
    for _ in range(rounds):
        factor = 1
        for modulus in (prime,prime**2):
            if modulus**len(variables)>1024:
                break
            residues = forced(current,variables,prime,modulus)
            if not residues:
                continue
            subs = {v:{v:prime,'':b} for v,b in residues.items()}
            transformed = jump.substitute(current,subs)
            factor = gcd(*transformed.values())
            # A forced coordinate alone may leave the content unchanged.
            if factor>1:
                break
        if factor<=1 or len(transformed)>32:
            break
        reduced = {t:c//factor for t,c in transformed.items()}
        for v,b in residues.items():
            shift[v] += scale[v]*b
            scale[v] *= prime
        steps.append(dict(modulus=modulus,residues=residues,factor=factor,poly=reduced))
        if reduced==poly:
            return dict(prime=prime,steps=steps,scale=scale,shift=shift,closed=True)
        current = reduced
    return dict(prime=prime,steps=steps,closed=False)


def plans(trees):
    for tree in trees:
        binders = {}
        try:
            poly = jump.read_tree(tree,binders)
        except ValueError:
            continue
        if (not 2<=len(binders)<=4 or not 1<=len(poly)<=24 or
                max(map(len,poly))<3):
            continue
        content = gcd(*poly.values())
        poly = {t:c//content for t,c in poly.items()}
        variables = ''.join(binders.values())
        for prime in (2,3,5,7):
            plan = chain(poly,variables,prime)
            yield dict(method='dilation',poly=poly,variables=variables,args=list(binders),plan=plan)


def discover(trees, trace=None):
    for seed in plans(trees):
        if trace is not None:
            trace.append(seed)
        if seed['plan']['closed']:
            return seed
    return None


def expression(poly, variables, names=None):
    """Emit the same multiplication and addition order in the checker and goal."""
    def node(op, left, right):
        if names is None:
            return f'(.{op} {left} {right})'
        symbol = {'mul':'*','add':'+'}[op]
        return f'({left}{symbol}{right})'
    result = None
    for term,c in poly.items():
        value = f'(.lit ({c}))' if names is None else f'({c})'
        for v in term:
            atom = f'(.var {variables.index(v)})' if names is None else names[v]
            value = node('mul',value,atom)
        result = value if result is None else node('add',result,value)
    return result


def emit(poly, variables, plan):
    if not plan['closed']:
        raise ValueError('incomplete descent')
    scale, shift = plan['scale'],plan['shift']
    active = [v for v in variables if scale[v]>1]
    prime = plan['prime']
    def delta(v,x):
        return f'({scale[v]-1}*{x}+{shift[v]})'
    def height(names,weighted=False):
        return '+'.join(f'{scale[v]**2 if weighted else 1}*{delta(v,names[v])}^2'
                        for v in active)
    def fixed(v):
        if shift[v]==0:
            return v+'=0'
        if shift[v]==scale[v]-1:
            return v+'= -1'
        return 'False'
    args = ' '.join(variables)
    names = {v:v for v in variables}
    original = expression(poly,variables,names)
    conclusion = ' ∧ '.join(map(fixed,active))
    start = height(names)
    prop = f'∀ {args} : ℤ, {original}=0 → {conclusion}'
    lines = [f'intro {args} eq', 'by_contra denied',
             f'apply Adynatos.descent (fun h => ∃ {args} : ℤ, {original}=0 ∧ {start}=h)',
             f'· refine ⟨{start},?_,{",".join(variables)},eq,rfl⟩',
             '  by_contra! h', '  apply denied']
    for v in active:
        lines.append(f'  have pos_{v} := sq_nonneg {delta(v,v)}')
    for v in active:
        lines.append(f'  have zero_{v} := sq_eq_zero_iff.mp (show {delta(v,v)}^2=0 by omega)')
    lines.extend(['  omega', 'intro h hp candidate',
                  f'obtain ⟨{",".join(variables)},eq0,ht⟩ := candidate'])
    current = poly
    links = []
    for i, step in enumerate(plan['steps']):
        m, factor = step['modulus'], step['factor']
        xs = '['+','.join(names.values())+']'
        f = expression(current,variables)
        new = names.copy()
        changed = []
        for v,b in step['residues'].items():
            new[v] = f'{v}{i+1}'
            link = f'link{v}{i}'
            lines.extend([f'obtain ⟨{new[v]},{link}⟩ := Adynatos.Dilation.peel',
                          f'  {f} {xs} {m} {variables.index(v)} {prime} {b} {names[v]}',
                          f'  (by decide) (by decide) rfl (by simp only [List.length_cons,List.length_nil]; decide +kernel) eq{i}'])
            changed.append(link)
        current = step['poly']
        names = new
        lines.extend([f'have eq{i+1} : {expression(current,variables,names)}=0 := by',
                      f'  apply Int.eq_of_mul_eq_mul_left (show ({factor}:ℤ)≠0 by decide)',
                      f'  rw [{",".join(changed)}] at eq{i}',
                      f'  linear_combination eq{i}'])
        links.extend(changed)
    lines.extend([f'have decrease : {start}={height(names,True)} := by',
                  f'  rw [{",".join(links)}]', '  ring',
                  f'refine ⟨{height(names)},?_,?_,{",".join(names.values())},eq{len(plan["steps"])},rfl⟩'])
    for v in active:
        lines.append(f'all_goals have pos_{v} := sq_nonneg {delta(v,names[v])}')
    lines.append('all_goals omega')
    return prop,'\n'.join(lines)
