"""Discover a decreasing root replacement in a symmetric integer polynomial.

Monomials are sorted strings. Each letter is one factor, and k is the
parameter. The search may force a solution to reach the zero boundary.
Only the generated Lean implication certifies the result.
"""
from collections import Counter
from itertools import combinations, permutations


def add(p, q, scale=1):
    out = Counter(p)
    for term, c in q.items():
        out[term] += scale*c
    return {t:c for t,c in out.items() if c}


def substitute(poly, subs):
    out = {}
    for term, c in poly.items():
        acc = {'':c}
        for v in term:
            nxt = Counter()
            for a, b in acc.items():
                for x, y in subs.get(v, {v:1}).items():
                    nxt[''.join(sorted(a+x))] += b*y
            acc = nxt
        out = add(out, acc)
    return out


def search(poly, variables, limit=12):
    """Expand inequalities in successive gaps on the ordered positive cone."""
    if (not isinstance(variables, str) or not 2 <= len(variables) <= 4 or
            not variables.isascii() or not variables.isalpha() or not variables.islower() or
            'k' in variables or len(set(variables)) != len(variables)):
        raise ValueError('use two to four distinct lowercase variables other than k')
    if not isinstance(poly, dict) or not poly or any(
            type(c) is not int or not c or len(t)>12 or t!=''.join(sorted(t)) or
            not set(t)<=set(variables+'k') for t,c in poly.items()):
        raise ValueError('expected sorted monomials with nonzero integer coefficients')
    # Adjacent transpositions generate all permutations.
    for a,b in zip(variables, variables[1:]):
        if substitute(poly, {a:{b:1}, b:{a:1}}) != poly:
            return None
    x = variables[-1]
    if poly.get(x+x)!=1 or any(t.count(x)>=2 and t!=x+x for t in poly):
        return None
    b = {t.replace(x,''):c for t,c in poly.items() if t.count(x)==1}
    c = {t:n for t,n in poly.items() if x not in t}
    # Search for a term separating the two roots. A strictly positive
    # constant term also rules out a boundary solution.
    gaps = {}
    prev = {'':1}
    for v in variables[:-1]:
        gaps[v] = prev = add(prev, {v:1})
    for k in range(1, limit+1):
        gaps['k'] = {'':k, 'k':1}
        bound = substitute(add(c,b,-1), gaps)
        if any(v<0 for v in bound.values()):
            continue
        for y in reversed(variables[:-1]):
            test = substitute(poly, {x:{y:1}})
            sep = substitute(add({},test,-1), gaps)
            if min(sep.values(),default=0)<=0 or '' not in sep:
                continue
            const = substitute(c, gaps)
            positive = min(const.values(),default=0)>0 and '' in const
            return dict(lower=k, argument=y, linear=b, constant=c, bound=bound,
                        separation=sep, positive=const if positive else None)
    return None


def expr(poly, subs=None):
    subs = subs or {}
    return ' + '.join('*'.join([f'({c})', *(subs.get(v,v) for v in t)])
                      for t,c in poly.items()) or '0'


def emit(poly, variables, plan):
    """Generate the statement from the input polynomial, independently of the jump."""
    vs = list(variables)
    x, y = vs[-1], plan['argument']
    # Use fixed internal identifiers so even reserved or colliding input
    # names do not affect the proof.
    names = {v:f'x{i}' for i,v in enumerate(vs)}
    xs = list(names.values())
    args = ' '.join(xs)
    count = len(xs)
    total = '+'.join(xs)
    pos = ' ∧ '.join(f'0<{a}' for a in xs)
    eq = f'{expr(poly,names)}=0'
    boundary = expr(poly, {**names,x:'0'})
    goal = ('False' if plan['positive'] is not None else
            f'∃ {" ".join(xs[:-1])} : ℤ, ' + ' ∧ '.join(f'0<{a}' for a in xs[:-1]) +
            f' ∧ {boundary}=0')
    low = plan['lower']
    prop = f'∀ k {args} : ℤ, {low}≤k → {pos} → {eq} → {goal}'
    b, c = expr(plan['linear'],names), expr(plan['constant'],names)
    gaps = {v:f'({xs[i]}-{xs[i-1] if i else 1})' for i,v in enumerate(vs)}
    gaps['k'] = f'(k-{low})'
    rules = [f'0<{a}' for a in xs]+[f'{a}≤{b}' for a,b in zip(xs,xs[1:])]
    labels = [f'h{i}' for i in range(len(rules))]
    proof = [f'intro k {args} hk hp he']
    if plan['positive'] is None:
        proof.append('by_contra no')
    proof += [f'apply Adynatos.descent (fun h => ∃ {args} : ℤ, {pos} ∧ {eq} ∧ {total}=h)',
              f'· obtain ⟨{", ".join(labels[:count])}⟩ := hp',
              f'  exact ⟨{total},by omega,{",".join(xs+labels[:count])},he,rfl⟩',
              'intro height _ candidate',
              f'have step ({" ".join(xs)} : ℤ) : ' + ' → '.join(rules) +
              f' → {eq} → {total}=height → ∃ j : ℤ, 0<j ∧ j<height ∧ ' +
              f'∃ {args} : ℤ, {pos} ∧ {eq} ∧ {total}=j := by',
              f'  intro {" ".join(labels)} root sumEq']
    for i, g in enumerate(gaps.values()):
        proof.append(f'  have gap{i} : 0≤{g} := by omega')

    def signs(label, target, expansion, strict):
        value = expr(expansion,gaps)
        op = '<' if strict else '≤'
        proof.extend([f'  have {label} : 0{op}({target}) := by',
                      f'    rw [show ({target}) = {value} by ring]',
                      '    positivity' if expansion else '    exact le_rfl'])

    signs('diff', f'({c})-({b})', plan['bound'], False)
    signs('sep', f'-({names[y]}^2+({b})*{names[y]}+({c}))', plan['separation'], True)
    if plan['positive'] is not None:
        signs('strict', c, plan['positive'], True)
        proof.append(f'  have nz : ({c}) ≠ 0 := ne_of_gt strict')
    else:
        proof.extend([f'  have nz : ({c}) ≠ 0 := by',
                      '    intro z', '    apply no',
                      f'    refine ⟨{",".join(xs[:-1]+labels[:count-1])},?_⟩',
                      '    linear_combination z'])
    root = names[x]
    new = f'(-({b})-{root})'
    smaller = xs[:-1]+[new]
    proof += [f'  have quadratic : {root}^2+({b})*{root}+({c})=0 := by linear_combination root',
              f'  obtain ⟨hp2,lt,eq2⟩ := Adynatos.jump {labels[count-1]} ' +
              f'(by omega : {names[y]}≤{root}) quadratic (by linarith only [sep]) ' +
              '(by linarith only [diff]) nz',
              f'  refine ⟨{"+".join(smaller)},by omega,by omega,{",".join(smaller+labels[:count-1])},hp2,?_,rfl⟩',
              '  linear_combination eq2',
              f'obtain ⟨{",".join(xs+labels[:count])},root,sumEq⟩ := candidate']
    # Split the surviving orders as evenly as possible. Each branch has
    # only positive comparisons, including both possibilities for a tie.
    def orderings(options, indent=''):
        if len(options)==1:
            perm = options[0]
            positive = ' '.join(labels[xs.index(v)] for v in perm)
            proof.append(indent + f'exact step {" ".join(perm)} {positive}' +
                         ' (by omega)'*(count-1)+' (by linear_combination root) (by omega)')
            return
        def balance(pair):
            a,b = pair
            return abs(sum(1 if p.index(a)<p.index(b) else -1 for p in options))
        a,b = min(combinations(xs,2), key=balance)
        proof.append(indent+f'rcases le_total {a} {b} with le|le')
        for side in [True,False]:
            group = [p for p in options if (p.index(a)<p.index(b)) == side]
            first = len(proof)
            orderings(group, indent+'  ')
            proof[first] = indent+'· '+proof[first][len(indent)+2:]
    orderings(list(permutations(xs)))
    return prop, '\n'.join(proof)

def multiply(p, q):
    res = Counter()
    for a, b in p.items():
        for x, y in q.items():
            if len(a+x)>8:
                raise ValueError('degree limit')
            res[''.join(sorted(a+x))] += b*y
    if len(res)>80:
        raise ValueError('term limit')
    return {t:c for t,c in res.items() if c}


def read_tree(t, variables):
    if type(t) is int:
        return {'':t} if t else {}
    op, a, *args = t
    if op=='var':
        if a not in variables:
            if len(variables)>=5:
                raise ValueError('variable limit')
            variables[a] = 'abcde'[len(variables)]
        return {variables[a]:1}
    p = read_tree(a, variables)
    if op=='^':
        if not 0<=args[0]<=8:
            raise ValueError('exponent limit')
        acc = {'':1}
        for _ in range(args[0]):
            acc = multiply(acc,p)
        return acc
    q = read_tree(args[0], variables)
    if op=='*':
        return multiply(p,q)
    if op not in ('+', '-'):
        raise ValueError('unsupported operation')
    return add(p,q,1 if op=='+' else -1)


def discover(trees):
    """Try each binder as the fixed parameter, in both equation orientations."""
    for tree in trees:
        variables = {}
        try:
            p = read_tree(tree, variables)
        except ValueError:
            continue
        if not 3<=len(variables)<=5 or not p:
            continue
        for param, symbol in variables.items():
            args = [i for i in variables if i!=param]
            vs = ''.join(variables[i] for i in args)
            q = substitute(p, {symbol:{'k':1}})
            for poly in (q, add({},q,-1)):
                plan = search(poly,vs)
                if plan:
                    return dict(poly=poly, variables=vs, args=[param,*args], plan=plan)
    return None
