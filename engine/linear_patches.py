"""Certify a limitation of fixed congruence filters by finding affine sections."""
from itertools import combinations, product
from math import gcd

from jump import expr, substitute


def sections(poly):
    for x in 'abc':
        others = [v for v in 'abc' if v!=x]
        for values in product((0,1,-1,2,-2),repeat=2):
            line = {v:({'':c} if c else {}) for v,c in zip(others,values)}
            p = substitute(poly,line)
            if set(p)!={x,''} or abs(p[x])<=1 or p['']%p[x]==0:
                continue
            line[x] = {'t':1 if p[x]>0 else -1}
            yield dict(line=[line[v] for v in 'abc'],slope=abs(p[x]),target=-p[''])


def plan(poly):
    if set(''.join(poly))!=set('abc'):
        return
    for a,b in combinations(sections(poly),2):
        if gcd(a['slope'],b['slope'])==1:
            return [a,b]


def emit(poly,cert):
    if not cert or cert!=plan(poly):
        raise ValueError('inconsistent affine sections')
    formula = expr(poly)
    result = ('∀ ms : List ℕ, (∀ m ∈ ms, 0<m) → ∀ L : ℤ, ∃ a b c : ℤ, '
              f'L<a ∧ a<b ∧ b<c ∧ ∀ m ∈ ms, {formula} ≡ 0 [ZMOD m]')
    terms = []
    for t,c in poly.items():
        term = f'(Int.ModEq.refl ({c}:ℤ))'
        for v in t:
            term = f'({term}.mul h{v})'
        terms.append(term)
    respects = terms[0]
    for term in terms[1:]:
        respects = f'({respects}.add {term})'
    a,b = cert
    args = ' '.join(f'(fun t : ℤ => {expr(f)})' for p in cert for f in p['line'])
    lines = [f'let F := fun a b c : ℤ => {formula}',
             'have stable : Adynatos.LocalForms.Respects F := by',
             '  intro m a b c x y z ha hb hc','  exact '+respects,
             'exact Adynatos.LocalForms.affinePatches stable',
             f'  (by decide : Nat.Coprime {a["slope"]} {b["slope"]})',
             f'  ({a["target"]}) ({b["target"]}) {args}',
             '  (by intro t;dsimp [F];ring) (by intro t;dsimp [F];ring)']
    return result,'\n'.join(lines)
