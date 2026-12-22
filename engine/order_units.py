"""Find norm-one multipliers covering all eligible residues of a cubic suborder."""
from itertools import product

from cubic_index import transform


def multiplication(poly, v):
    """Columns are v, T*v and T²*v in the source power basis."""
    s,t,u = poly
    def shift(x):
        a,b,c = x
        return u*c,a-t*c,b+s*c
    return v,shift(v),shift(shift(v))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def plan(poly, gen, radius=3, index_limit=12):
    if any(len(x)!=3 or any(type(a) is not int for a in x) for x in (poly,gen)):
        raise ValueError('expected two integer triples')
    if any(type(n) is not int or n<0 for n in (radius,index_limit)):
        raise ValueError('expected nonnegative limits')
    change = transform(poly,gen)
    s,t,d = change['poly']
    D = abs(change['det'])
    if s or t or not d or D<2 or D>index_limit:
        return None
    pending = {x for x in product(range(D),repeat=3) if transform(poly,x)['poly'][2]%D}
    rows = []
    for r in range(1,radius+1):
        for v in product(range(-r,r+1),repeat=3):
            if max(map(abs,v))!=r or transform(poly,v)['poly'][2]!=1:
                continue
            cols = multiplication(poly,v)
            sign = change['det']//D
            M = tuple(tuple(sign*dot(row,col) for col in cols) for row in change['adj'])
            hits = {x for x in pending if all(dot(row,x)%D==0 for row in M)}
            if hits:
                rows.append((v,M))
                pending -= hits
            if not pending:
                return D,d,rows
    return None


def triple(xs):
    return '⟨'+','.join(map(str,xs))+'⟩'


def claim(poly, gen, radius=3, index_limit=12):
    """The generator only proposes matrices. Lean verifies the identities and full cover."""
    result = plan(poly,gen,radius,index_limit)
    if result is None:
        return None
    D,d,rows = result
    s,t,u = poly
    A,B,C = gen
    ns = 'Adynatos.Pure.'
    coeffs = f'({s}) ({t}) ({u})'
    b = f'({ns}evaluate w {triple(gen)})'
    statement = f"""∀ (K : Type) [Field K] [NumberField K] (w : NumberField.RingOfIntegers K),
    w^3 = ({s})*w^2-({t})*w+({u}) →
    (∀ x, ∃ z, {ns}evaluate w z = x) →
    (∀ z, Algebra.norm ℤ ({ns}evaluate w z) = Adynatos.LocalNorm.form {coeffs} z.a z.b z.c) →
    (∀ z, Algebra.norm ℤ ({ns}evaluate {b} z) = {ns}N ({d}) z) →
    ∀ p : ℕ, ¬{D} ∣ p → {ns}Adjusts {b} ({d}) p"""
    ms = ','.join(triple([triple(v),triple(map(triple,M))]) for v,M in rows)
    proof = ['intro K _ _ w rel repr source target p cop',
             f'refine {ns}adjustByCover [{ms}] (by decide : {D} ≠ 0) cop repr source target ?_ (by decide +kernel)',
             'intro M hm','simp only [List.mem_cons,List.not_mem_nil,or_false] at hm',
             'rcases hm with '+'|'.join(['rfl']*len(rows))]
    for (_,j,k),M in rows:
        a,b,c = M[2]
        z = f'(({a})*x.a+({b})*x.b+({c})*x.c)'
        high = f'(({C})^2*{z}-{D}*x.c*({k}))'
        low = f'(2*({B})*({C})*{z}-{D}*(x.b*({k})+x.c*({j})))'
        proof.extend(['· refine ⟨by decide,?_⟩','  intro x',
                      f'  simp only [{ns}evaluate,{ns}Change.apply,{ns}linear]',
                      '  push_cast',f'  linear_combination ({high}*(w+({s}))+{low})*rel'])
    tag = '_'.join(str(i).replace('-','m') for i in (*poly,*gen))
    return 'adjustOrder_'+tag,statement,'\n  '.join(proof)
