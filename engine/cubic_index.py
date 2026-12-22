"""Find changes of generator that rule out every possible cubic index prime."""
from itertools import product
from math import isqrt

from forced import primes


def discriminant(s,t,u):
    """Polynomial convention T³ - sT² + tT - u."""
    return s*s*t*t - 4*t**3 - 4*s**3*u - 27*u*u + 18*s*t*u


def transform(poly, xyz):
    """Change columns from (1,T,T²) to (1,Y,Y²) for Y = a + bT + cT²."""
    s,t,u = poly
    a,b,c = xyz
    A = a*a + 2*u*b*c + s*u*c*c
    B = 2*a*b - 2*t*b*c + (u-s*t)*c*c
    C = b*b + 2*a*c + 2*s*b*c + (s*s-t)*c*c
    D = b*C-c*B
    trace = lambda x,y,z: 3*x+s*y+(s*s-2*t)*z
    S = trace(a,b,c)
    T = (S*S-trace(A,B,C))//2
    U = (a**3+(s*b+(s*s-2*t)*c)*a*a+(t*b*b+(s*t-3*u)*b*c+(t*t-2*s*u)*c*c)*a
         +u*b**3+u*s*b*b*c+u*t*b*c*c+u*u*c**3)
    return dict(poly=(S,T,U),det=D,forward=((1,a,A),(0,b,B),(0,c,C)),
                adj=((D,A*c-a*C,a*B-A*b),(0,C,-B),(0,-c,b)))


def plan(poly, radius=2):
    """A missing change or a degenerate order is inconclusive."""
    if len(poly)!=3 or any(type(a) is not int for a in poly):
        raise ValueError('three integer coefficients required')
    if type(radius) is not int or radius < 0:
        raise ValueError('nonnegative integer radius required')
    d = abs(discriminant(*poly))
    if not d:
        return None
    pending = {p for p in primes(isqrt(d)) if d%(p*p)==0}
    steps = {}
    for size in range(1,radius+1):
        if not pending:
            break
        candidates = (v for v in product(range(-size,size+1),repeat=3)
                      if max(map(abs,v))==size and v[1:]!=(0,0))
        for v in sorted(candidates,key=lambda x:(sum(map(abs,x)),abs(x[2]),-x[1],-x[0])):
            if not pending:
                return steps
            row = transform(poly,v)
            S,T,U = row['poly']
            for p in sorted(pending):
                if row['det']%p and S%p==T%p==U%p==0 and U%(p*p):
                    steps[p] = row
                    pending.remove(p)
    return None if pending else steps


def _lin(row):
    return '('+'+'.join(f'({a})*{v}' for a,v in zip(row,'xyz'))+')'


def claim(poly, radius=2):
    """Produce the universal index test, including completeness of the prime list."""
    steps = plan(poly,radius)
    if steps is None:
        return None
    ns = 'Adynatos.LocalNorm.'
    coeffs = ' '.join(f'({a})' for a in poly)
    bound = isqrt(abs(discriminant(*poly)))
    tag = '_'.join(str(a).replace('-','m') for a in poly)
    proof = ['intro p hp he',
             f'have le := {ns}indexPrimes {bound} (by decide +kernel) he',
             f'have all : ∀ i : Fin {bound+1}, i.val.Prime → (i.val:ℤ)^2 ∣ {ns}delta {coeffs} → '
             f'i.val ∈ ({sorted(steps)} : List ℕ) := by decide +kernel',
             'have mem := all ⟨p,Nat.lt_succ_of_le le⟩ hp he',
             'simp at mem']
    if steps:
        proof += ['intro x y z hn', 'rcases mem with '+'|'.join(['rfl']*len(steps))]
    for p,row in sorted(steps.items()):
        args = ' '.join(f'({a//p})' for a in row['poly'])
        abc = ' '.join(map(_lin,row['adj']))
        proof += [f"· refine {ns}byChange hp hn {args} ({row['det']}) {abc} "
                  '(by decide) (by decide) ?_ ?_',
                  f'  · unfold {ns}form; push_cast; ring',
                  '  intro q ha hb hc']
        vals = [f'{ns}linearRecovery ha hb hc '+' '.join(f'({k})' for k in r)+' (by ring)'
                for r in row['forward']]
        proof += ['  exact ⟨'+', '.join(vals)+'⟩']
    return 'cubicIndex_'+tag,ns+'IndexTest '+coeffs,'\n  '.join(proof)
