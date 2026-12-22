"""Exact images of integer affine maps, with Lean proofs in both directions.

Reduce M by integral elementary operations L M R = D. Diagonal divisibility
and vanishing of the remaining coordinates are sufficient because L and R
are unimodular. No Smith ordering is needed. Lean checks the original map
against the generated conditions using explicit inverse witnesses.
"""
from dataclasses import dataclass


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def subtract(row, q, pivot):
    return [x-q*y for x,y in zip(row,pivot,strict=True)]


def diagonalize(matrix):
    a = [list(row) for row in matrix]
    m,n = len(a),len(a[0])
    left,right = identity(m),identity(n)
    diag = []
    for k in range(min(m,n)):
        while True:
            pivot = min(((abs(a[i][j]),i,j) for i in range(k,m)
                         for j in range(k,n) if a[i][j]),default=None)
            if pivot is None:
                return diag,left,right
            d,i,j = pivot
            for rows in (a,left):
                rows[i],rows[k] = rows[k],rows[i]
            if a[k][j] < 0:
                a[k] = [-x for x in a[k]]
                left[k] = [-x for x in left[k]]
            for row in a+right:
                row[k],row[j] = row[j],row[k]
            for i in range(k+1,m):
                q = a[i][k]//d
                a[i] = subtract(a[i],q,a[k])
                left[i] = subtract(left[i],q,left[k])
            for j in range(k+1,n):
                q = a[k][j]//d
                for row in a+right:
                    row[j] -= q*row[k]
            # Each nonzero remainder strictly lowers the next pivot.
            if not any(a[i][k] for i in range(k+1,m)) and not any(a[k][k+1:]):
                diag.append(d)
                break
    return diag,left,right


def form(row, names, constant=0):
    terms = [str(constant)] if constant else []
    for a,x in zip(row,names,strict=True):
        if a:
            terms.append(('+' if a>0 else '-')+('' if abs(a)==1 else str(abs(a))+'*')+x)
    return ''.join(terms).lstrip('+') or '0'


@dataclass(frozen=True)
class Image:
    matrix: tuple
    offset: tuple
    conditions: tuple
    inverse: tuple
    pivots: tuple

    def accepts(self, point):
        point = tuple(point)
        if len(point)!=len(self.offset) or any(type(x) is not int for x in point):
            raise ValueError('integer coordinates required')
        for d,row,b in self.conditions:
            t = b+sum(a*x for a,x in zip(row,point,strict=True))
            if (t%d if d else t):
                return False
        return True

    def preimage(self, point):
        """One integral preimage, with free coordinates set to zero."""
        point = tuple(point)
        if not self.accepts(point):
            return None
        values = [(b+sum(a*x for a,x in zip(row,point,strict=True)))//d
                  for d,row,b in self.pivots]
        return tuple(sum(a*x for a,x in zip(row,values,strict=True)) for row in self.inverse)

    def guard(self, names):
        tests = []
        for d,row,b in self.conditions:
            t = form(row,names,b)
            tests.append(f'{d} ∣ ({t})' if d else f'{t} = 0')
        return ' ∧ '.join(tests) or 'True'

    def lean(self):
        xs = [f'x{i}' if any(col) else f'_x{i}'
              for i,col in enumerate(zip(*self.matrix,strict=True))]
        ys = [f'y{i}' for i in range(len(self.offset))]
        eqs = ' ∧ '.join(f'{y} = {form(row,xs,c)}' for y,row,c in
                         zip(ys,self.matrix,self.offset,strict=True))
        claim = (f"∀ {' '.join(ys)} : ℤ, (∃ {' '.join(xs)} : ℤ, {eqs}) ↔ "
                 +self.guard(ys))
        values = [f'({form(r,ys,b)})' if d==1 else f'(({form(r,ys,b)}) / {d})'
                  for d,r,b in self.pivots]
        solution = ', '.join(form(row,values) for row in self.inverse)
        proof = (f"intro {' '.join(ys)}\nconstructor\n"
                 f"· rintro ⟨{', '.join(xs)}, h⟩\n  "+('omega' if self.conditions else 'trivial')+
                 f"\n· intro h\n  refine ⟨{solution}, ?_⟩\n  omega")
        return claim,proof


def discover(matrix,offset):
    rows = tuple(tuple(row) for row in matrix)
    shift = tuple(offset)
    if (not rows or not rows[0] or len(rows)!=len(shift) or
            any(len(row)!=len(rows[0]) for row in rows) or
            any(type(x) is not int for row in (*rows,shift) for x in row)):
        raise ValueError('expected a nonempty integer matrix and matching offset')
    diag,left,right = diagonalize(rows)
    forms = tuple((d,tuple(r),-sum(a*b for a,b in zip(r,shift,strict=True)))
                  for d,r in zip(diag+[0]*(len(rows)-len(diag)),left,strict=True))
    return Image(rows,shift,tuple(f for f in forms if f[0]!=1),
                 tuple(tuple(r[:len(diag)]) for r in right),forms[:len(diag)])
