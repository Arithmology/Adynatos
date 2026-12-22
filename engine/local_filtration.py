"""Discover joint character constraints from two descriptions of a common root.

A model is (d,s,t,u) with coefficients in Z[a], a^3=d. The root satisfies
T^3=s*T^2-t*T+u. Matching norms are a necessary check only. Lean requires
both models to realize the same root in the same integer ring.
"""
from math import gcd, isqrt

from pure_order import norm


ONE = (1,0,0)
ZERO = (0,0,0)


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))


def mul(d,x,y):
    a,b,c = x
    i,j,k = y
    return (a*i+d*(b*k+c*j),a*j+b*i+d*c*k,a*k+b*j+c*i)


def shift(model,row):
    d,s,t,u = model
    a,b,c = row
    return mul(d,u,c),sub(a,mul(d,t,c)),add(b,mul(d,s,c))


def factor(model,row):
    """Norm of 1 + T^k, by the determinant of multiplication."""
    d = model[0]
    x = add(row[0],ONE),row[1],row[2]
    y = shift(model,x)
    z = shift(model,y)

    def term(i,j,k):
        return mul(d,x[i],mul(d,y[j],z[k]))

    return sub(add(add(term(0,1,2),term(1,2,0)),term(2,0,1)),
               add(add(term(0,2,1),term(2,1,0)),term(1,0,2)))


def scan(first,second,q,limit):
    """Find a prime index and the first sufficient precision, or abstain."""
    if type(q) is not int or q < 3 or q%2 == 0:
        return
    for model in (first,second):
        d,s,t,u = model
        if type(d) is not int or any(len(v)!=3 or any(type(i) is not int for i in v)
                                    for v in (s,t,u)):
            raise ValueError('expected a pure cubic order and three integer triples')
    size = abs(norm(first[0],*first[3]))
    p = gcd(size,q**9)
    if p<2 or any(p%i==0 for i in range(2,isqrt(p)+1)) or size!=abs(norm(second[0],*second[3])):
        return
    x = y = ONE,ZERO,ZERO
    pairs = []
    for k in range(1,limit+1):
        x,y = shift(first,x),shift(second,y)
        if all(v%q==0 for z in x for v in z):
            return dict(prime=p,modulus=q,depth=k,pairs=pairs)
        a,b = factor(first,x),factor(second,y)
        n = norm(first[0],*a)
        if n!=norm(second[0],*b) or n%p==0:
            return
        pairs.append((a,b))


def checks(first,second,proof):
    """Emit the relations and finite proof obligations. Recompute every row in Lean."""
    def triple(x):
        return '⟨'+','.join(map(str,x))+'⟩'

    def basis(model):
        d,s,t,u = model
        return f'⟨{d},{triple(s)},{triple(t)},{triple(u)}⟩'

    p,q,n = (proof[k] for k in ('prime','modulus','depth'))
    if scan(first,second,q,n)!=proof:
        raise ValueError('inconsistent local filtration')
    return f"""def U : ShiftData := {basis(first)}
def V : ShiftData := {basis(second)}

theorem nil : U.clears {q} {n} := by decide +kernel
theorem test : ∀ i : Fin {n}, 0 < i.val → passes U V leftChar rightChar {p} i.val :=
  by decide +kernel
"""
