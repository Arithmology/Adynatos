"""Reproduce the two character discoveries and independently check finite identities.

Only a sample of primes through 31 enters discovery. The two class bounds
and the passage from small prime ideals to all primes are proved separately.
"""
from fractions import Fraction
from itertools import product
from math import factorial, gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'engine'))
from norm_characters import discover, multiply
from pure_order import norm, paired_lifts


def check(ok):
    if not ok:
        raise ValueError('failed arithmetic check')


def residue(x,m):
    return tuple(i%m for i in x)


def verify_character(d,m,table):
    units = {x for x in product(range(m),repeat=3) if gcd(norm(d,*x),m)==1}
    check(table.keys()==units)
    for x,u in table.items():
        if x[1:]==(0,0):
            check(u==0)
        for y,v in table.items():
            check(table[multiply(d,m,x,y)]==(u+v)%3)


def verify_rows(d,e,h,m,n,bound,f,g):
    first,second = paired_lifts(d,e,h,bound,36)
    # Check coverage independently of the lift generator.
    support = {p for p in range(2,bound+1) if h%p and all(p%q for q in range(2,p))}
    for radicand,rows in ((d,first),(e,second)):
        expected = {(p,t) for p in support for t in range(p) if pow(t,3,p)==radicand%p}
        check(expected=={(p,t) for p,t,*_ in rows})
        for p,t,a,b,c in rows:
            check(norm(radicand,a,b,c)==p and (a+b*t+c*t*t)%p==0)
        support = {p for p,t in expected}
    count = 0
    for p,_,*x in first:
        for q,_,*y in second:
            if p==q:
                check((f[residue(x,m)]+g[residue(y,n)])%3==0)
                count += 1
    return len(first),len(second),count


def check_discovery(d,e,h,m,n,bound,left,right):
    # The formulas identify the discovered pair up to an overall sign.
    # No formulas, target equations or large tables enter the kernel search.
    options = list(discover(d,e,m,n,paired_lifts(d,e,h,31)))
    for f,g in options:
        for sign in (1,2):
            if (all((sign*v-left(*x))%3==0 for x,v in f.items()) and
                    all((sign*v-right(*x))%3==0 for x,v in g.items())):
                verify_character(d,m,f)
                verify_character(e,n,g)
                counts = verify_rows(d,e,h,m,n,bound,f,g)
                print((d,e),len(options),'candidates, checked roots and pairs',counts)
                return
    raise ValueError('no matching discovered character pair')


def plane(a,b,c):
    x,y = (a+c)%5,(b+2*c)%5
    return 0 if y==0 or (x+y)%5==0 else (1 if x==0 or x==y else 2)


def derivative(a,b,c):
    return (a+b+c)*(b-c)%3


def six(a,b,c):
    return (a*(b-c)-b*b)%3


def two(a,b,c):
    u = pow(a-b+c,-1,9)
    i,j = (b-2*c)*u%9,c*u%3
    return (i//3+((0,0,2),(2,1,2),(1,1,0))[i%3][j])%3


def times(d,x,y):
    a,b,c = x
    u,v,w = y
    return a*u+d*(b*w+c*v), a*v+b*u+d*c*w, a*w+b*v+c*u


def local_units():
    # Coordinates a^i c^j in Q(a,c), a^3=2, c^3=3. Compute the norm
    # to each cubic subfield using two different relative bases.
    def relative(x,d):
        coeff = [[0]*3 for _ in range(3)]
        for k,r in enumerate(x):
            i,j = divmod(k,3)
            if d==2:
                coeff[j][i] = r
            else:
                coeff[(i-j)%3][j] = r*Fraction(2)**((i-j)//3)
        a,b,c = coeff
        def cube(t):
            return times(d,t,times(d,t,t))
        h = 3 if d==2 else 2
        y = tuple(i+h*j+h*h*k-3*h*l for i,j,k,l in
                  zip(cube(a),cube(b),cube(c),times(d,a,times(d,b,c))))
        check(all(int(t)==t for t in y))
        return tuple(map(int,y))

    identity = (1,0,0,0,0,0,0,0,0)
    pi = (-1,0,Fraction(1,3),0,0,Fraction(1,3),0,0,0)
    current = identity
    values = []
    for _ in range(17):
        z = [0]*9
        for i,j in product(range(9),repeat=2):
            h,r = divmod(i//3+j//3,3)
            k,s = divmod(i%3+j%3,3)
            z[3*r+s] += current[i]*pi[j]*2**h*3**k
        current = z
        unit = tuple(x+y for x,y in zip(current,identity))
        a,b = relative(unit,2),relative(unit,6)
        check(norm(2,*a)==norm(6,*b) and norm(2,*a)%3)
        check((two(*a)+six(*b))%3==0)
        values.append(two(*a))
    print('Local units at 3, first character',values)


def cassels_guy():
    # Every congruence class on the original chart, with y=2+5h.
    check(all((x**3+2*z**3-4)%8 for x,z in product(range(8),repeat=2)))
    check([y for y in range(5) if (9*y**3-12)%5==0]==[2])
    pairs = set()
    for x,z,h in product(range(27),range(27),range(3)):
        y = 2+5*h
        if (5*x**3+9*y**3+10*z**3-12)%27:
            continue
        check(x%3==z%3==2)
        a = ((x+2*z)//3,(z-x)//3,(x-z)//3)
        b = (-4-3*h,4+7*h,-1-3*h)
        check(times(2,a,(1,1,0))==(x,z,0))
        check(times(6,b,(27,15,8))==(-3*y,0,1))
        pairs.add((two(*a),six(*b)))
    check(pairs=={(0,2),(2,0)})
    for d,func,unit,bounds in ((2,two,(5,4,3),(2,2,2)),(6,six,(109,60,33),(7,4,2))):
        check(norm(d,*unit)==1 and func(*unit)==0)
        for x in product(*(range(-n,n+1) for n in bounds)):
            if norm(d,*x)==1:
                check(func(*x)==0)
    local_units()


if __name__=='__main__':
    check(factorial(9)*Fraction(400,314)**4*243000/9**9 < 600)
    check(factorial(9)*Fraction(400,314)**4*157464/9**9 < 389)
    check_discovery(2,10,15,5,3,599,plane,derivative)
    check_discovery(6,2,3,3,9,388,six,two)
    cassels_guy()
