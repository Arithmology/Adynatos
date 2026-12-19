"""Construct one common modular witness per target. No integer solution is inferred."""
import json
from math import gcd, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def witness(k, pair, moduli, lower=0):
    if lower < 0 or any(m <= 0 for m in moduli):
        raise ValueError('Nonnegative bound and positive moduli required')
    d, e = (p[0] for p in pair)
    if gcd(d,e) != 1:
        raise ValueError('Denominators must be coprime')
    modulus = lcm(*moduli)
    u, v = modulus, 1
    while (g := gcd(u,d)) != 1:
        u, v = u//g, v*g
    if gcd(u,v) != 1 or gcd(v,e) != 1 or u*v != modulus:
        raise ArithmeticError('Bad partition')

    def lift(x, y, bound):
        a = x * pow(d,-1,u) % u
        b = y * pow(e,-1,v) % v
        residue = a + u*((b-a)*pow(u,-1,v) % v)
        return bound + 1 + (residue-bound-1) % modulus

    t = lift(pair[0][4], pair[1][4], lower)
    a = lift(pair[0][5], pair[1][5], t)
    b = lift(pair[0][6], pair[1][6], a)
    x,y,z = 3*t+b, 3*t+a, -(3*t+a+b)
    error = x**3 + y**3 + z**3 - k
    residual = 9*t**3 - k//3 - a*b*(a+b+6*t)
    if error != 3*residual or not (lower < t < a < b and lower < y < x < -z):
        raise ArithmeticError('Bad substitution')
    if residual % modulus or any(error % m or residual % m for m in moduli):
        raise ArithmeticError('Bad witness')
    return dict(t=t,a=a,b=b,x=x,y=y,z=z,exact_solution=(error==0))


if __name__ == '__main__':
    points = json.loads((ROOT/'points.json').read_text())
    mods = list(range(2,1001))
    bound = 10**17
    demo = {k:witness(int(k),p,mods,bound) for k,p in points.items()}
    print(json.dumps(dict(moduli='2 through 1000 inclusive', lower_bound=bound,
                          lcm=lcm(*mods), witnesses=demo), indent=2))
