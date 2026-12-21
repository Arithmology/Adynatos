"""Find one simultaneous square witness along an integer parametrization."""
from functools import lru_cache
from math import isqrt


@lru_cache(maxsize=16)
def tables(limit,coefficient):
    """Cover every modulus through limit, with an extra factor for division."""
    if type(limit) is not int or type(coefficient) is not int or not 1<=coefficient<=limit:
        raise ValueError('require a positive coefficient no greater than the limit')
    powers = []
    for p in range(2,limit+1):
        if any(p%v==0 for v in range(2,isqrt(p)+1)):
            continue
        m = p
        while m*p<=limit:
            m *= p
        n = coefficient
        while n%p==0:
            n //= p
            m *= p
        powers.append((m,{coefficient*w*w%m:w for w in range(m)}))
    return powers


def witness(value,coefficient,limit,allowed=lambda i,m: True):
    """Choose compatible parameter and root residues. The caller checks the lift."""
    modulus,i,w = 1,0,0
    for m,squares in tables(limit,coefficient):
        for j in range(m):
            remainder = value(j)%m
            if remainder in squares and allowed(j,m):
                inv = pow(modulus,-1,m)
                i += modulus*((j-i)*inv%m)
                w += modulus*((squares[remainder]-w)*inv%m)
                modulus *= m
                break
        else:
            return None
    if (value(i)-coefficient*w*w)%modulus:
        return None
    return i,w,modulus
