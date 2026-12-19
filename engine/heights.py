"""Search for small polynomial remainders and certify factor-size bounds."""

from fractions import Fraction
from math import comb, isqrt, lcm


def cancel(coefficients, slope, power):
    """Divide P(s) by (slope*s + x)^power in Q[x][s], then clear denominators.

    Keys are exponents of (s,x). Return f,Q,R with f*P = F^power*Q + R.
    """
    if not coefficients or any(type(i) is not int for i in [*coefficients, slope, power]):
        raise ValueError('expected an integer polynomial, slope and power')
    if slope == 0 or power < 1:
        raise ValueError('expected a nonzero slope and a positive power')
    rem = {(i, 0): Fraction(c) for i, c in enumerate(coefficients) if c}
    quotient = {}
    while rem:
        i, j = max(rem)
        if i < power:
            break
        q = rem.pop((i, j)) / slope**power
        quotient[i-power, j] = q
        for r in range(1, power+1):
            key = i-r, j+r
            rem[key] = rem.get(key, 0) - q*comb(power, r)*slope**(power-r)
            if not rem[key]:
                del rem[key]
    scale = lcm(*(v.denominator for v in quotient.values()))
    def clear(poly):
        return {key: int(scale*v) for key, v in poly.items()}
    return scale, clear(quotient), clear(rem)


def search(coefficients, slope, divisor, magnitude, minimum, common, growth, prior):
    """Inputs describe divisor*N=P(s)-K, |K|=magnitude, offset=slope*s.

    The caller must prove s≥minimum, s³≤growth*N, s≤prior*m² and the
    common divisor bound. Failure to separate zero leaves the goal open.
    """
    params = slope, divisor, magnitude, minimum, common, growth, prior
    if any(type(x) is not int or x < 1 for x in params):
        raise ValueError('expected positive integer parameters')
    f, q, rem = cancel(coefficients, slope, 2)
    d, e = rem.get((1, 2), 0), rem.get((0, 3), 0)
    if d <= 0 or e < 0 or rem.keys() - {(1, 2), (0, 3)}:
        return None
    size = f*magnitude
    n = 1 + isqrt(size//(d*minimum))
    for x in range(1, n):
        s, r = divmod(size-e*x**3, d*x*x)
        if not r and s >= minimum:
            return None
    h = d + e + (size+minimum-1)//minimum
    z = slope+1
    # Minimize the integer upper bound in the weighted square inequality.
    def cost(u, v):
        num = (u+v)*(u*common**2*h+v*z*z*prior)
        return (num+u*v-1)//(u*v), u, v
    limit, u, v = min(cost(i, j) for i in range(1, 33) for j in range(1, 33))
    bound = max(common**3, (growth*common*z)**2*limit)
    return dict(multiplier=f*divisor, quotient=[[i,j,c] for (i,j),c in q.items()],
                d=d, e=e, f=f, n=n, H=h, u=u, v=v, R=limit, C=bound)


def gap_proof(cert, magnitude):
    """Emit the variable-square step, with the input equation named eq."""
    q = ' + '.join(f'({c})*s^{i}*x^{j}' for i,j,c in cert['quotient']) or '0'
    args = ' '.join(f'({key}:={cert[key]})' for key in ('d', 'e', 'f', 'n'))
    lines = [
        'intro s N K x t hs eq sg hx xs dt dn',
        f'apply Adynatos.sparseGap (q:={q}) (M:={cert["multiplier"]}) {args}',
        f'  (K:=K) (k:={magnitude}) dt dn (by linear_combination -{cert["f"]}*eq) hs hx xs',
        '  (by rw [abs_le]; omega) (by decide) (by decide) (by decide) (by decide)',
        '  (by decide) (by decide) (by decide)',
        'intro small',
    ]
    for x in range(1, cert['n']):
        lines.append(f'by_cases h{x} : x={x}')
        lines.append(f'· rw [h{x}]; norm_num; omega')
    lines.append('omega')
    return '\n'.join(lines)
