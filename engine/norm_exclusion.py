"""Find a first or second digit obstruction for a cubic norm equation."""
from math import gcd
from forced import primes


def obstruction(poly, target, limit=97):
    """No conclusion if no eligible prime contradicts the unit norm condition."""
    s,t,u = poly
    if any(type(x) is not int for x in (s,t,u,target,limit)) or limit < 0:
        raise ValueError('integer coefficients and target, nonnegative search limit required')
    common = gcd(s,t,u)
    for p in primes(limit):
        if common%p or u%(p*p)==0 or target%p==0:
            continue
        if p==3 and t%9==0 and (s+u)%9==0 and target**2%9!=1:
            return p,2
        if p%3==1 and pow(target,(p-1)//3,p)!=1:
            return p,1
    return None


def claim(poly, target, limit=97):
    row = obstruction(poly,target,limit)
    if row is None:
        return None
    p,k = row
    ns = 'Adynatos.LocalNorm.'
    coeffs = ' '.join(f'({a})' for a in poly)
    prop = f'∀ a b c d : ℤ, d ≠ 0 → {ns}form {coeffs} a b c = d^3*({target}) → False'
    args = ' '.join(f'({v} := {a//p})' for v,a in zip('stu',poly))+f' (n := {target})'
    if k==1:
        rule = f'excludeFirst (p := {p}) (m := {(p-1)//3}) {args} (Int.prime_iff_natAbs_prime.mpr (by decide +kernel))'
    else:
        rule = f'excludeSecond {args} (by decide)'
    tag = '_'.join(str(a).replace('-','m') for a in (*poly,target))
    proof = (f'intro a b c d hd eq\n  apply {ns}{rule}'+4*' (by decide +kernel)'
             +' a b c d hd\n  norm_num only [Int.reduceMul, Int.reduceNeg]\n  exact eq')
    return 'normExclusion_'+tag,prop,proof
