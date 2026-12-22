"""Generate conditional ideal-character proofs from integer bounds on field data."""
from math import factorial, isqrt

NS = 'Adynatos.ClassCoverage.'
IDEALS = '↥(nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)))'


def cutoff(n, r, d):
    """Least B for the strict rational upper bound, including equality at B."""
    if any(type(x) is not int for x in (n,r,d)) or n < 1 or not 0 <= 2*r <= n or d < 1:
        raise ValueError('expected positive degree, valid complex place count and positive discriminant bound')
    return isqrt((400**r * factorial(n))**2 * d) // (314**r * n**n)


def claim(n, r, d):
    """The character, field invariants and all required prime witnesses remain explicit."""
    b = cutoff(n,r,d)
    statement = f"""∀ (K : Type) [Field K] [NumberField K] (A : Type) [AddMonoid A]
    (D : Submonoid {IDEALS}) (χ : {IDEALS} → A),
    Module.finrank ℚ K = {n} →
    NumberField.InfinitePlace.nrComplexPlaces K = {r} →
    (NumberField.discr K).natAbs ≤ {d} →
    (∀ I ∈ D, ∀ J ∈ D, χ (I*J) = χ I + χ J) →
    (∀ I ∈ D, ClassGroup.mk0 I = 1 → χ I = 0) →
    {NS}Covers D χ {b} → ∀ I ∈ D, χ I = 0"""
    proof = f"""intro K _ _ A _ D χ degree places disc add principal small
  have bound := {NS}cutoff (B := {b}) degree places disc (by decide +kernel)
  exact {NS}vanish D χ add principal bound small"""
    return f'idealCoverage_{n}_{r}_{d}', statement, proof
