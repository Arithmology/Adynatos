"""Propose a common prime from two pure cubic roots in a linked tower."""
from math import isqrt


def factor(d,e):
    """Use b=a*c with c³=e/d. A rational cube cannot generate a cubic basis."""
    if type(d) is not int or type(e) is not int:
        raise ValueError('integer radicands required')
    if not d or not e or e%d:
        return None
    m = e//d
    # Independence in Q*/Q*³ requires d, m, d*m and d*m² to be noncubes.
    for n in (d,m,e,e*m):
        lo,hi = 0,isqrt(abs(n))+1
        while hi-lo>1:
            mid = (lo+hi)//2
            if mid**3<=abs(n):
                lo = mid
            else:
                hi = mid
        if lo**3==abs(n):
            return None
    return m


def claim(d,e):
    m = factor(d,e)
    if m is None:
        return None
    O = 'NumberField.RingOfIntegers'
    C = 'Adynatos.LocalNorm.CubicBasis'
    prop = f"""∀ (K L F : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Field F] [NumberField F] [Algebra K F] [Algebra L F]
    (A : {C} ℚ K 0 0 (({d}:ℤ):ℚ)) (B : {C} K F 0 0 (({m}:ℤ):K))
    (a : {O} K) (b : {O} L) (c : {O} F),
    (a:K) = A.basis 1 → (c:F) = B.basis 1 →
    algebraMap ({O} L) ({O} F) b = algebraMap ({O} K) ({O} F) a * c →
    ∀ (p : ℕ) [Fact p.Prime] (t s : ZMod p),
      t^3 = (({d}:ℤ):ZMod p) → s^3 = (({e}:ℤ):ZMod p) →
      (3:ZMod p) ≠ 0 → (({d}:ℤ):ZMod p) ≠ 0 → (({m}:ℤ):ZMod p) ≠ 0 →
      ∃ φ : {O} F →+* ZMod p, (RingHom.ker φ).IsPrime ∧ Ideal.absNorm (RingHom.ker φ) = p ∧
        φ (algebraMap ({O} K) ({O} F) a) = t ∧ φ (algebraMap ({O} L) ({O} F) b) = s"""
    proof = f"""intro K L F _ _ _ _ _ _ _ _ A B a b c ha hc hb p inst t s ht hs good nd nm
  obtain ⟨φ,hφ⟩ := Adynatos.LocalNorm.commonRoot (d := {d}) (m := {m}) A B a ha c hc b hb
    ht (s := s) (by rw [show ({d}:ℤ)*({m}) = {e} by decide];exact hs) good nd nm
  exact ⟨φ,(Adynatos.degreeOne φ).1,(Adynatos.degreeOne φ).2,hφ⟩"""
    return f'commonPrime_{d}_{e}'.replace('-','m'),prop,proof
