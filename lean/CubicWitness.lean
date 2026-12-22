import NormBasis
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Norm.Transitivity

namespace Adynatos.LocalNorm
open NumberField Ideal Polynomial
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

/-- Two cubic norm forms certify the absolute norm of an integral element.
The relative coordinates may have a common denominator d. -/
theorem towerNorm {s t u : ℚ} {S T U : K}
    (B : CubicBasis ℚ K s t u) (D : CubicBasis K F S T U)
    (x : 𝓞 F) {m : ℤ} {a b c : K} {i j k : ℚ} {d : ℕ}
    (hd : d ≠ 0) (coord : D.vec a b c = algebraMap K F (d:K) * x)
    (rel : form S T U a b c = (d:K)^3 * B.vec i j k)
    (result : form s t u i j k = m) : absNorm (span {x}) = m.natAbs := by
  have eq := D.norm_scaled _ _ _ _ _ coord
  have eq' := mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hd : (d:K) ≠ 0))
    (eq.symm.trans rel)
  rw [absNorm_span_singleton]
  congr 1
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int,← Algebra.norm_norm (S:=K),eq',B.norm_vec,result]

omit [NumberField F] [Field K] [NumberField K] [Algebra K F] in
theorem integralCubic (s t u : 𝓞 F) (x : F)
    (rel : x^3 = (s:F)*x^2 + (t:F)*x + (u:F)) : IsIntegral ℤ x := by
  have h : IsIntegral (𝓞 F) x := by
    refine ⟨X^3 - (C s * X^2 + C t * X + C u),monic_X_pow_sub ?_,?_⟩
    · compute_degree!
    · simp [rel]
  exact isIntegral_trans (A:=𝓞 F) (R:=ℤ) x h

end Adynatos.LocalNorm
