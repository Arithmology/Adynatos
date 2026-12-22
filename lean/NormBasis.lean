import LocalNorm
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Adynatos.LocalNorm
open Module

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Cubic power basis with its defining relation. -/
structure CubicBasis (K L : Type*) [Field K] [Field L] [Algebra K L] (s t u : K) where
  basis : Basis (Fin 3) K L
  one : basis 0 = 1
  square : basis 2 = basis 1 ^ 2
  rel : basis 1 ^ 3 = algebraMap K L s * basis 2 - algebraMap K L t * basis 1 + algebraMap K L u

variable {s t u : K} (B : CubicBasis K L s t u)

noncomputable def CubicBasis.vec (a b c : K) : L :=
  a • B.basis 0 + b • B.basis 1 + c • B.basis 2

lemma CubicBasis.shift (a b c : K) :
    B.vec a b c * B.basis 1 = B.vec (u*c) (a-t*c) (b+s*c) := by
  simp only [vec, Algebra.smul_def, B.one, B.square, map_mul, map_add, map_sub]
  have e := B.rel
  rw [B.square] at e
  linear_combination (algebraMap K L c) * e

theorem CubicBasis.norm_vec (a b c : K) :
    Algebra.norm K (B.vec a b c) = form s t u a b c := by
  have two : B.vec a b c * B.basis 2 =
      B.vec (u*(b+s*c)) (u*c-t*(b+s*c)) (a-t*c+s*(b+s*c)) := by
    rw [B.square, sq, ← mul_assoc, shift, shift]
  rw [Algebra.norm_eq_matrix_det B.basis, Matrix.det_fin_three]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, two, B.shift, B.one, mul_one]
  simp [vec, Basis.repr_self, form]
  ring

section Fraction
variable {R : Type*} [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]
variable {s t u n : R}

theorem CubicBasis.clearCoordinates {s t u : K} (B : CubicBasis K L s t u) (x : L) :
    ∃ a b c d : R, d ≠ 0 ∧ B.vec (algebraMap R K a) (algebraMap R K b) (algebraMap R K c) =
      algebraMap K L (algebraMap R K d) * x := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (fun i => B.basis.repr x i)
  obtain ⟨a,ha⟩ := hd 0
  obtain ⟨b,hb⟩ := hd 1
  obtain ⟨c,hc⟩ := hd 2
  refine ⟨a, b, c, d, nonZeroDivisors.coe_ne_zero d, ?_⟩
  have e := B.basis.sum_repr x
  rw [Fin.sum_univ_three] at e
  unfold CubicBasis.vec
  rw [ha,hb,hc]
  simp only [Algebra.smul_def, map_mul]
  simp only [Algebra.smul_def] at e
  rw [mul_assoc, mul_assoc, mul_assoc, ← mul_add, ← mul_add, e]

theorem CubicBasis.norm_scaled {s t u : K} (B : CubicBasis K L s t u) (a b c d : K)
    (x : L) (vec : B.vec a b c = algebraMap K L d * x) :
    form s t u a b c = d^3 * Algebra.norm K x := by
  have rank : finrank K L = 3 := by rw [finrank_eq_card_basis B.basis, Fintype.card_fin]
  have eq := congrArg (Algebra.norm K) vec
  rw [B.norm_vec, map_mul, Algebra.norm_algebraMap, rank] at eq
  exact eq

theorem clearDenominator
    (C : CubicBasis K L (algebraMap R K s) (algebraMap R K t) (algebraMap R K u))
    (x : L) (hx : Algebra.norm K x = algebraMap R K n) :
    ∃ a b c d : R, d ≠ 0 ∧ form s t u a b c = d^3*n := by
  obtain ⟨a,b,c,d,hd,vec⟩ := C.clearCoordinates (R := R) x
  refine ⟨a,b,c,d,hd,?_⟩
  have eq := C.norm_scaled _ _ _ _ _ vec
  rw [hx] at eq
  apply IsFractionRing.injective R K
  simpa [form, map_ofNat] using eq

variable [WfDvdMonoid R] {π : R}

/-- The two tests from the cubic norm form, now for every field element.
The input norm may be integral even when the displayed coordinates are fractional. -/
theorem firstDigit
    (C : CubicBasis K L (algebraMap R K (π*s)) (algebraMap R K (π*t)) (algebraMap R K (π*u)))
    (hp : Prime π) (hu : ¬π ∣ u)
    (x : L) (hx : Algebra.norm K x = algebraMap R K n) : Shadow π n 1 := by
  obtain ⟨_, _, _, _, hd, eq⟩ := clearDenominator C x hx
  exact tame hp hu hd eq

theorem secondDigit
    (C : CubicBasis K L (algebraMap R K (π*s)) (algebraMap R K (π*t)) (algebraMap R K (π*u)))
    (hp : Prime π) (hu : ¬π ∣ u) (three : π ∣ (3:R)) (ht : π ∣ t) (hs : π ∣ s+u)
    (res : ∀ a : R, π ∣ a^3-a)
    (x : L) (hx : Algebra.norm K x = algebraMap R K n) (hn : ¬π ∣ n) :
    Shadow π n 2 := by
  obtain ⟨_, _, _, _, hd, eq⟩ := clearDenominator C x hx
  exact wild hp hu hd eq hn three ht hs res

end Fraction
end Adynatos.LocalNorm
