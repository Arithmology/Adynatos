import NormResidue
import Mathlib.Tactic.NormNum

namespace Check.Principal
open NumberField Ideal Adynatos.LocalNorm
variable {K F : Type*} [Field K] [NumberField K] [Field F] [Algebra K F]

def P (a : 𝓞 K) := 1 + 2*a - a^2
def U (a : 𝓞 K) := 1 + a^2
def V (w : 𝓞 K) := 2*w - w^2 + 2

lemma size {s t u : ℚ} (B : CubicBasis ℚ K s t u)
    {z : 𝓞 K} {x y r : ℚ} {m : ℤ}
    (h : B.vec x y r = (z : K)) (hm : form s t u x y r = m) :
    absNorm (span {z}) = m.natAbs := by
  rw [absNorm_span_singleton]
  congr 1
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, ← h, B.norm_vec, hm]

lemma aRel (B : CubicBasis ℚ K 0 0 2) (a : 𝓞 K) (ha : (a : K) = B.basis 1) : a^3 = 2 := by
  apply RingOfIntegers.ext
  simp only [map_pow, map_ofNat]
  change (a : K)^3 = 2
  rw [ha,B.rel]
  norm_num

lemma wRel (B : CubicBasis ℚ K 1 (-3) 3) (w : 𝓞 K) (hw : (w:K) = B.basis 1) :
    w^3 = w^2 + 3*w + 3 := by
  apply RingOfIntegers.ext
  simp only [map_pow,map_add,map_mul,map_ofNat]
  change (w : K)^3 = (w:K)^2+3*(w:K)+3
  rw [hw,B.rel,B.square]
  norm_num

lemma aboveFive (B : CubicBasis ℚ K 0 0 2) (a : 𝓞 K) (ha : (a : K) = B.basis 1) :
    Prime (P a) ∧ absNorm (span {P a}) = 25 ∧ ¬ P a ∣ U a ∧ P a * U a = 5 := by
  have : Infinite (𝓞 K) := Infinite.of_injective (Nat.cast : ℕ → 𝓞 K) Nat.cast_injective
  have b := aRel B a ha
  have sz : absNorm (span {P a}) = 25 := by
    refine size B (x := 1) (y := 2) (r := -1) (m := 25) ?_ (by norm_num [form])
    simp [CubicBasis.vec, B.one, B.square, Algebra.smul_def, P, ha, map_ofNat]
    ring
  have sz' : absNorm (span {U a}) = 5 := by
    refine size B (x := 1) (y := 0) (r := 1) (m := 5) ?_ (by norm_num [form])
    simp [CubicBasis.vec, B.one, B.square, Algebra.smul_def, U, ha]
  refine ⟨primeSquare (p := 5) (by decide) sz ?_, sz, ?_, ?_⟩
  · intro f
    unfold P
    simp only [map_sub,map_add,map_mul,map_one,map_ofNat,map_pow]
    exact (by decide : ∀ i : ZMod 5, 1+2*i-i^2 ≠ 0) (f a)
  · intro h
    have H := absNorm_dvd_absNorm_of_le (span_singleton_le_iff_mem _ |>.mpr
      (mem_span_singleton.mpr h))
    rw [sz, sz'] at H
    exact (by decide : ¬ (25:ℕ) ∣ 5) H
  · unfold P U
    linear_combination (2-a)*b

lemma aboveThree (B : CubicBasis ℚ K 1 (-3) 3) (w : 𝓞 K) (hw : (w : K) = B.basis 1) :
    Prime w ∧ absNorm (span {w}) = 3 ∧ ¬ w ∣ V w ^ 2 ∧ w ∣ V w + V w ^ 2 := by
  have sz : absNorm (span {w}) = 3 := by
    refine size B (x := 0) (y := 1) (r := 0) (m := 3) ?_ (by norm_num [form])
    simp [CubicBasis.vec, hw]
  have hp := prime_of_irreducible_absNorm_span (a := w)
    (by rw [sz];exact Nat.prime_iff.mp (by decide : Nat.Prime 3) |>.irreducible)
  have th : w ∣ (3:𝓞 K) := by
    have H := absNorm_mem (span ({w} : Set (𝓞 K)))
    rw [sz] at H
    exact mem_span_singleton.mp (by simpa using H)
  have add : w ∣ V w+1 := by
    obtain ⟨z,hz⟩ := th
    refine ⟨2-w+z,?_⟩
    unfold V
    linear_combination hz
  refine ⟨hp, sz, ?_, ?_⟩
  · intro bad
    exact hp.not_isUnit (isUnit_of_dvd_one ((dvd_add_right (hp.dvd_of_dvd_pow bad)).mp add))
  · simpa only [mul_add,mul_one,sq, add_comm] using dvd_mul_of_dvd_right add (V w)

theorem leftPower (B : CubicBasis ℚ K 0 0 2) (a : 𝓞 K) (ha : (a : K) = B.basis 1)
    (C : CubicBasis K F 0 0 5) {n : 𝓞 K} (hn : ¬P a ∣ n)
    (x : F) (hx : Algebra.norm K x = (n:K)) : P a ∣ n^8-1 := by
  have : Infinite (𝓞 K) := Infinite.of_injective (Nat.cast : ℕ → 𝓞 K) Nat.cast_injective
  obtain ⟨hp,sz,hu,e⟩ := aboveFive B a ha
  have D : CubicBasis K F (algebraMap (𝓞 K) K (P a * 0)) (algebraMap (𝓞 K) K (P a * 0))
      (algebraMap (𝓞 K) K (P a * U a)) := by
    rw [e,mul_zero,map_zero,map_ofNat]
    exact C
  exact tamePower D hp hu sz x hx hn

theorem rightPower (B : CubicBasis ℚ K 1 (-3) 3) (w : 𝓞 K) (hw : (w : K) = B.basis 1)
    (C : CubicBasis K F (↑(w*V w)) (↑(w*(-(w*V w^2)))) (↑(w*V w^2)))
    {n : 𝓞 K} (hn : ¬w ∣ n) (x : F) (hx : Algebra.norm K x = (n:K)) :
    w^2 ∣ n^2-1 := by
  have : Infinite (𝓞 K) := Infinite.of_injective (Nat.cast : ℕ → 𝓞 K) Nat.cast_injective
  obtain ⟨hp,sz,hu,hs⟩ := aboveThree B w hw
  exact wildPower (π := w) (s := V w) (t := -(w*V w^2)) (u := V w^2)
    C hp hu sz (dvd_neg.mpr (dvd_mul_right _ _)) hs x hx hn

end Check.Principal
