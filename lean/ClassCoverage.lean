import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds

/-! Extend a finite check on prime ideals to an unbounded class of ideals.
The character need only be additive on its specified multiplicative domain.
Exceptional prime classes may be covered by other representatives. -/

namespace Adynatos.ClassCoverage
open NumberField Ideal
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]
local notation "I₀" => (Ideal (𝓞 K))⁰

/-- Prime ideals below the Minkowski bound generate all ideal classes. -/
theorem generate (S : Submonoid (ClassGroup (𝓞 K))) {B : ℕ}
    (bound : minkowskiNormBound K < (B : ℝ) + 1)
    (small : ∀ P : I₀, (P : Ideal (𝓞 K)).IsPrime →
      absNorm (P : Ideal (𝓞 K)) ≤ B → ClassGroup.mk0 P ∈ S)
    (c : ClassGroup (𝓞 K)) : c ∈ S := by
  obtain ⟨I, hi, hn⟩ := exists_ideal_in_class_of_norm_le c
  have hb : absNorm (I : Ideal (𝓞 K)) ≤ B := by
    have h : absNorm (I : Ideal (𝓞 K)) < B+1 := by exact_mod_cast hn.trans_lt bound
    omega
  let T := (S.comap ClassGroup.mk0).map (nonZeroDivisors (Ideal (𝓞 K))).subtype
  have mem : (I : Ideal (𝓞 K)) ∈ T := by
    rw [← Ideal.prod_normalizedFactors_eq_self (nonZeroDivisors.coe_ne_zero I)]
    refine T.multiset_prod_mem _ (fun J hj => ?_)
    obtain ⟨prime, le⟩ := (Ideal.mem_normalizedFactors_iff
      (nonZeroDivisors.coe_ne_zero I)).mp hj
    have nz : J ≠ 0 := by
      intro h
      rw [h] at le
      exact nonZeroDivisors.coe_ne_zero I (eq_bot_iff.mpr le)
    let P : I₀ := ⟨J, mem_nonZeroDivisors_of_ne_zero nz⟩
    exact Submonoid.mem_map.mpr ⟨P, small P prime ((Nat.le_of_dvd
      (absNorm_pos_of_nonZeroDivisors I) (absNorm_dvd_absNorm_of_le le)).trans hb), rfl⟩
  obtain ⟨J, hj, he⟩ := Submonoid.mem_map.mp mem
  have eq : J = I := Subtype.ext he
  rw [← hi, ← eq]
  exact hj

/-- For excluded primes one can instead supply a representative of the inverse class. -/
theorem inverse {G : Type*} [Group G] [Finite G] (S : Submonoid G)
    {x : G} (hx : x⁻¹ ∈ S) : x ∈ S := by
  have nz := orderOf_pos (x⁻¹)
  have he : (x⁻¹)^(orderOf (x⁻¹)-1) = x := by
    apply mul_right_cancel (b := x⁻¹)
    rw [← pow_succ, Nat.sub_add_cancel nz, pow_orderOf_eq_one, mul_inv_cancel]
  exact he ▸ S.pow_mem hx _

/-- Even a prime outside the domain needs a witness for its class or inverse class. -/
def Covers {A : Type*} [Zero A] (D : Submonoid I₀) (χ : I₀ → A) (B : ℕ) : Prop :=
  ∀ P : I₀, (P : Ideal (𝓞 K)).IsPrime → absNorm (P : Ideal (𝓞 K)) ≤ B →
    ∃ J ∈ D, χ J = 0 ∧ (ClassGroup.mk0 J = ClassGroup.mk0 P ∨
      ClassGroup.mk0 J = (ClassGroup.mk0 P)⁻¹)

/-- Vanishing on admissible principal ideals and small class representatives
suffices. There is no assumption on the character outside the domain. -/
theorem vanish {A : Type*} [AddMonoid A] (D : Submonoid I₀) (χ : I₀ → A)
    (add : ∀ I ∈ D, ∀ J ∈ D, χ (I*J) = χ I + χ J)
    (principal : ∀ I ∈ D, ClassGroup.mk0 I = 1 → χ I = 0)
    {B : ℕ} (bound : minkowskiNormBound K < (B : ℝ) + 1)
    (small : Covers D χ B)
    (I : I₀) (good : I ∈ D) : χ I = 0 := by
  let Z : Submonoid I₀ :=
    { carrier := {J | J ∈ D ∧ χ J = 0}
      one_mem' := ⟨D.one_mem, principal _ D.one_mem (map_one _)⟩
      mul_mem' := by
        intro a b ha hb
        exact ⟨D.mul_mem ha.1 hb.1, by rw [add a ha.1 b hb.1, ha.2, hb.2, zero_add]⟩ }
  let S := Z.map ClassGroup.mk0
  have ok : (ClassGroup.mk0 I)⁻¹ ∈ S := by
    apply generate S bound
    intro P hp hP
    obtain ⟨J, dom, zero, eq|eq⟩ := small P hp hP
    · exact Submonoid.mem_map.mpr ⟨J, ⟨dom, zero⟩, eq⟩
    · exact inverse S (Submonoid.mem_map.mpr ⟨J, ⟨dom, zero⟩, eq⟩)
  obtain ⟨J, hJ, eq⟩ := Submonoid.mem_map.mp ok
  have dom : J ∈ D := hJ.1
  have zero : χ J = 0 := hJ.2
  have z := principal (I*J) (D.mul_mem good dom) (by rw [map_mul, eq, mul_inv_cancel])
  rwa [add I good J dom, zero, add_zero] at z

open scoped Real
open Module NumberField.InfinitePlace

/-- Turn integral upper bounds on field invariants into an integer cutoff.
The strict inequality avoids losing a prime at the upper endpoint. -/
theorem cutoff {n r d B : ℕ} (degree : finrank ℚ K = n) (places : nrComplexPlaces K = r)
    (disc : (discr K).natAbs ≤ d)
    (test : (400^r * n.factorial)^2 * d < ((B+1) * 314^r * n^n)^2) :
    minkowskiNormBound K < (B : ℝ) + 1 := by
  have hn : 0 < n := by
    rw [← degree]
    exact Module.finrank_pos
  have pi : 4/Real.pi ≤ (400 : ℝ)/314 := by
    apply (div_le_div_iff₀ Real.pi_pos (by norm_num)).mpr
    linarith [Real.pi_gt_d2]
  have sq : Real.sqrt |(discr K : ℝ)| ≤ Real.sqrt d := by
    apply Real.sqrt_le_sqrt
    have H := Int.ofNat_le.mpr disc
    rw [Int.natCast_natAbs] at H
    exact_mod_cast H
  unfold minkowskiNormBound
  rw [degree, places]
  have le : (4/Real.pi)^r * ((n.factorial : ℝ) / n^n * Real.sqrt |(discr K : ℝ)|)
      ≤ (400/314 : ℝ)^r * ((n.factorial : ℝ) / n^n * Real.sqrt d) :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) pi r)
      (mul_le_mul_of_nonneg_left sq (by positivity)) (by positivity) (by positivity)
  refine lt_of_le_of_lt le ?_
  rw [div_pow, div_mul_eq_mul_div (n.factorial : ℝ), div_mul_div_comm]
  apply (div_lt_iff₀ (by positivity)).mpr
  rw [← mul_assoc, ← mul_assoc]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact_mod_cast test

end Adynatos.ClassCoverage
