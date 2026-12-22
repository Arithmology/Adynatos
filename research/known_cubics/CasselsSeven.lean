import FrobeniusClass
import CubicWitness
import OrderProjection

/-! The split and inert pair at 7 defeats a naive prime-power shortcut.
The degree-nine projection still has a principal class at every prime over 7. -/
namespace Check.Other
open Adynatos.LocalNorm Adynatos.ClassCoverage Adynatos.Pure NumberField Ideal Module
open scoped nonZeroDivisors
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra L F]
local notation "I₀" => (Ideal (𝓞 F))⁰

omit [NumberField F] [Field L] [NumberField L] [Algebra L F] in
theorem lower7 (P : I₀) (prime : (P:Ideal (𝓞 F)).IsPrime)
    (mem : (7:𝓞 F) ∈ (P:Ideal (𝓞 F))) (a : 𝓞 F) (ha : a^3 = 2) :
    ∀ i : ℕ, 0 < i → i < 3 → ∃ y : 𝓞 F, y^(7^i)-y ∉ (P:Ideal (𝓞 F)) := by
  intro i pos lt
  let I := (P:Ideal (𝓞 F))
  refine ⟨a,fun h => prime.one_notMem ?_⟩
  have H := I.mul_mem_left (a^2) h
  have aux (n m : ℕ) (e : 2+n=3*m) : a^2*(a^n-a) = (2:𝓞 F)^m-2 := by
    rw [mul_sub,← pow_add,e,pow_mul,← pow_succ,ha]
  interval_cases i
  · rw [aux _ 3 (by decide)] at H
    exact (show (7:𝓞 F)-(2^3-2)=1 by norm_num) ▸ I.sub_mem mem H
  · rw [aux _ 17 (by decide)] at H
    have e : (4:𝓞 F)*(2^17-2) - 74897*7 = 1 := by norm_num
    exact e ▸ I.sub_mem (I.mul_mem_left 4 H) (I.mul_mem_left 74897 mem)

theorem liftNorm (B : CubicBasis ℚ L 0 0 6) (b : 𝓞 L) (hb : (b:L) = B.basis 1)
    (rank : finrank L F = 3) (z : T ℤ) (nz : N 6 z = 7) :
    absNorm (span {algebraMap (𝓞 L) (𝓞 F) (evaluate b z)}) = 7^3 := by
  have eq : Algebra.norm ℚ (evaluate b z:L) = 7 := by
    have h : B.vec z.a z.b z.c = (evaluate b z:L) := by
      simp [CubicBasis.vec,B.one,B.square,Algebra.smul_def,evaluate,hb]
    rw [← h,B.norm_vec]
    have hn := congrArg (Int.castRingHom ℚ) nz
    simp [N] at hn
    simp [form]
    linear_combination hn
  rw [absNorm_span_singleton]
  change Int.natAbs _ = Int.natAbs (7^3)
  congr 1
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int,← Algebra.norm_norm (S:=L)]
  change Algebra.norm ℚ (Algebra.norm L (algebraMap L F (evaluate b z:L))) = _
  rw [Algebra.norm_algebraMap,rank,map_pow,eq]
  norm_num

theorem seven (B : CubicBasis ℚ L 0 0 6) (b : 𝓞 L) (hb : (b:L) = B.basis 1)
    (rank : finrank L F = 3) (a : 𝓞 F) (ha : a^3 = 2)
    (P : I₀) (prime : (P:Ideal (𝓞 F)).IsPrime) (mem : (7:𝓞 F) ∈ (P:Ideal (𝓞 F))) :
    ClassGroup.mk0 P = 1 := by
  let J := (P:Ideal (𝓞 F))
  let f := algebraMap (𝓞 L) (𝓞 F)
  have hc : b^3 = 6 := by
    apply RingOfIntegers.ext
    simp only [map_pow,map_ofNat]
    change (b:L)^3 = 6
    rw [hb,B.rel]
    norm_num
  have prod : evaluate b ⟨-5,1,1⟩ * (evaluate b ⟨7,-2,-1⟩ * evaluate b ⟨1,1,0⟩)
      = (1-6*b+3*b^2)*7 := by
    simp [evaluate]
    linear_combination (-b^2-4*b+7)*hc
  have all := J.mul_mem_left (f (1-6*b+3*b^2)) mem
  rw [← map_ofNat f 7,← map_mul,← prod,map_mul,map_mul] at all
  have finish (z : T ℤ) (nz : N 6 z = 7) (h : f (evaluate b z) ∈ J) : ClassGroup.mk0 P = 1 :=
    byResidueSize (p:=7) (d:=3) (by decide) P prime _ h (liftNorm B b hb rank z nz)
      (lower7 P prime mem a ha)
  rcases prime.mem_or_mem all with h|h
  · exact finish ⟨-5,1,1⟩ (by decide) h
  rcases prime.mem_or_mem h with h|h
  · exact finish ⟨7,-2,-1⟩ (by decide) h
  · exact finish ⟨1,1,0⟩ (by decide) h
end Check.Other
