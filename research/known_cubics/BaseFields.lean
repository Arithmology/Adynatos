import FactorCover
import DiscrBound
import Units

namespace Check.Principal
open Adynatos.Pure Adynatos.LocalNorm Adynatos.ClassCoverage NumberField Ideal
variable {K : Type*} [Field K] [NumberField K]

theorem principalLeft (B : CubicBasis ℚ K 0 0 2) (a : 𝓞 K) (ha : (a:K) = B.basis 1)
    (I : Ideal (𝓞 K)) (nz : I ≠ ⊥) : I.IsPrincipal := by
  have int : IsIntegral ℤ (B.basis 1) := by rw [← ha];exact a.property
  have bound := cubicBound B int (-108) (by norm_num [delta]) (m := 2) (by decide)
  refine principalByFactors bound ?_ I nz
  intro n pos le
  interval_cases n
  · exact Factors.one K
  · have H := normLeft B a ha ⟨0,1,0⟩
    simp [evaluate,N] at H
    refine ⟨[a,a,a],?_,?_⟩
    · simp [← pow_succ',← sq,aRel B a ha]
    · simp [H];decide

theorem principalRight (B : CubicBasis ℚ K 1 (-3) 3) (w : 𝓞 K) (hw : (w:K) = B.basis 1)
    (I : Ideal (𝓞 K)) (nz : I ≠ ⊥) : I.IsPrincipal := by
  have int : IsIntegral ℤ (B.basis 1) := by rw [← hw]; exact w.property
  have bound := cubicBound B int (-300) (by norm_num [delta]) (m := 4) (by decide)
  let b := w^2-w-2
  have hw3 := wRel B w hw
  have hb : b^3 = 10 := by
    unfold b
    linear_combination (w^3-2*w^2-2*w+6)*hw3
  have two : Factors K 2 := by
    have H := normRight B w hw ⟨-2,1,0⟩
    have h : Algebra.norm ℤ (b-2) = 2 := by
      convert H using 1
      · congr 1; simp [evaluate,b]; ring
      · norm_num [N]
    refine ⟨[b-2,b-2,b-2],?_,?_⟩
    · simp only [List.prod_cons,List.prod_nil,mul_one,Nat.cast_ofNat]
      refine ⟨1-3*b^2+6*b,?_⟩
      linear_combination hb
    · simp [h];decide
  refine principalByFactors bound ?_ I nz
  intro n pos le
  interval_cases n
  · exact Factors.one K
  · exact two
  · have hw' : (Algebra.norm ℤ w).natAbs = 3 := by
      rw [← absNorm_span_singleton]
      exact (aboveThree B w hw).2.1
    have hv : (Algebra.norm ℤ (V w)).natAbs = 3 := by
      rw [← absNorm_span_singleton]
      refine size B (x:=2) (y:=2) (r:= -1) (m:=3) ?_ (by norm_num [form])
      simp [CubicBasis.vec,B.one,B.square,Algebra.smul_def,V,hw,map_ofNat]
      ring
    refine ⟨[w,w,V w],?_,?_⟩
    · simp only [List.prod_cons,List.prod_nil,mul_one,Nat.cast_ofNat]
      refine ⟨1,?_⟩
      unfold V
      linear_combination -(w-1)*hw3
    · simp [hw',hv];decide
  · exact two.mul two

end Check.Principal
