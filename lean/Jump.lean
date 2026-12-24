import AdynatosCatalogue

namespace Adynatos

/-- A nonempty set of positive integer heights cannot decrease everywhere. -/
theorem descent (P : ℤ → Prop) (start : ∃ h, 0<h ∧ P h)
    (step : ∀ h, 0<h → P h → ∃ j, 0<j ∧ j<h ∧ P j) : False := by
  classical
  let Q := fun n : ℕ => 0<n ∧ P n
  have hex : ∃ n, Q n := by
    obtain ⟨h,hp,ph⟩ := start
    exact ⟨h.toNat,by omega,by rwa [Int.toNat_of_nonneg hp.le]⟩
  obtain ⟨hn,pn⟩ := Nat.find_spec hex
  obtain ⟨j,hj,lt,pj⟩ := step _ (by omega) pn
  have := Nat.find_min' hex (m:=j.toNat) ⟨by omega,by rwa [Int.toNat_of_nonneg hj.le]⟩
  omega

/-- Certify a proposed descent at a root of a monic quadratic. A negative
    value at a smaller argument separates the roots. -/
theorem jump {x y b c : ℤ} (pos : 0<x) (le : y≤x)
    (root : x^2+b*x+c=0) (sep : y^2+b*y+c<0) (bd : b≤c) (nz : c≠0) :
    0 < -b-x ∧ -b-x < x ∧ (-b-x)^2+b*(-b-x)+c=0 := by
  have prod : x*(-b-x)=c := by linear_combination -root
  have small : -b-x<y := by
    by_contra! h
    linarith only [prod,sep,mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr h)]
  refine ⟨?_,by omega,by linear_combination root⟩
  have ne : -b-x≠0 := by intro h; rw [h,mul_zero] at prod; omega
  by_contra! h
  have neg := mul_le_mul_of_nonneg_left (show -b-x≤ -1 by omega) pos.le
  linarith only [prod,neg,bd,show -b-x≤ -1 by omega]

end Adynatos
