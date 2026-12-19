import Gap
namespace Adynatos
set_option maxHeartbeats 1500000

/-- A relaxation retaining the norm equation and its reduction bound. -/
def ReducedPoint (a b p f w : ℤ) : Prop :=
  0<a ∧ 0<b ∧ 0<p ∧ f≠0 ∧ 3*p^2≤a*b ∧ a*w^2+b*f^2=4*p^3

/-- An unbounded family of exact points of the relaxation.
    No lifting to the original variables is asserted. -/
theorem relaxedFamily (n t : ℤ) (hn : 4 ≤ n) (ht : 1 ≤ t) :
    let d := n*t^2
    t ≤ d ∧ ReducedPoint (3*d) (d^3-4*(3*n)) (d*t^2) (2*t^3) (4*t^2) := by
  dsimp only [ReducedPoint]
  have np : 0<n := by omega
  have tp : 0<t := by omega
  have lt : t ≤ n*t^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg t),
      mul_le_mul_of_nonneg_left ht tp.le,tp]
  have low : 12 ≤ (n^2-1)*t^6 := by
    have hu := pow_le_pow_left₀ (show (0:ℤ) ≤ 1 by decide) ht 6
    have hq : 12 ≤ n^2-1 := by nlinarith
    norm_num at hu
    nlinarith only [hq,mul_le_mul_of_nonneg_left hu (by omega : 0≤n^2-1)]
  have l : (n*t^2)*t^4 ≤ (n*t^2)^3-4*(3*n) := by
    nlinarith only [mul_le_mul_of_nonneg_left low np.le]
  refine ⟨lt,by positivity,lt_of_lt_of_le (by positivity) l,by positivity,by positivity,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left l (by positivity : 0≤n*t^2)]
  · ring

/-- A coupled condition that is lost on passing to the norm equation. -/
theorem linked {d u w s t : ℤ} :
    Q (3*d) u w s t ≡ u*s^2 [ZMOD 3*d] ∧
    F (3*d) u w s t ≡ -s^3 [ZMOD 9*d] := by
  constructor
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-(w*s*t+u^2*t^2),?_⟩
    unfold Q
    ring
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨-(u*s*t^2+d*w*t^3),?_⟩
    unfold F
    ring

/-- This separation works at every multiple of t², independently of the size of t. -/
theorem noLift {n j u w s t k : ℤ} (test : direct 0 (-k) 1 3 9 = true)
    (div : n*j^2 ∣ u^3+k) : F (3*(n*j^2)) u w s t ≠ 2*j^3 := by
  intro eq
  have fm : -s^3 ≡ 2*j^3 [ZMOD 9] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨n*j^2*(u*s*t^2+n*j^2*w*t^3),?_⟩
    unfold F at eq
    linear_combination -eq
  have tab : every 9 (fun a => every 9 (fun b =>
      decide (-((a:ℤ)^3) % 9 ≠ (2*(b:ℤ)^3) % 9 ∨ (b:ℤ) % 3 = 0))) = true := by
    decide +kernel
  have h1 := atIndex tab (i:=(s%9).toNat) (by omega)
  have h2 := atIndex h1 (i:=(j%9).toNat) (by omega)
  rw [decide_eq_true_eq,Int.toNat_of_nonneg (by omega : 0 ≤ s%9),
    Int.toNat_of_nonneg (by omega : 0 ≤ j%9)] at h2
  have lhs := ((Int.mod_modEq s 9).pow 3).neg
  have rhs := (Int.ModEq.refl 2).mul ((Int.mod_modEq j 9).pow 3)
  have hj := h2.resolve_left (not_not.mpr ((lhs.trans fm).trans rhs.symm).eq)
  obtain ⟨q,hq⟩ : (3:ℤ) ∣ j := by omega
  obtain ⟨r,hr⟩ := div
  have ev : -k ≡ u^3 [ZMOD 9] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨n*q^2*r,?_⟩
    rw [hq] at hr
    linear_combination hr
  have h3 := atIndex test (i:=(u%9).toNat) (by omega)
  have h4 := atIndex h3 (i:=0) (by decide)
  rw [decide_eq_true_eq,Int.toNat_of_nonneg (by omega : 0 ≤ u%9)] at h4
  simp only [zero_mul,zero_add,one_mul] at h4
  exact h4 (ev.trans ((Int.mod_modEq u 9).pow 3).symm).eq

end Adynatos
