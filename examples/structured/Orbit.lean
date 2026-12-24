import Sieve

namespace Adynatos

def covers (a b r : ℕ) (units : List ℕ) : Bool :=
  every a fun i =>
    if (4*i^3)%a ≠ b%a then true
    else units.any fun q => decide (q^3%(3*a)=1 ∧ (r*q^2)%a=i)

theorem lift3 {x y a : ℤ} (ha : 3 ∣ a) (h : x ≡ y [ZMOD a]) :
    x^3 ≡ y^3 [ZMOD 3*a] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  obtain ⟨z,hz⟩ := ha
  apply Int.modEq_iff_dvd.mpr
  refine ⟨k*(x^2 + a*k*x + z*a*k^2),?_⟩
  rw [show y = x+a*k by omega,hz]
  ring

theorem orbit {a b r p f : ℕ} {units : List ℕ} {u w s t : ℤ}
    (ha : 0 < (a:ℤ)) (ha3 : (3:ℤ) ∣ a)
    (h : (a:ℤ)*w^2+b=4*u^3) (hp : Q a u w s t = p)
    (hf : F a u w s t = f ∨ F a u w s t = -(f:ℤ))
    (ok : covers a b r units = true) :
    ∃ i : ℕ, i < a ∧ p%a = (r*i^2)%a ∧ f%(3*a)=i^3%(3*a) := by
  let j := (u%(a:ℤ)).toNat
  have hj : (j:ℤ) = u%(a:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ ha.ne')
  have js : j < a := by have := Int.emod_lt_of_pos u ha; omega
  have hjm : (j:ℤ) ≡ u [ZMOD a] := by rw [hj]; exact Int.mod_modEq _ _
  have ej : (4*j^3)%a = b%a := by
    have e : (4:ℤ)*j^3 ≡ b [ZMOD a] := by
      refine ((Int.ModEq.refl 4).mul (hjm.pow 3)).trans ?_
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-w^2, ?_⟩
      linear_combination h
    exact_mod_cast e.eq
  have c := atIndex ok js
  rw [ite_eq_right (not_not.mpr ej)] at c
  obtain ⟨q,_,hq⟩ := List.any_eq_true.mp c
  obtain ⟨e1,e2⟩ := of_decide_eq_true hq
  have hq1 : (q:ℤ)^3 ≡ 1 [ZMOD 3*(a:ℤ)] := by
    unfold Int.ModEq
    rw [Int.emod_eq_of_lt (by omega) (by omega : (1:ℤ)<3*a)]
    exact_mod_cast e1
  have hq2 : (r:ℤ)*q^2 ≡ u [ZMOD a] := by
    refine Int.ModEq.trans ?_ hjm
    unfold Int.ModEq
    have : (r*q^2)%a=j%a := by rw [Nat.mod_eq_of_lt js]; exact e2
    exact_mod_cast this
  have hqm : (r:ℤ)*(q*s)^2 ≡ p [ZMOD a] := by
    rw [mul_pow,←mul_assoc,←hp]
    refine (hq2.mul (Int.ModEq.refl _)).trans ?_
    apply Int.modEq_iff_dvd.mpr
    refine ⟨w*s*t+u^2*t^2, ?_⟩
    unfold Q
    ring
  have hfm : -(q*s)^3 ≡ F a u w s t [ZMOD 3*(a:ℤ)] := by
    have h1 := (hq1.mul (Int.ModEq.refl (s^3))).neg
    rw [one_mul,←mul_pow] at h1
    refine h1.trans ?_
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨z,hz⟩ := ha3
    refine ⟨u*s*t^2+z*w*t^3, ?_⟩
    unfold F
    rw [hz]
    ring
  have aux : ∃ v : ℤ, (r:ℤ)*v^2 ≡ p [ZMOD a] ∧ v^3 ≡ f [ZMOD 3*(a:ℤ)] := by
    rcases hf with he|he
    · refine ⟨-(q*s),?_,?_⟩
      · rw [neg_sq]; exact hqm
      · rw [show (-(q*s))^3 = -(q*s)^3 by ring, ←he]; exact hfm
    · rw [he] at hfm
      have hh := hfm.neg
      rw [neg_neg,neg_neg] at hh
      exact ⟨q*s,hqm,hh⟩
  obtain ⟨v,hv1,hv2⟩ := aux
  let i := (v%(a:ℤ)).toNat
  have hi : (i:ℤ)=v%(a:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ ha.ne')
  have im : (i:ℤ) ≡ v [ZMOD a] := by rw [hi]; exact Int.mod_modEq _ _
  refine ⟨i,by have := Int.emod_lt_of_pos v ha; omega,?_,?_⟩
  · have e := (((Int.ModEq.refl (r:ℤ)).mul (im.pow 2)).trans hv1).symm
    exact_mod_cast e.eq
  · have e := ((lift3 ha3 im).trans hv2).symm
    exact_mod_cast e.eq

end Adynatos
