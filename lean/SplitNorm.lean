import CubeSymbol
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

namespace Adynatos.CubeSymbol
set_option maxHeartbeats 1500000

def norm (u v : ℤ) := u^2-u*v+v^2

private lemma split_or_common {u v : ℤ} {p : ℕ} [h : Fact p.Prime]
    (dv : (p:ℤ) ∣ norm u v) (good : ¬ 3 ∣ norm u v) :
    3 ∣ p-1 ∨ (p:ℤ) ∣ u ∧ (p:ℤ) ∣ v := by
  have hp := Nat.prime_iff_prime_int.mp h.out
  by_cases hv : (p:ℤ) ∣ v
  · right
    refine ⟨hp.dvd_of_dvd_pow (n:=2) ?_,hv⟩
    convert dvd_add dv (dvd_mul_of_dvd_right hv (u-v)) using 1
    unfold norm
    ring
  left
  have vn : (v : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at dv
  unfold norm at dv
  push_cast at dv
  let t := -(u:ZMod p) / v
  have r : t^2+t+1 = 0 := by
    unfold t
    field_simp
    linear_combination dv
  have e : t^3 = 1 := by linear_combination (t-1)*r
  have n : t ≠ 1 := by
    intro ht
    have d : (3:ZMod p) = 0 := by rw [ht] at r; linear_combination r
    have h3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using d)
    have ep := (Nat.prime_dvd_prime_iff_eq h.out (by decide : Nat.Prime 3)).mp h3
    subst p
    exact good (by apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp; unfold norm; push_cast; exact dv)
  have ord : orderOf t = 3 :=
    (Nat.dvd_prime (by decide : Nat.Prime 3) |>.mp (orderOf_dvd_of_pow_eq_one e)).resolve_left
      (mt orderOf_eq_one_iff.mp n)
  rw [← ord]
  exact ZMod.orderOf_dvd_card_sub_one (by intro ht; simp [ht] at e)

private lemma divide {u v a b p : ℤ} (pr : Prime p) (dv : p ∣ norm u v) (good : ¬ 3 ∣ norm u v)
    (rep : norm a b = p) (hb : 6 ∣ b) :
    ∃ x y : ℤ, norm u v = p * norm x y ∧ (3 ∣ v → 3 ∣ y) ∧ (2 ∣ y → 2 ∣ v) := by
  have side (r s : ℤ) (hr : norm r s = p) (hs : 6 ∣ s)
      (hy : p ∣ u*s+v*r-v*s) :
      ∃ x y : ℤ, norm u v = p * norm x y ∧ (3 ∣ v → 3 ∣ y) ∧ (2 ∣ y → 2 ∣ v) := by
    obtain ⟨y,ey⟩ := hy
    have hx : p ∣ u*r-v*s := by
      apply pr.dvd_of_dvd_pow (n:=2)
      refine ⟨norm u v + (u*r-v*s)*y - p*y^2, ?_⟩
      unfold norm at *
      linear_combination (u*r-v*s - (u*s+v*r-v*s) - p*y)*ey + (u^2-u*v+v^2)*hr
    obtain ⟨x,ex⟩ := hx
    have inv : v = r*y-s*x := by
      apply mul_left_cancel₀ pr.ne_zero
      unfold norm at hr
      linear_combination r*ey-s*ex-v*hr
    have n : norm u v = p * norm x y := by
      apply mul_left_cancel₀ pr.ne_zero
      unfold norm at *
      linear_combination (u*r-v*s+p*x-p*y)*ex + (u*s+v*r-v*s+p*y-(u*r-v*s))*ey - (u^2-u*v+v^2)*hr
    refine ⟨x,y,n,?_,?_⟩
    · intro d
      have hd : (3:ℤ) ∣ p*y := by
        rw [← ey]
        exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (by omega : 3 ∣ s) _) (dvd_mul_of_dvd_left d _))
          (dvd_mul_of_dvd_left d _)
      rcases (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).dvd_or_dvd hd with bad | h
      · exact False.elim (good (dvd_trans bad dv))
      · exact h
    · intro d
      rw [inv]
      exact dvd_sub (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_left (show 2 ∣ s by omega) _)
  have h : p ∣ (u*b+v*a-v*b)*(v*a-u*b) := by
    convert dvd_sub (dvd_mul_left p (v^2)) (dvd_mul_of_dvd_right dv (b^2)) using 1
    unfold norm at *
    linear_combination v^2*rep
  rcases pr.dvd_or_dvd h with h | h
  · exact side a b rep hb h
  · apply side (a-b) (-b) (by unfold norm at *; linear_combination rep) (dvd_neg.mpr hb)
    convert h using 1
    ring

/-- Detect a prime obstruction without bounding or enumerating the norm.
Split factors are removed one at a time, inert factors in pairs. -/
theorem parity (u v : ℤ) (good : ¬ 3 ∣ norm u v) (three : 3 ∣ v)
    (all : ∀ p : ℕ, p.Prime → 3 ∣ p-1 → (p:ℤ) ∣ norm u v → ∃ t : ZMod p, t^3 = 2) :
    2 ∣ v := by
  by_cases z : v = 0
  · simp [z]
  have lt : 1 < norm u v := by
    have d : 9 ≤ v^2 := by
      have h : v ≤ -3 ∨ v ≥ 3 := by omega
      rcases h with h | h <;> nlinarith
    unfold norm
    nlinarith [sq_nonneg (2*u-v)]
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show (norm u v).natAbs ≠ 1 by omega)
  have dv := Int.natCast_dvd.mpr dp
  have pr := Nat.prime_iff_prime_int.mp hp
  have big : 1 < (p:ℤ) := by exact_mod_cast hp.one_lt
  have : Fact p.Prime := ⟨hp⟩
  have next : ∃ x y k : ℤ, 1 < k ∧ norm u v = k * norm x y ∧
      3 ∣ y ∧ (2 ∣ y → 2 ∣ v) := by
    rcases split_or_common dv good with split | ⟨⟨x,ex⟩,⟨y,ey⟩⟩
    · obtain ⟨a,b,r,s⟩ := norm_of_cube split (all p hp split dv)
      obtain ⟨x,y,n,d,e⟩ := divide pr dv good (show norm a b = p from r) s
      exact ⟨x,y,p,big,n,d three,e⟩
    · refine ⟨x,y,(p:ℤ)^2,by nlinarith,?_,?_,?_⟩
      · rw [ex,ey]; unfold norm; ring
      · rw [ey] at three
        exact ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).dvd_or_dvd three).resolve_left
          fun h ↦ good (dvd_trans h dv)
      · rw [ey]; exact fun h ↦ dvd_mul_of_dvd_right h _
  obtain ⟨x,y,k,hk,e,d,t⟩ := next
  have sub : norm x y ∣ norm u v := ⟨k,by rw [e,mul_comm]⟩
  have small : norm x y < norm u v := by
    have pos : 0 < norm x y := pos_of_mul_pos_right (by rw [← e]; omega : 0 < k * norm x y) (by omega)
    nlinarith
  exact t (parity x y (fun h ↦ good (dvd_trans h sub)) d
    (fun q hq s f ↦ all q hq s (dvd_trans f sub)))
termination_by (norm u v).toNat
decreasing_by omega

/-- The nonzero constant on one side of the binomial prevents a
simultaneously vanishing numerator and denominator at a split prime. -/
theorem obstruction (u v r s c q : ℤ)
    (avoid : ∀ i : Fin ((c*r).natAbs+1), i.val.Prime → 3 ∣ i.val-1 → ¬ i.val ∣ (c*r).natAbs)
    (nz : c*r ≠ 0) (relation : norm u v * q = c*(r^3 - 2*s^3))
    (local3 : 3 * ((norm u v : ℤ) : ZMod 9) ≠ 0 ∧ 3 * (v : ZMod 9) = 0)
    (local2 : (v : ZMod 2) ≠ 0) : False := by
  have lift (x : ℤ) : 3 ∣ x ↔ 3*(x:ZMod 9)=0 := by
    have d := ZMod.intCast_zmod_eq_zero_iff_dvd (3*x) 9
    push_cast at d
    rw [d]
    omega
  apply local2
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd v 2).mpr
  apply parity u v (mt (lift _).mp local3.1) ((lift _).mpr local3.2)
  intro p hp split dv
  have : Fact p.Prime := ⟨hp⟩
  have ok : ¬ (p:ℤ) ∣ c*r := by
    rw [Int.natCast_dvd]
    intro h
    exact avoid ⟨p,Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) h)⟩ hp split h
  have rr : (r:ZMod p) ≠ 0 := fun h ↦ ok (dvd_mul_of_dvd_right
    ((ZMod.intCast_zmod_eq_zero_iff_dvd r p).mp h) c)
  have f : (p:ℤ) ∣ c*(r^3-2*s^3) := by rw [← relation]; exact dvd_mul_of_dvd_left dv q
  have d := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd f).resolve_left
    (fun h ↦ ok (dvd_mul_of_dvd_left h r))
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at d
  push_cast at d
  have sn : (s:ZMod p) ≠ 0 := by
    intro h
    simp [h,rr] at d
  refine ⟨r / (s : ZMod p),?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero _ sn)]
  exact sub_eq_zero.mp d

end Adynatos.CubeSymbol
