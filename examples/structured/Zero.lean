import Sieve
namespace Adynatos
set_option maxHeartbeats 1500000

def checkZero (a b L V : ℕ) : Bool :=
  decide (L < a*(V+1)^2) &&
  every a (fun i => decide ((i:ℤ)^3 % a ≠ 0 ∨ i = 0)) &&
  every (2*V+1) (fun i => decide (((b:ℤ) - 4*((i:ℤ)-V)^3) % (3*(a:ℤ)) ≠ 0))

theorem zero_sound {a b L V : ℕ} {u w s t x y : ℤ}
    (ha : 0 < (a:ℤ)) (h : (a:ℤ)*w^2+b=4*u^3) (hd : s*y-t*x=1)
    (hp : Q a u w s t ≤ L) (hf : F a u w s t = 0)
    (ok : checkZero a b L V = true) : False := by
  unfold checkZero at ok
  obtain ⟨hl,ev⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bound,sq⟩ := Bool.and_eq_true_iff.mp hl
  have ht : t ∣ 1 := by
    refine ⟨(3*(a:ℤ)*u*s*t+(a:ℤ)^2*w*t^2)*y^3 -
      x*((s*y)^2+s*y+1) , ?_⟩
    unfold F at hf
    linear_combination -y^3*hf - ((s*y)^2+s*y+1)*hd
  have ht2 : t^2=1 := by
    apply Int.eq_one_of_dvd_one (sq_nonneg t)
    simpa using pow_dvd_pow_of_dvd ht 2
  have hs : (a:ℤ) ∣ s := by
    have d : (a:ℤ) ∣ s^3 := by
      refine ⟨3*u*s*t^2+(a:ℤ)*w*t^3, ?_⟩
      unfold F at hf
      linear_combination -hf
    have l := Int.emod_nonneg s ha.ne'
    have r := Int.emod_lt_of_pos s ha
    have e := atIndex sq (i := (s%(a:ℤ)).toNat) (by omega)
    rw [decide_eq_true_eq, Int.toNat_of_nonneg l] at e
    have m := (((Int.mod_modEq s (a:ℤ)).pow 3).trans (Int.modEq_zero_iff_dvd.mpr d)).eq
    rw [Int.zero_emod] at m
    apply Int.dvd_of_emod_eq_zero
    have := e.resolve_left (not_not.mpr m)
    omega
  obtain ⟨q,hq⟩ := hs
  rw [hq] at hf hp
  have hw : w*t = (a:ℤ)*q^3-3*u*q := by
    unfold F at hf
    rw [pow_succ t 2,ht2] at hf
    apply Int.eq_of_mul_eq_mul_left (show (a:ℤ)^2 ≠ 0 by positivity)
    linear_combination hf
  let v := u-(a:ℤ)*q^2
  have hQ : Q a u w ((a:ℤ)*q) t = (a:ℤ)*v^2 := by
    unfold Q v
    rw [ht2]
    linear_combination (a:ℤ)^2*q*hw
  rw [hQ] at hp
  have hw2 : w^2 = ((a:ℤ)*q^3-3*u*q)^2 := by
    rw [←hw,mul_pow,ht2,mul_one]
  have hb : (b:ℤ)-4*v^3 = 3*(a:ℤ)*(q*v)^2 := by
    unfold v
    rw [hw2] at h
    linear_combination h
  have bd : (L:ℤ) < (a:ℤ)*((V:ℤ)+1)^2 := by exact_mod_cast of_decide_eq_true bound
  have lt : v^2 < ((V:ℤ)+1)^2 := lt_of_mul_lt_mul_left (lt_of_le_of_lt hp bd) ha.le
  have vlo : -(V:ℤ) ≤ v := by
    by_contra he
    have : v ≤ -((V:ℤ)+1) := by omega
    nlinarith
  have vhi : v ≤ (V:ℤ) := by
    by_contra he
    have : (V:ℤ)+1 ≤ v := by omega
    nlinarith
  have last := atIndex ev (i := (v+V).toNat) (by omega)
  rw [decide_eq_true_eq, Int.toNat_of_nonneg (by omega : 0 ≤ v+V),
    add_sub_cancel_right,hb] at last
  exact last (Int.dvd_iff_emod_eq_zero.mp (dvd_mul_right _ _))

end Adynatos
