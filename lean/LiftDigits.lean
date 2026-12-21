import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Adynatos
set_option maxHeartbeats 3200000

/-- On the class of multiples of d every difference quotient is D modulo d.
    For a unit D we can prescribe arbitrarily many digits of f and still
    take the argument beyond any threshold. No primality assumption on d. -/
theorem liftDigits {d D inv : ℤ} {f : ℤ → ℤ}
    (hd : 1<d) (unit : d∣1-D*inv) (base : d∣f 0)
    (linear : ∀ i j : ℤ, d∣i → d∣j → ∃ h : ℤ, f j-f i=(j-i)*(D+d*h))
    (b : ℤ) (db : d∣b) (n : ℕ) (B : ℤ) :
    ∃ i : ℤ, B ≤ i ∧ i≤B+d^(n+1) ∧ d∣i ∧ d^(n+1)∣f i-b := by
  have pow (r : ℕ) : d∣d^(r+1) := dvd_pow_self _ (Nat.succ_ne_zero _)
  have improve (r : ℕ) : ∃ i : ℤ, d∣i ∧ d^(r+1)∣f i-b := by
    induction r with
    | zero => exact ⟨0,dvd_zero _,by simpa using Int.dvd_sub base db⟩
    | succ r ih =>
      obtain ⟨i,di,a,ha⟩ := ih
      let j := i-d^(r+1)*a*inv
      have dj : d∣j := Int.dvd_sub di (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow r) a) inv)
      obtain ⟨h,hh⟩ := linear i j di dj
      obtain ⟨u,hu⟩ := unit
      refine ⟨j,dj,a*(u-inv*h),?_⟩
      rw [pow_succ d (r+1)]
      have eq : j-i= -(d^(r+1)*a*inv) := by unfold j; ring
      rw [eq] at hh
      linear_combination hh + ha + d^(r+1)*a*hu
  obtain ⟨i,di,a,ha⟩ := improve n
  let l := (B-i)/d^(n+1)+1
  let j := i+d^(n+1)*l
  have dj : d∣j := dvd_add di (dvd_mul_of_dvd_left (pow n) _)
  obtain ⟨h,hh⟩ := linear i j di dj
  have dp : 0<d := by omega
  have pos : 0<d^(n+1) := by positivity
  have bounds : B≤j ∧ j≤B+d^(n+1) := by
    have eq := Int.emod_add_mul_ediv (B-i) (d^(n+1))
    have low := Int.emod_nonneg (B-i) pos.ne'
    have high := Int.emod_lt_of_pos (B-i) pos
    unfold j l
    rw [mul_add,mul_one]
    omega
  refine ⟨j,bounds.1,bounds.2,dj,a+l*(D+d*h),?_⟩
  rw [show j-i=d^(n+1)*l by unfold j; ring] at hh
  linear_combination hh+ha

/-- Arbitrarily large powers preserve every residue modulo a coprime modulus. -/
theorem largePower {d M : ℕ} (big : 1<d) (cop : d.Coprime M) (pos : 0<M) (B : ℕ) :
    ∃ n : ℕ, B<d^n ∧ (d:ℤ)^n ≡ 1 [ZMOD M] := by
  refine ⟨M.totient*(B+1),?_,?_⟩
  · have h := Nat.totient_pos.mpr pos
    have low := Nat.le_mul_of_pos_left (B+1) h
    exact lt_of_le_of_lt (by omega) (Nat.lt_pow_self big)
  · have eq := Int.natCast_modEq_iff.mpr ((Nat.ModEq.pow_totient cop).pow (B+1))
    simpa only [pow_mul,one_pow,Nat.cast_one,Nat.cast_pow] using eq

end Adynatos
