import LocalForms
import LiftDigits

namespace Adynatos.Offset
open LocalForms

/-- Assemble quadratic witnesses from the prime powers of a modulus. -/
theorem glue {A : ℤ} {m : ℕ} (pos : 0<m)
    (loc : ∀ p : ℕ, p.Prime → p ∣ m → ∀ e : ℕ,
      ∃ w : ℤ, A ≡ 3*w^2 [ZMOD (p:ℤ)^e]) :
    ∃ w : ℤ, A ≡ 3*w^2 [ZMOD (m:ℤ)] := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p n hp =>
    by_cases h : n=0
    · exact ⟨0,by simp [h,Int.ModEq]⟩
    rw [Nat.cast_pow]
    exact loc p hp (dvd_pow_self _ h) n
  | coprime a b ha hb co ia ib =>
    obtain ⟨x,hx⟩ := ia (by omega) fun p hp d => loc p hp (dvd_mul_of_dvd_left d _)
    obtain ⟨y,hy⟩ := ib (by omega) fun p hp d => loc p hp (dvd_mul_of_dvd_right d _)
    obtain ⟨w,_,wx,wy⟩ := combine co pos x y 0
    refine ⟨w,?_⟩
    rw [Nat.cast_mul]
    exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using co)).mp
      ⟨hx.trans ((wx.symm.pow 2).mul_left 3),hy.trans ((wy.symm.pow 2).mul_left 3)⟩

private theorem splitRoot {p : ℕ} (hp : p.Prime) (one : p ≡ 1 [MOD 3])
    (three : ¬ (p:ℤ) ∣ 3) (s : ℤ) : ∃ w : ℤ, -s^2 ≡ 3*w^2 [ZMOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G:=(ZMod p)ˣ) 3
    (by rw [ZMod.card_units];exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp one.symm)
  obtain ⟨cube,ne⟩ := orderOf_eq_prime_iff.mp hx
  let u := (x:ZMod p)
  have f : u^2+u+1=0 := by
    apply (mul_eq_zero.mp (show (u-1)*(u^2+u+1)=0 by
      have c : u^3=1 := by
        simpa [u] using congrArg (fun z : (ZMod p)ˣ => (z:ZMod p)) cube
      linear_combination c)).resolve_left
    exact fun h => ne (Units.ext (sub_eq_zero.mp h))
  have nz : (3:ZMod p)≠0 := by
    simpa using (mt (ZMod.intCast_zmod_eq_zero_iff_dvd (3:ℤ) p).mp three)
  let t := (s:ZMod p)*(2*u+1)/3
  refine ⟨t.val,?_⟩
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_neg,Int.cast_pow,Int.cast_mul,
    Int.cast_ofNat,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val]
  apply mul_left_cancel₀ nz
  rw [show 3*(3*t^2)=(t*3)^2 by ring, show t*3=(s:ZMod p)*(2*u+1) by
    unfold t;exact div_mul_cancel₀ _ nz]
  linear_combination -4*(s:ZMod p)^2*f

/-- The extra digit q = 3 at primes of s gives a unit square root 2.
At primes of q, a nontrivial cube root of unity supplies the root. -/
theorem residual {s q : ℤ} {p : ℕ} (hp : p.Prime) (away : ¬ (p:ℤ) ∣ 6)
    (one : p ≡ 1 [MOD 3]) (cop : s.natAbs.Coprime q.natAbs)
    (dvd : (p:ℤ) ∣ s*q) (extra : (p:ℤ) ∣ s → (p:ℤ) ∣ q-3) (n : ℕ) :
    ∃ w : ℤ, 4*q-s^2 ≡ 3*w^2 [ZMOD (p:ℤ)^n] := by
  let A := 4*q-s^2
  have prime := Nat.prime_iff_prime_int.mp hp
  have init : ∃ w : ℤ, A ≡ 3*w^2 [ZMOD p] ∧ ¬ (p:ℤ) ∣ w := by
    rcases prime.dvd_or_dvd dvd with ps|pq
    · refine ⟨2,Int.modEq_iff_dvd.mpr ?_,fun h => away (dvd_trans h (by decide))⟩
      rw [show 3*(2:ℤ)^2-A=s^2-4*(q-3) by unfold A;ring]
      exact dvd_sub (dvd_pow ps (by decide : 2≠0)) (dvd_mul_of_dvd_right (extra ps) _)
    obtain ⟨w,hw⟩ := splitRoot hp one (fun h => away (dvd_trans h (by decide))) s
    refine ⟨w,Int.ModEq.trans (b:= -s^2) ?_ hw,?_⟩
    · rw [Int.modEq_iff_dvd,show -s^2-A= -(4*q) by unfold A;ring]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right pq _)
    intro pw
    have ps := prime.dvd_of_dvd_pow (dvd_neg.mp (hw.dvd_iff.mpr
      (dvd_mul_of_dvd_right (dvd_pow pw (by decide : 2≠0)) _)))
    apply hp.not_dvd_one
    rw [←cop.gcd_eq_one]
    exact Nat.dvd_gcd (Int.natCast_dvd.mp ps) (Int.natCast_dvd.mp pq)
  obtain ⟨w,hw,pw⟩ := init
  have co : p.Coprime (6*w).natAbs := hp.coprime_iff_not_dvd.mpr
    (fun h => (prime.dvd_or_dvd (Int.natCast_dvd.mpr h)).elim away pw)
  have iv := (inv co).dvd
  rw [Int.natCast_natAbs] at iv
  obtain ⟨u,hu⟩ : ∃ u : ℤ, (p:ℤ) ∣ 1-6*w*u := by
    rcases abs_choice (6*w) with h|h <;> rw [h] at iv
    · exact ⟨_,by rw [mul_comm (6*w)];exact iv⟩
    exact ⟨-(p.gcdB (6*w).natAbs),by rw [mul_neg, mul_comm (6*w),←mul_neg];exact iv⟩
  let f := fun i : ℤ => 3*(w+i)^2-A
  have lin : ∀ i j : ℤ, (p:ℤ)∣i → (p:ℤ)∣j →
      ∃ b : ℤ, f j-f i=(j-i)*(6*w+p*b) := by
    rintro i j ⟨c,rfl⟩ ⟨d,rfl⟩
    exact ⟨3*(c+d),by unfold f;ring⟩
  obtain ⟨i,_,_,_,di⟩ := liftDigits (by exact_mod_cast hp.one_lt) hu
    (by simpa [f] using hw.dvd : (p:ℤ) ∣ f 0) lin 0 (dvd_zero _) n 0
  rw [sub_zero] at di
  exact ⟨w+i,Int.modEq_iff_dvd.mpr (dvd_trans (pow_dvd_pow _ (by omega : n≤n+1)) di)⟩

end Adynatos.Offset
