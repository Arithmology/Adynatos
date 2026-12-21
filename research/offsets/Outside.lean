import SquareSupport
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace Adynatos.Offset

/-- A fixed-sum obstruction over a prime power whose prime is absent
both from the precision L and from the residual. -/
def Outside (s q : ℤ) (L : ℕ) :=
  ∃ T p e : ℕ, 0<T ∧ 4*q-s^2=3*T ∧ p.Prime ∧ p ∣ T ∧ p^e ∣ T^2 ∧
    ¬ p ∣ L ∧ ¬ (p:ℤ) ∣ s*q ∧
    (∀ y : ℤ, ¬ y^2 ≡ (T:ℤ) [ZMOD (p:ℤ)^e]) ∧
    ∀ x y : ℤ, x+y ≡ s [ZMOD (p:ℤ)^e] → ¬ x^3+y^3 ≡ s*q [ZMOD (p:ℤ)^e]

theorem outside {s q : ℤ} {V L a : ℕ} (cover : L ∣ V^a) (small : 6 ∣ V)
    (cop : s.natAbs.Coprime q.natAbs) (large : s^2<q)
    (seeds : ∀ n : ℕ, ∃ w : ℤ, 4*q-s^2 ≡ 3*w^2 [ZMOD 4*(3*((V^(n+1):ℕ):ℤ))])
    (fail : ∀ w : ℤ, 4*q-s^2≠3*w^2) : Outside s q L := by
  obtain ⟨w,hw⟩ := seeds 0
  have dt := (hw.of_dvd (dvd_mul_of_dvd_right (dvd_mul_right (3:ℤ) _) _)).dvd_iff.mpr
    (dvd_mul_right _ _)
  obtain ⟨t,ht⟩ := dt
  have tp : 0<t := by nlinarith [sq_nonneg s]
  let T := t.natAbs
  have eq : 4*q-s^2=3*T := by rw [ht,show (T:ℤ)=t from Int.natAbs_of_nonneg tp.le]
  have no : ¬ (∀ p : ℕ, p.Prime → p ∣ T → ∀ e : ℕ, p^e ∣ T^2 →
      ∃ y : ℤ, y^2 ≡ (T:ℤ) [ZMOD (p:ℤ)^e]) := by
    intro h
    obtain ⟨y,hy⟩ := squareSupport T h
    exact fail y (by rw [eq,hy])
  push Not at no
  obtain ⟨p,hp,pt,e,pe,miss⟩ := no
  have far : ¬ p ∣ V := by
    intro pv
    obtain ⟨y,hy⟩ := seeds e
    rw [eq] at hy
    have r := Int.ModEq.mul_left_cancel' (by decide : (3:ℤ)≠0) (hy.of_mul_left 4)
    apply miss y
    have dv : p^e ∣ V^(e+1) := dvd_trans (pow_dvd_pow_of_dvd pv e) (pow_dvd_pow V (by omega))
    exact r.symm.of_dvd (by exact_mod_cast dv)
  have f6 : ¬ (p:ℤ) ∣ 6 := fun h => far (dvd_trans (by exact_mod_cast h) small)
  have f2 : ¬ (p:ℤ) ∣ 2 := fun h => f6 (dvd_trans h (by decide))
  have f3 : ¬ (p:ℤ) ∣ 3 := fun h => f6 (dvd_trans h (by decide))
  have prime := Nat.prime_iff_prime_int.mp hp
  have ft : (p:ℤ) ∣ 4*q-s^2 := by rw [eq]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr pt) _
  have both (ps : (p:ℤ) ∣ s) (pq : (p:ℤ) ∣ q) : False := by
    have d := Nat.dvd_gcd (Int.natCast_dvd.mp ps) (Int.natCast_dvd.mp pq)
    rw [cop.gcd_eq_one] at d
    exact hp.not_dvd_one d
  have fs : ¬ (p:ℤ) ∣ s := by
    intro ps
    have fq := dvd_add ft (dvd_pow ps (by decide : 2≠0))
    rw [sub_add_cancel] at fq
    rcases prime.dvd_or_dvd fq with f|f
    · exact f2 (prime.dvd_of_dvd_pow (show (p:ℤ) ∣ 2^2 by norm_num;exact f))
    exact both ps f
  have fq : ¬ (p:ℤ) ∣ q := by
    intro pq
    have ds := dvd_sub (dvd_mul_of_dvd_right pq 4) ft
    rw [sub_sub_cancel] at ds
    exact fs (prime.dvd_of_dvd_pow ds)
  refine ⟨T,p,e,by unfold T;omega,eq,hp,pt,pe,fun h => far (hp.dvd_of_dvd_pow
    (dvd_trans h cover)),fun h => (prime.dvd_or_dvd h).elim fs fq,miss,?_⟩
  intro x y sum cub
  have co : p.Coprime (3*s).natAbs := hp.coprime_iff_not_dvd.mpr
    (fun h => (prime.dvd_or_dvd (Int.natCast_dvd.mpr h)).elim f3 fs)
  have h : 3*s*(x-y)^2 ≡ 3*s*T [ZMOD (p:ℤ)^e] := by
    have sub := (cub.mul_left 4).sub (sum.pow 3)
    rw [show 4*(x^3+y^3)-(x+y)^3=3*(x+y)*(x-y)^2 by ring,
      show 4*(s*q)-s^3=3*s*T by linear_combination s*eq] at sub
    exact ((sum.symm.mul_left 3).mul_right _).trans sub
  have pp : 0<(p:ℤ) := by exact_mod_cast hp.pos
  have c := Int.ModEq.cancel_left_div_gcd (by positivity) h
  have g : Int.gcd ((p:ℤ)^e) (3*s)=1 := by
    unfold Int.gcd
    simpa [Int.natAbs_pow] using (co.pow_left e).gcd_eq_one
  apply miss (x-y)
  simpa only [g,Nat.cast_one,Int.ediv_one] using c

end Adynatos.Offset
