import CubicImage
import LiftDigits
import Mathlib.Data.Int.ModEq

namespace Adynatos.CubicImage
set_option maxHeartbeats 3500000

def Has (a b k c : ℤ) (m : ℕ) :=
  ∃ x y : ℤ, y^2 ≡ (a*x^3+b*x+k)^2-4*c^2 [ZMOD m]

/-- Supply a line on which a polynomial has a simple zero after
removing a fixed factor. The parameter lifts to all powers of p. -/
theorem digits {p : ℕ} (big : 1<p) (n : ℕ) (A B C D inv : ℤ)
    (unit : (p:ℤ) ∣ 1-C*inv) (base : (p:ℤ) ∣ D) :
    ∃ z : ℤ, ((p^n:ℕ):ℤ) ∣ A*z^3+B*z^2+C*z+D := by
  let f := fun z : ℤ => A*z^3+B*z^2+C*z+D
  have hh : ∀ i j : ℤ, (p:ℤ)∣i → (p:ℤ)∣j →
      ∃ h : ℤ, f j-f i=(j-i)*(C+(p:ℤ)*h) := by
    rintro i j ⟨r,rfl⟩ ⟨s,rfl⟩
    exact ⟨A*p*(s*s+s*r+r*r)+B*(s+r),by unfold f;ring⟩
  obtain ⟨i,_,_,_,div⟩ := Adynatos.liftDigits (f:=f) (by exact_mod_cast big)
    unit (by simpa [f]) hh 0 (dvd_zero _) n 0
  rw [sub_zero] at div
  exact ⟨i,by rw [Nat.cast_pow]; exact dvd_trans (pow_dvd_pow _ (by omega)) div⟩

theorem left {a b k c : ℤ} {p : ℕ} (big : 1<p) (n : ℕ)
    (x m s q A B C D inv : ℤ) (sg : s^2=1)
    (id : ∀ z : ℤ, a*(x+m*z)^3+b*(x+m*z)+k=2*c*s+q*(A*z^3+B*z^2+C*z+D))
    (unit : (p:ℤ) ∣ 1-C*inv) (base : (p:ℤ) ∣ D) : Has a b k c (p^n) := by
  obtain ⟨z,h⟩ := digits big n A B C D inv unit base
  have e : a*(x+m*z)^3+b*(x+m*z)+k ≡ 2*c*s [ZMOD (p^n:ℕ)] := by
    rw [id]
    exact Int.modEq_iff_dvd.mpr (by rw [sub_add_cancel_left];exact dvd_neg.mpr (dvd_mul_of_dvd_right h q))
  refine ⟨x+m*z,0,?_⟩
  have t := ((e.pow 2).sub_right (4*c^2)).symm
  rwa [show (2*c*s)^2-4*c^2=(0:ℤ)^2 by rw [mul_pow,sg];ring] at t

theorem right {a b k c : ℤ} {p : ℕ} (big : 1<p) (n : ℕ)
    (x y m q B C D inv : ℤ)
    (id : ∀ z : ℤ, (y+m*z)^2-((a*x^3+b*x+k)^2-4*c^2)=q*(B*z^2+C*z+D))
    (unit : (p:ℤ) ∣ 1-C*inv) (base : (p:ℤ) ∣ D) : Has a b k c (p^n) := by
  obtain ⟨z,h⟩ := digits big n 0 B C D inv unit base
  rw [zero_mul,zero_add] at h
  exact ⟨x,y+m*z,Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by rw [id];exact dvd_mul_of_dvd_right h q))⟩

private theorem large {a b k c : ℤ} {p : ℕ} (hp : p.Prime) (big : 13<p)
    (ha : ¬ (p:ℤ)∣a) (hb : ¬ (p:ℤ)∣b) (n : ℕ) : Has a b k c (p^n) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p)≠0 := by
    have nd : ¬ p∣2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h;omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
  have h3 : (3:ZMod p)≠0 := by
    have nd : ¬ p∣3 := fun h => by have := Nat.le_of_dvd (by decide : 0<3) h;omega
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp nd
  obtain ⟨x,y,hy,eq⟩ := meets (k:=(k:ZMod p)) (c:=(c:ZMod p))
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha)
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb) h3 (by rwa [ZMod.card])
  apply right hp.one_lt n x.val y.val 1 1 1 (2*y.val)
    ((y.val:ℤ)^2-((a*x.val^3+b*x.val+k)^2-4*c^2)) ((2*y)⁻¹.val) (by intro;ring)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_zmod_val,mul_inv_cancel₀ (mul_ne_zero h2 hy),sub_self]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [ZMod.natCast_zmod_val,eq,sub_self]

private theorem crt {m n : ℕ} (co : m.Coprime n) (hm : 1<m) (hn : 1<n) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD m] ∧ z ≡ y [ZMOD n] := by
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨w,wx,wy⟩ := Nat.chineseRemainder co (x : ZMod m).val (y : ZMod n).val
  refine ⟨w,?_,?_⟩
  · rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr wx).trans (ZMod.natCast_zmod_val _)
  · rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr wy).trans (ZMod.natCast_zmod_val _)

theorem allModuli {a b k c : ℤ}
    (units : ∀ p : ℕ, p.Prime → 13<p → ¬ (p:ℤ)∣a ∧ ¬ (p:ℤ)∣b)
    (small : ∀ p : ℕ, p.Prime → p≤13 → ∀ n : ℕ, Has a b k c (p^n))
    (m : ℕ) : 0<m → Has a b k c m := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p n hp =>
    intro _
    by_cases h : 13<p
    · exact large hp h (units p hp h).1 (units p hp h).2 n
    exact small p hp (by omega) n
  | coprime m n hm hn co a₁ a₂ =>
    intro _
    obtain ⟨x,y,h⟩ := a₁ (by omega)
    obtain ⟨u,v,e⟩ := a₂ (by omega)
    obtain ⟨i,ix,iu⟩ := crt co hm hn x u
    obtain ⟨j,jy,jv⟩ := crt co hm hn y v
    refine ⟨i,j,?_⟩
    rw [Nat.cast_mul]
    exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using co)).mp
      ⟨((jy.pow 2).trans h).trans ((((((ix.pow 3).mul_left a).add
        (ix.mul_left b)).add_right k).pow 2).sub_right _).symm,
       ((jv.pow 2).trans e).trans ((((((iu.pow 3).mul_left a).add
        (iu.mul_left b)).add_right k).pow 2).sub_right _).symm⟩

end Adynatos.CubicImage
