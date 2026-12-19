import Reduction

namespace Adynatos
set_option maxHeartbeats 2500000

/-- An inhabited relation on positive integer heights has a bottom level. -/
theorem leastHeight {α : Type} (R : ℤ → α → Prop)
    (start : ∃ h v, 0 < h ∧ R h v) :
    ∃ h v, 0 < h ∧ R h v ∧ ∀ j w, 0 < j → R j w → h ≤ j := by
  classical
  let pred (n : ℕ) := 0<n ∧ ∃ v, R n v
  obtain ⟨h,v,hp,hr⟩ := start
  have hex : ∃ n, pred n := by
    refine ⟨h.toNat,by omega,v,?_⟩
    rwa [Int.toNat_of_nonneg hp.le]
  obtain ⟨hl,w,hw⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex,w,by omega,hw,?_⟩
  intro j u hj he
  have pr : pred j.toNat := by
    refine ⟨by omega,u,?_⟩
    rwa [Int.toNat_of_nonneg hj.le]
  have := Nat.find_min' hex pr
  omega

/-- Transport along an integral rescaling of a weighted homogeneous equation. -/
theorem unscale {a b c p f z r q v : ℤ} {m n : ℕ}
    (eq : a*z^m + b*f^m = c*p^n)
    (nr : r ≠ 0) (hf : f = r^n) (hp : p=r^m*q) (hz : z=r^n*v) :
    a*v^m+b=c*q^n := by
  rw [hf,hp,hz,mul_pow,mul_pow,←pow_mul,←pow_mul,mul_comm m n] at eq
  apply Int.eq_of_mul_eq_mul_left (pow_ne_zero (n*m) nr)
  linear_combination eq

/-- If the second coordinate is nonzero, the determinant forces a height floor. -/
theorem transverse {a b u w s t : ℤ} (ha : 0<a) (hb : 0<b) (_hu : 0<u)
    (eq : a*w^2+b=4*u^3) (bd : 3*(Q a u w s t)^2 ≤ a*b)
    (nt : t≠0) : 3*a*b ≤ 16*u^2 := by
  have pos := mul_pos ha hb
  have ht := sq_pos_of_ne_zero nt
  have hh : 1 ≤ t^2 := by omega
  have det : 4*u*Q a u w s t = (2*u*s+a*w*t)^2 + a*b*t^2 := by
    unfold Q
    linear_combination -a*t^2*eq
  have h : a*b ≤ 4*u*Q a u w s t := by
    nlinarith only [det,sq_nonneg (2*u*s+a*w*t),mul_le_mul_of_nonneg_left hh pos.le]
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [mul_self_le_mul_self pos.le h,mul_le_mul_of_nonneg_left bd (sq_nonneg u)]

/-- A reduced primitive direction is forced to be the original one in this range. -/
theorem rigid {a b u w : ℤ} (ha : 0<a) (hb : 0<b) (hu : 0<u)
    (eq : a*w^2+b=4*u^3) (gap : 16*u^2 < 3*a*b)
    {s t x y : ℤ} (det : s*y-t*x=1) (bd : 3*(Q a u w s t)^2 ≤ a*b) :
    t=0 ∧ s^2=1 ∧ Q a u w s t=u ∧ (F a u w s t)^2=1 ∧ (W a u w s t)^2=w^2 := by
  have ht : t=0 := by
    by_contra ng
    exact (not_le.mpr gap) (transverse ha hb hu eq bd ng)
  subst t
  have hs : s^2=1 := by
    apply Int.eq_one_of_dvd_one (sq_nonneg s)
    have h : s ∣ 1 := ⟨y,by simpa using det.symm⟩
    simpa using pow_dvd_pow_of_dvd h 2
  have hc : s^3=s := by rw [pow_succ s 2,hs,one_mul]
  simp [Q,F,W,hs,hc,mul_pow]

end Adynatos
