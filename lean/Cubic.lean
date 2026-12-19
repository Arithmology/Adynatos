import Gap
namespace Adynatos
set_option maxHeartbeats 3000000

/-- Eliminate a primitive zero of the cubic covariant, including at non-squarefree a. -/
theorem zeroParam {a b u w s t x y : ℤ} (ha : 0 < a) (h : a*w^2+b=4*u^3)
    (hd : s*y-t*x=1) (hf : F a u w s t = 0) :
    ∃ v : ℤ, Q a u w s t = a*v^2 ∧ b=v^2*(3*u+v) ∧ s^2=a*(u-v) := by
  have ht : t ∣ 1 := by
    refine ⟨(3*a*u*s*t+a^2*w*t^2)*y^3-x*((s*y)^2+s*y+1),?_⟩
    unfold F at hf
    linear_combination -y^3*hf - ((s*y)^2+s*y+1)*hd
  have ht2 : t^2=1 := by
    apply Int.eq_one_of_dvd_one (sq_nonneg t)
    simpa using pow_dvd_pow_of_dvd ht 2
  have hs : s^3 = a*(3*u*s+a*w*t) := by
    unfold F at hf
    rw [pow_succ t 2,ht2] at hf
    linear_combination -hf
  have dm : a ∣ s^2 := by
    apply monicRoot (c:=9*u^2) (e:=6*u*s*w*t+a*w^2*t^2) ha.ne'
    linear_combination (s^3+a*(3*u*s+a*w*t))*hs
  obtain ⟨m,hm⟩ := dm
  have hw : a*w*t=s*(m-3*u) := by
    apply Int.eq_of_mul_eq_mul_left ha.ne'
    linear_combination -hs + s*hm
  have h2 : a*w^2=m*(m-3*u)^2 := by
    apply Int.eq_of_mul_eq_mul_left ha.ne'
    linear_combination (a*w*t+s*(m-3*u))*hw - a^2*w^2*ht2 + (m-3*u)^2*hm
  refine ⟨u-m,?_,?_,?_⟩
  · unfold Q
    linear_combination s*hw + a*u^2*ht2 + (m-2*u)*hm
  · linear_combination h - h2
  · linear_combination hm

/-- A necessary height relation for a sparse square near a fourth power. -/
theorem quarticGap {d x l : ℤ} (hd : 2 ≤ d) (he : d^4-x^2=4*d*l) (hl : l ≠ 0) :
    9*d^3 ≤ 64*l^2 := by
  have pd : 0 < d := by omega
  have hx : d ∣ x^2 := by
    refine ⟨d^3-4*l,?_⟩
    linear_combination -he
  have hn : 4*d ≤ (d^2)^2 := by
    have e : 4 ≤ d^3 := by
      have hh := pow_le_pow_left₀ (show (0:ℤ) ≤ 2 by decide) hd 3
      norm_num at hh
      omega
    nlinarith only [mul_le_mul_of_nonneg_left e pd.le]
  have neq : (d^2)^2≠x^2 := by
    intro eq
    apply (mul_ne_zero (show 4*d ≠ 0 by positivity) hl)
    linear_combination eq - he
  have gp := commonGap (show 0<d^2 by positivity) pd hn (by exact dvd_pow_self _ (by decide : 2≠0)) hx neq
  rw [show (d^2)^2-x^2=4*d*l by linear_combination he] at gp
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<d^2 by positivity)
  linarith only [gp]

end Adynatos
