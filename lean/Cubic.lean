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

/-- The minimum reduces the nonzero cubic covariant to a finite norm check.
    When it vanishes, zeroParam gives a separate bounded square equation. -/
theorem cubeWindow {a b u w : ℤ} {L M V : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hL : a*b < 3*((L:ℤ)+1)^2)
    (hM : 4*(L:ℤ)^3 < b*((M:ℤ)+1)^2) (hV : (L:ℤ) < a*((V:ℤ)+1)^2)
    (norms : every L (fun i => every M (fun j =>
      nonsq a (4*((i:ℤ)+1)^3-b*((j:ℤ)+1)^2))) = true)
    (zeros : every (2*V+1) (fun i =>
      let v := (i:ℤ)-V
      nonsq (3*v^2) (a*(b-4*v^3))) = true)
    (eq : a*w^2+b=4*u^3) : False := by
  have hu : 0 < u := by
    by_contra! h
    nlinarith only [eq,hb,mul_nonneg ha.le (sq_nonneg w),
      mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg u)]
  obtain ⟨s,t,hp,limit,x,y,det⟩ := minimum ha hb hu eq
  have bound : Q a u w s t ≤ L := by
    by_contra! h
    nlinarith only [limit,hL,pow_le_pow_left₀ (by positivity : 0 ≤ (L:ℤ)+1)
      (show (L:ℤ)+1 ≤ Q a u w s t by omega) 2]
  by_cases zero : F a u w s t = 0
  · obtain ⟨v,hq,hb',hs⟩ := zeroParam ha eq det zero
    rw [hq] at bound
    have small : v^2 < ((V:ℤ)+1)^2 := lt_of_mul_lt_mul_left (bound.trans_lt hV) ha.le
    have range : -(V:ℤ) ≤ v ∧ v ≤ V := by constructor <;> by_contra! h <;> nlinarith
    have no := atIndex zeros (i:=(v+V).toNat) (by omega)
    simp only [Int.toNat_of_nonneg (by omega : 0≤v+(V:ℤ)),add_sub_cancel_right] at no
    apply nonsq_sound no s
    rw [hs,hb']
    ring
  have norm := covariant eq s t
  have low := mul_nonneg ha.le (sq_nonneg (W a u w s t))
  have small : (F a u w s t)^2 < ((M:ℤ)+1)^2 := by
    apply lt_of_mul_lt_mul_left _ hb.le
    nlinarith only [norm,low,hM,pow_le_pow_left₀ hp.le bound 3]
  have range : (F a u w s t).natAbs ≤ M := by
    by_contra! h
    have := pow_le_pow_left₀ (by positivity : 0 ≤ (M:ℤ)+1)
      (show (M:ℤ)+1 ≤ ↑(F a u w s t).natAbs by omega) 2
    rw [Int.natAbs_sq] at this
    omega
  have row := atIndex norms (i:=(Q a u w s t-1).toNat) (by omega)
  have no := atIndex row (i:=(F a u w s t).natAbs-1) (by omega)
  simp only [show ((Q a u w s t-1).toNat:ℤ)+1 = Q a u w s t by omega,
    show (((F a u w s t).natAbs-1:ℕ):ℤ)+1 = ↑(F a u w s t).natAbs by omega,
    Int.natAbs_sq] at no
  exact nonsq_sound no (W a u w s t) (by linarith only [norm])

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
