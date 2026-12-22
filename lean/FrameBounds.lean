import ProjectionRules

namespace Adynatos.Refutation.Product
set_option maxHeartbeats 1500000

def Has (q s r : ℤ) := ∃ a b c : ℤ, a+b+c=s ∧ q*a*b*c=r

theorem flip {q s r : ℤ} (h : Has q s r) : Has q (-s) (-r) := by
  obtain ⟨a,b,c,hs,hr⟩ := h
  exact ⟨-a,-b,-c,by omega,by rw [←hr];ring⟩

/-- Only use the growth bound away from the zero fibre. -/
theorem small {q s r : ℤ} (hq : 0<q) (hr : r≠0)
    (low : r < q*(s-2)) (high : -r < q*(s-2)) (h : Has q s r) : False := by
  obtain ⟨a,b,c,hs,eq⟩ := h
  have ha : 1≤|a| := by
    have : a≠0 := by intro z; simp [z,←eq] at hr
    have := abs_pos.mpr this
    omega
  have hb : 1≤|b| := by
    have : b≠0 := by intro z; simp [z,←eq] at hr
    have := abs_pos.mpr this
    omega
  have hc : 1≤|c| := by
    have : c≠0 := by intro z; simp [z,←eq] at hr
    have := abs_pos.mpr this
    omega
  have ab : |a|+|b|≤|a| * |b|+1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have abc : s-2≤|a| * |b| * |c| := by
    have h1 : 1≤|a| * |b| := by nlinarith
    have H := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hc)
    have := le_abs_self a
    have := le_abs_self b
    have := le_abs_self c
    have h2 : s-2≤|a| * |b|+|c|-1 := by omega
    linarith
  have bad := mul_le_mul_of_nonneg_left abc hq.le
  have er : |r|=q*(|a| * |b| * |c|) := by rw [←eq,abs_mul,abs_mul,abs_mul,abs_of_pos hq];ring
  have := abs_lt.mpr (show -(q*(s-2))<r ∧ r<q*(s-2) by omega)
  omega

/-- Exact, solution-dependent restrictions on the smaller negative factor. -/
def Ordered (q s r : ℤ) := ∃ u v : ℤ, 0<u ∧ u≤v ∧
  q*u*v*(s+u+v)=r ∧ q*u^2*(s+2*u)≤r ∧
  (q*u*(s+u))^2+4*q*u*r=(q*u*(s+u+2*v))^2

private theorem ordered {a b q s r : ℤ} (hq : 0<q) (hs : 0<s)
    (ha : 0<a) (hab : a≤b) (eq : q*a*b*(s+a+b)=r) : Ordered q s r := by
  refine ⟨a,b,ha,hab,eq,?_,?_⟩
  · rw [←eq, pow_two,←mul_assoc]
    have hb : 0<b := by omega
    exact mul_le_mul (mul_le_mul_of_nonneg_left hab (by positivity))
      (by omega) (by positivity) (by positivity)
  rw [←eq]
  ring

private theorem positiveLast {a b c q s r : ℤ} (hq : 0<q) (hs : 0<s)
    (large : q*s^3<27*r) (hc : 0<c) (sum : a+b+c=s)
    (eq : q*a*b*c=r) : Ordered q s r := by
  have hr : 0<r := by have : 0<q*s^3 := by positivity
                      omega
  have hp : 0<a*b := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hq.le h) hc.le
    rw [←mul_assoc,eq] at this
    omega
  rcases mul_pos_iff.mp hp with ⟨ha,hb⟩|⟨ha,hb⟩
  · have H : 0≤4*s-3*c := by omega
    have id : 4*q*s^3-108*r = q*((s-3*c)^2*(4*s-3*c)+27*c*(a-b)^2) := by
      rw [←sum,←eq];ring
    have : 0≤q*((s-3*c)^2*(4*s-3*c)+27*c*(a-b)^2) := by positivity
    linarith
  rcases le_total (-a) (-b) with h|h
  · apply ordered hq hs (by omega : 0 < -a) h
    rw [←sum,←eq];ring
  apply ordered hq hs (by omega : 0 < -b) h
  rw [←sum,←eq];ring

theorem large {q s r : ℤ} (hq : 0<q) (hs : 0<s)
    (excess : q*s^3<27*r) (h : Has q s r) : Ordered q s r := by
  obtain ⟨a,b,c,sum,eq⟩ := h
  rcases show 0<a ∨ 0<b ∨ 0<c by omega with ha|hb|hc
  · exact positiveLast hq hs excess ha (by omega : b+c+a=s) (by rw [←eq];ring)
  · exact positiveLast hq hs excess hb (by omega : a+c+b=s) (by rw [←eq];ring)
  exact positiveLast hq hs excess hc sum eq

end Adynatos.Refutation.Product
