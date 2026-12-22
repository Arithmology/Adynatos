import FrameBounds

namespace Adynatos.Refutation.Product
set_option maxHeartbeats 1500000

def Band (q s r lo hi d : ℤ) := ∃ u v : ℤ, 0<u ∧ u≤v ∧
  d*u<hi ∧ lo<d*v ∧ q*u*v*(s+u+v)=r ∧ q*u^2*(s+2*u)≤r ∧
  (q*u*(s+u))^2+4*q*u*r=(q*u*(s+u+2*v))^2

/-- Compare the two ordered factors with a pair of rational cuts.
The endpoints may themselves depend on the unknown parameter. -/
theorem band {q s r lo hi d : ℤ} (hq : 0<q) (hs : 0<s) (hd : 0<d)
    (hl : 0≤lo) (hh : 0≤hi)
    (below : q*lo^2*(d*s+2*lo)<d^3*r)
    (above : d^3*r<q*hi^2*(d*s+2*hi))
    (h : Ordered q s r) : Band q s r lo hi d := by
  obtain ⟨u,v,hu,hv,eq,low,sq⟩ := h
  have pos : 0<v := by omega
  have expand : d^3*r=q*(d*u)*(d*v)*(d*s+d*u+d*v) := by rw [←eq];ring
  have ord : d*u≤d*v := mul_le_mul_of_nonneg_left hv hd.le
  refine ⟨u,v,hu,hv,?_,?_,eq,low,sq⟩
  · by_contra! hbad
    rw [expand] at above
    apply above.not_ge
    rw [pow_two,←mul_assoc]
    have := hbad.trans ord
    apply mul_le_mul _ (by omega : d*s+2*hi ≤ d*s+d*u+d*v) (by positivity) (by positivity)
    gcongr
  by_contra! hbad
  rw [expand] at below
  apply below.not_ge
  rw [pow_two,←mul_assoc q lo lo]
  have := ord.trans hbad
  apply mul_le_mul _ (by omega : d*s+d*u+d*v ≤ d*s+2*lo) (by positivity) (by positivity)
  gcongr

end Adynatos.Refutation.Product
