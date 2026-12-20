import Jump
import Mathlib.Algebra.Order.Ring.Abs

namespace Adynatos.Quotient

theorem gap {x t n a : ℤ} (lo : a*t^2<n) (hi : n<a*(t+1)^2) (ht : 0≤t)
    (ha : 0<a) (hx : 0≤x) (eq : a*x^2=n) : False := by
  rcases le_or_gt x t with h|h
  · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 2) ha.le
    linarith
  · have := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by omega : 0≤t+1) (by omega : t+1≤x) 2) ha.le
    linarith

/-- Two exact, solution-dependent divisions on a binary norm equation.
    The conjugate factors witness divisibility even before a sign is chosen. -/
theorem step {a b c r s x y : ℤ}
    (unit : r^2-a*b*s^2=1) (eq : a*x^2+c=b*y^2) :
    (r*x+b*s*y)*(r*x-b*s*y)=x^2-b*c*s^2 ∧
    (r*y+a*s*x)*(r*y-a*s*x)=y^2+a*c*s^2 ∧
    a*(r*x-b*s*y)^2+c=b*(r*y-a*s*x)^2 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination x^2*unit + b*s^2*eq
  · linear_combination y^2*unit - a*s^2*eq
  · linear_combination (r^2-a*b*s^2)*eq - c*unit

theorem norm {a b c r s m : ℤ}
    (ha : 0<a) (_hb : 0<b) (hc : 0<c) (hr : 1<r) (hs : 0<s) (hm : 0<m)
    (unit : r^2-a*b*s^2=1) (bound : a*c*s^2<(r-1)*m^2)
    (small : ∀ x y : ℤ, 0≤x → 0<y → y<m → a*x^2+c=b*y^2 → False)
    (u v : ℤ) (start : a*u^2+c=b*v^2) : False := by
  have pos : 0 < |v| := by
    apply abs_pos.mpr
    intro h
    rw [h] at start
    nlinarith [mul_nonneg ha.le (sq_nonneg u)]
  apply Adynatos.descent (fun y => ∃ x : ℤ, 0≤x ∧ a*x^2+c=b*y^2)
  · exact ⟨|v|,pos,|u|,abs_nonneg _,by rwa [sq_abs,sq_abs]⟩
  rintro y hy ⟨x,hx,eq⟩
  by_cases lt : y<m
  · exact (small x y hx hy lt eq).elim
  obtain ⟨_,div,keep⟩ := step unit eq
  have rd : 0<r := by omega
  have den : 0<r*y+a*s*x := by positivity
  have less : a*c*s^2<(r-1)*y^2 := by
    apply lt_of_lt_of_le bound
    exact mul_le_mul_of_nonneg_left (by nlinarith : m^2≤y^2) (by omega)
  refine ⟨r*y-a*s*x,?_,?_,|r*x-b*s*y|,abs_nonneg _,by rwa [sq_abs]⟩
  · apply pos_of_mul_pos_right _ den.le
    rw [div]
    positivity
  · apply lt_of_mul_lt_mul_left _ den.le
    rw [div]
    linarith only [less,show 0≤a*s*x*y by positivity]

end Adynatos.Quotient
