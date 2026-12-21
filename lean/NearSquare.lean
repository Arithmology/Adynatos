import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Adynatos
set_option maxHeartbeats 3200000

/-- A nonzero perturbation of a square has to reach the next integer square. -/
theorem squareDistance {p y : ℤ} (pos : 0 < p) (ne : y^2 ≠ p^2) :
    2*p-1 ≤ |y^2-p^2| := by
  have far : y≤ -p-1 ∨ y≥p+1 ∨ (-p+1≤y ∧ y≤p-1) := by
    have left : y ≠ -p := by intro h; rw [h] at ne; simp at ne
    have right : y ≠ p := fun h => ne (by rw [h])
    omega
  rcases far with l | r | ⟨l,r⟩
  · have := mul_nonneg (show 0≤ -p-1-y by omega) (show 0≤p+1-y by omega)
    nlinarith [le_abs_self (y^2-p^2)]
  · have := mul_nonneg (show 0≤y-p-1 by omega) (show 0≤y+p+1 by omega)
    nlinarith [le_abs_self (y^2-p^2)]
  · have := mul_nonneg (show 0≤y+p-1 by omega) (show 0≤p-1-y by omega)
    nlinarith [neg_le_abs (y^2-p^2)]

/-- Forgetting the lower-order terms gives the rational approximation 2y ≈ p.
    The residual is checked exactly, including the zero case. -/
theorem nearSquare {a x y c : ℤ} (ha : 0<a) (eq : a*y^2=x^3+c)
    (t : ℤ) (ht : 4≤t) (height : 4*|c|<a*t^2) (near : 4*(x-a*t^2)^2<a*t) :
    x=a*t^2 ∧ c=0 := by
  let r := x-a*t^2
  let p := t*(2*a*t^2+3*r)
  let e := r^2*(3*a*t^2+4*r)+4*c
  have id : a*((2*y)^2-p^2)=e := by
    unfold e p r
    linear_combination 4*eq
  change 4*r^2<a*t at near
  have ht' : 0<t := by omega
  have atp : 0<a*t := by positivity
  have mag : 4*(a*t)≤a*t^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ht atp.le]
  have low : 2*a*t^2≤3*a*t^2+4*r := by
    nlinarith only [sq_nonneg (2*r+1),mag,near,atp]
  have hi : 3*a*t^2+4*r≤4*a*t^2 := by
    nlinarith only [sq_nonneg (2*r-1),mag,near,atp]
  have lp : a*t^2*t ≤ p := by
    unfold p
    have aux : a*t^2≤2*a*t^2+3*r := by linarith only [low,mag,atp]
    nlinarith only [mul_le_mul_of_nonneg_right aux ht'.le]
  have pp : 0<p := lt_of_lt_of_le (by positivity) lp
  have lower : -(a*t^2)<e := by
    have pos : 0≤3*a*t^2+4*r := le_trans (by positivity) low
    unfold e
    linarith only [mul_nonneg (sq_nonneg r) pos,neg_le_abs c,height]
  have upper : e<a*t^2*(a*t)+a*t^2 := by
    unfold e
    nlinarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg r),
      mul_lt_mul_of_pos_right near (show 0<a*t^2 by positivity),le_abs_self c,height]
  have margin : a*t^2*(a*t)+a*t^2 ≤ a*(2*p-1) := by
    have lt : 2*a*t^2 ≤ p-1 := by
      have := mul_le_mul_of_nonneg_left ht (show 0≤a*t^2 by positivity)
      nlinarith only [this,lp,mag,atp]
    nlinarith only [mul_le_mul_of_nonneg_left lp ha.le,
      mul_le_mul_of_nonneg_left lt ha.le,
      mul_le_mul_of_nonneg_right (show 1≤a by omega) (show 0≤a*t^2 by positivity),
      mag,atp]
  have zero : e=0 := by
    by_contra bad
    have diff : (2*y)^2≠p^2 := by intro h; rw [h,sub_self,mul_zero] at id; exact bad id.symm
    have gap := mul_le_mul_of_nonneg_left (squareDistance pp diff) ha.le
    rw [←abs_of_pos ha,←abs_mul,id] at gap
    rw [abs_of_pos ha] at gap
    have big := margin.trans gap
    have pos : 0<a*t^2*(a*t) := by positivity
    rcases abs_choice e with h|h <;> omega
  have small : r=0 := by
    by_contra ne
    have one : 1≤r^2 := by have := sq_pos_of_ne_zero ne; omega
    have pos : 0≤3*a*t^2+4*r := le_trans (by positivity) low
    unfold e at zero
    nlinarith only [mul_le_mul_of_nonneg_right one pos,zero,low,neg_le_abs c,height,mag,atp]
  unfold e at zero
  rw [small] at zero
  exact ⟨sub_eq_zero.mp small,by linarith⟩


/-- Normalize a variable divisor and a quadratic cofactor without division. -/
theorem divisorGap {a b d e K z w : ℤ} (ha : 0<a) (ne : e^2*d^3*(e*K-b*d^3)≠0)
    (eq : d*(b*d^2+a*w^2)=e*(z^3+K)) (t : ℤ) (ht : 4≤t)
    (height : 4*|e^2*d^3*(e*K-b*d^3)|<a*t^2) :
    a*t ≤ 4*(e*d*z-a*t^2)^2 := by
  by_contra! h
  have norm : a*(e*d^2*w)^2=(e*d*z)^3+e^2*d^3*(e*K-b*d^3) := by
    linear_combination e^2*d^3*eq
  exact ne (nearSquare ha norm t ht height h).2

end Adynatos
