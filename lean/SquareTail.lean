import NearSquare
import Rules
namespace Adynatos
set_option maxHeartbeats 2600000

/-- After extracting the common coefficient, both leading multipliers
    must be squares. The finite window includes zero and both signs. -/
theorem squareTail {a b A m n r c : ℤ} {h : ℕ} (pa : 0<A) (pn : 0<n)
    (la : a=A*m^2) (lb : b=A*n^2) (nc : c≠0)
    (minT : 4≤n*h) (tall : 4*|c|<A*(n*h)^2) (narrow : 4*r^2<A*(n*h))
    (window : every h (fun i => nonsq a ((b*(i:ℤ)^2+r)^3+c))=true)
    (x y : ℤ) (eq : a*y^2=(b*x^2+r)^3+c) : False := by
  have sq : (x.natAbs:ℤ)^2=x^2 := by rw [Int.natCast_natAbs,sq_abs]
  by_cases small : x.natAbs<h
  · apply nonsq_sound (atIndex window small) y
    rwa [sq]
  have low := mul_le_mul_of_nonneg_left (show (h:ℤ)≤x.natAbs by omega) pn.le
  have norm : A*(m*y)^2=(A*(n*x.natAbs)^2+r)^3+c := by
    rw [mul_pow n,sq,←mul_assoc A (n^2),←lb,mul_pow,←mul_assoc A,←la]
    exact eq
  have high := tall.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by omega) low 2) pa.le)
  have near := narrow.trans_le (mul_le_mul_of_nonneg_left low pa.le)
  apply nc
  exact (nearSquare pa norm (n*x.natAbs) (minT.trans low) high
    (by rw [add_sub_cancel_left]; exact near)).2

end Adynatos
