import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

namespace Adynatos.Integrality

/-- A nonzero multiple of a signed divisor cannot lie strictly below it.
The multiplier and quotient may depend on the parameter. -/
theorem gap {d n : ℤ} (h : d ∣ n) (s m q : ℤ) (sign : s = 1 ∨ s = -1)
    (lo : 0 < m*n-q*d) (hi : 0 < s*d-(m*n-q*d)) : False := by
  obtain ⟨y,rfl⟩ := h
  have bound := Int.le_of_dvd lo (show d ∣ m*(d*y)-q*d from ⟨m*y-q,by ring⟩)
  have neg := Int.le_of_dvd lo (show -d ∣ m*(d*y)-q*d from ⟨q-m*y,by ring⟩)
  rcases sign with rfl | rfl <;> simp only [one_mul, neg_mul] at hi <;> omega

end Adynatos.Integrality
