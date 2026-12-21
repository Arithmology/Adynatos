import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Adynatos

/-- After clearing denominators the only possible power in the open
    interval has base p. A positive power can use the absolute base. -/
theorem powerGap {a y f : ℤ} {n : ℕ} (p L : ℤ) (eq : a*y^n=f)
    (pa : 0<a) (pp : 0<p)
    (lo : 0<L^n*f-a*(p-1)^n) (hi : 0<a*(p+1)^n-L^n*f)
    (miss : L^n*f-a*p^n≠0) : False := by
  have scale : a*(L*y)^n=L^n*f := by rw [mul_pow,mul_left_comm,eq]
  have low := sub_pos.mp lo
  have high := sub_pos.mp hi
  have positive : 0≤(L*y)^n := by
    have h := (mul_nonneg pa.le (pow_nonneg (show 0≤p-1 by omega) n)).trans low.le
    rw [←scale] at h
    exact nonneg_of_mul_nonneg_right h pa
  rw [← abs_of_nonneg positive,abs_pow] at scale
  rcases (show |L*y|≤p-1 ∨ |L*y|=p ∨ p+1≤|L*y| by omega) with l | e | r
  · rw [←scale] at low
    exact low.not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) l n) pa.le)
  · exact miss (sub_eq_zero.mpr (by rw [←scale,e]))
  · rw [←scale] at high
    exact high.not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) r n) pa.le)

theorem offCenter {R : ℤ} (g c t : ℤ) (bad : ¬g∣c) (id : R=c+g*t) : R≠0 := by
  intro zero
  apply bad
  exact ⟨-t, by rw [mul_neg]; omega⟩

end Adynatos
