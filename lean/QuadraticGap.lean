import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Adynatos

/-- On the nonnegative axis the quadratic increases. After scaling, a root
    would have to be an integer strictly between p-1 and p. -/
theorem quadraticGap {A B C y : ℤ} (p L : ℤ)
    (hy : 0≤y) (eq : A*y^2+B*y+C=0) (ha : 0<A) (hb : 0≤B)
    (hp : 0<p) (hl : 0<L)
    (lo : A*(p-1)^2+B*L*(p-1)+C*L^2<0)
    (hi : 0<A*p^2+B*L*p+C*L^2) : False := by
  let f := fun z : ℤ => A*z^2+B*L*z+C*L^2
  have mono {u v : ℤ} (hu : 0≤u) (le : u≤v) : f u ≤ f v := by
    exact add_le_add_left (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu le 2) ha.le)
      (mul_le_mul_of_nonneg_left le (by positivity))) _
  have root : f (L*y)=0 := by unfold f; linear_combination L^2*eq
  rcases le_or_gt p (L*y) with left|right
  · exact hi.not_ge ((mono hp.le left).trans_eq root)
  · exact lo.not_ge (root.symm.trans_le (mono (by positivity) (by omega)))

/-- If A divides B, a negative integral root supplies a positive integral
    partner whenever the constant has the opposite sign. -/
theorem positivePartner {A B C y : ℤ} (ha : 0<A) (hc : C<0) (dvd : A ∣ B)
    (eq : A*y^2+B*y+C=0) : ∃ z : ℤ, 0<z ∧ A*z^2+B*z+C=0 := by
  obtain ⟨v,rfl⟩ := dvd
  by_cases pos : 0<y
  · exact ⟨y,pos,eq⟩
  refine ⟨-v-y,?_,by linear_combination eq⟩
  by_contra! h
  have := mul_nonneg ha.le (mul_nonneg_of_nonpos_of_nonpos (not_lt.mp pos) h)
  nlinarith only [this,eq,hc]

end Adynatos
