import Projection
import Dilation

namespace SignedCubes.ProjectionTrial
open Adynatos.Integrality

def checks (k x y z : ℤ) : Prop :=
  Bound (fun a b => a^3-k*b^3) 2 (x+y) z

def allPairs (k x y z : ℤ) : Prop :=
  checks k x y z ∧ checks k y z x ∧ checks k z x y

def Result (k : ℤ) : Prop :=
  (∀ x y z : ℤ, x^3+y^3+z^3=k → allPairs k x y z) ∧
  (∀ x y z : ℤ, checks k x y z ↔ x+y ∣ z^3-k) ∧
  (∃ x y z : ℤ, x^3+y^3+z^3≠k ∧ (x^3+y^3+z^3-k)%9=0 ∧ allPairs k x y z)

/-- The extra divisibility disjunct lets us certify the limits of the
test without assuming that any target has an integer solution. -/
theorem trial {k : ℤ} (a b c : ℤ)
    (other : a^3+b^3+c^3≠k ∧ (a^3+b^3+c^3-k)%9=0)
    (div : a+b ∣ c^3-k ∧ b+c ∣ a^3-k ∧ c+a ∣ b^3-k)
    (h : ∀ x y z, x^3+y^3+z^3=k ∨ x+y ∣ z^3-k → checks k x y z) : Result k := by
  have equiv (x y z : ℤ) : checks k x y z ↔ x+y ∣ z^3-k := by
    refine ⟨fun ok => ?_,fun d => h x y z (.inr d)⟩
    unfold checks at ok
    simpa using original ok
  refine ⟨?_,equiv,a,b,c,other.1,other.2,h a b c (.inr div.1),h b c a (.inr div.2.1),
    h c a b (.inr div.2.2)⟩
  intro x y z eq
  exact ⟨h x y z (.inl eq),h y z x (.inl (by linear_combination eq)),
    h z x y (.inl (by linear_combination eq))⟩

end SignedCubes.ProjectionTrial
