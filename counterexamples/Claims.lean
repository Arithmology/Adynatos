import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem reject_control_prime : ¬ (∀ n : ℕ, 0 < n → ¬ n.Prime → False) :=
  fun bad => bad 1 (by decide) (by decide)
#print axioms reject_control_prime

theorem reject_control_even : ¬ (∀ a b : ℕ, Even (a+b) → Odd a → False) :=
  fun bad => bad 1 1 ⟨1,rfl⟩ ⟨0,rfl⟩
#print axioms reject_control_even

theorem reject_control_quotient : ¬ (∀ a b : ℕ, a ∣ b → ¬ b ∣ a → False) :=
  fun bad => bad 1 2 (by decide) (by decide)
#print axioms reject_control_quotient

theorem reject_control_set : ¬ (∀ (s t : Set ℕ), s ⊆ t → t.Nonempty → s = ∅ → False) :=
  fun bad => bad ∅ {0} (Set.empty_subset _) ⟨0,rfl⟩ rfl
#print axioms reject_control_set
