import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unusedVariables false

theorem AdynatosClaim_coprime_left : ∀ d e v n : ℕ, d.Coprime e → 0 < n → v ∣ d^n → ¬ v.Coprime e → False :=
  fun d e v n a a_1 a_2 a_3 => a_3 (Nat.Coprime.of_dvd_left a_2 ((Nat.coprime_pow_left_iff a_1 d e).mpr a))
#print axioms AdynatosClaim_coprime_left

theorem AdynatosClaim_coprime_right : ∀ u d v n : ℕ, u.Coprime d → 0 < n → v ∣ d^n → ¬ u.Coprime v → False :=
  fun u d v n a a_1 a_2 a_3 => a_3 (Nat.Coprime.of_dvd_right a_2 ((Nat.coprime_pow_right_iff a_1 u d).mpr a))
#print axioms AdynatosClaim_coprime_right

theorem AdynatosClaim_inherit_mod : ∀ m n a b : ℤ, m ∣ n → a ≡ b [ZMOD n] → ¬ m ∣ b-a → False :=
  fun m n a b a_1 a_2 a_3 => a_3 (Int.ModEq.dvd (Int.ModEq.of_dvd a_1 a_2))
#print axioms AdynatosClaim_inherit_mod

theorem AdynatosClaim_merge_mod : ∀ a b c m : ℤ, a ≡ b [ZMOD m] → b ≡ c [ZMOD m] → ¬ m ∣ c-a → False :=
  fun a b c m a_1 a_2 a_3 => a_3 (Int.ModEq.dvd (Int.ModEq.trans a_1 a_2))
#print axioms AdynatosClaim_merge_mod

theorem AdynatosClaim_weak_mod : ∀ a b m n : ℤ, m ∣ n → a ≡ b [ZMOD n] → ¬ a ≡ b [ZMOD m] → False :=
  fun a b m n a_1 a_2 a_3 => a_3 (Int.ModEq.of_dvd a_1 a_2)
#print axioms AdynatosClaim_weak_mod
