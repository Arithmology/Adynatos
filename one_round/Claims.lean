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

theorem AdynatosClaim_even_add : ∀ a b : ℕ, Even a → Even b → ¬ Even (a+b) → False :=
  fun a b a_1 a_2 a_3 => a_3 (Even.add a_1 a_2)
#print axioms AdynatosClaim_even_add

theorem AdynatosClaim_odd_prime : ∀ n : ℕ, n.Prime → n ≠ 2 → ¬ n.Coprime 2 → False :=
  fun n a a_1 a_2 =>
    a_2
      ((Nat.coprime_primes a
            (have checked : Nat.Prime 2 := of_decide_eq_true (id (Eq.refl true));
            checked)).mpr
        a_1)
#print axioms AdynatosClaim_odd_prime

theorem AdynatosClaim_odd_plus_one : ∀ n : ℕ, Odd n → ¬ Even (n+1) → False :=
  fun n a a_1 => a_1 (Odd.add_one a)
#print axioms AdynatosClaim_odd_plus_one

theorem AdynatosClaim_mod_diff : ∀ m a b : ℤ, a ≡ b [ZMOD m] → ¬ m ∣ b-a → False :=
  fun m a b a_1 a_2 => a_2 (Int.ModEq.dvd a_1)
#print axioms AdynatosClaim_mod_diff

theorem AdynatosClaim_image : ∀ (α β : Type) (f : α → β) (s : Set α), s.Nonempty → ¬ (f '' s).Nonempty → False :=
  fun α β f s a a_1 => a_1 (Set.Nonempty.image f a)
#print axioms AdynatosClaim_image

theorem AdynatosClaim_list_left : ∀ (α : Type) (l r : List α), (l ++ r).Nodup → ¬ l.Nodup → False :=
  fun α l r a a_1 => a_1 (List.Nodup.of_append_left a)
#print axioms AdynatosClaim_list_left

theorem AdynatosClaim_order : ∀ (α : Type) [LinearOrder α] (x y z : α), x < y → y < z → ¬ x < z → False :=
  fun α [LinearOrder α] x y z a a_1 a_2 => a_2 (LT.lt.trans' a_1 a)
#print axioms AdynatosClaim_order
