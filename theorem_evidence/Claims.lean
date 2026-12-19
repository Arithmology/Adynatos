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

theorem AdynatosClaim_even_odd : ∀ a b : ℕ, Even a → Even b → Odd (a+b) → False :=
  fun a b a_1 a_2 a_3 => Nat.not_even_iff_odd.mpr a_3 (Even.add a_1 a_2)
#print axioms AdynatosClaim_even_odd

theorem AdynatosClaim_sqrt_prime : ∀ n : ℕ, n.Prime → ¬ n.sqrt < n → False :=
  fun n a a_1 => a_1 (Nat.sqrt_lt_self (Nat.Prime.one_lt a))
#print axioms AdynatosClaim_sqrt_prime

theorem AdynatosClaim_prime_square : ∀ n : ℕ, n.Prime → ¬ n < n*n → False :=
  fun n a a_1 => a_1 (lt_mul_right (Nat.Prime.pos a) (Nat.Prime.one_lt a))
#print axioms AdynatosClaim_prime_square

theorem AdynatosClaim_odd_prime : ∀ n : ℕ, n.Prime → n ≠ 2 → ¬ n.Coprime 2 → False :=
  fun n a a_1 a_2 =>
    a_2
      ((Nat.coprime_primes a
            (have checked : Nat.Prime 2 := of_decide_eq_true (id (Eq.refl true));
            checked)).mpr
        a_1)
#print axioms AdynatosClaim_odd_prime

theorem AdynatosClaim_coprime_next : ∀ n : ℕ, n.Coprime 2 → ¬ Even (n+1) → False :=
  fun n a a_1 => a_1 (Odd.add_one (Nat.Coprime.odd_of_right a))
#print axioms AdynatosClaim_coprime_next

theorem AdynatosClaim_even_pow : ∀ n : ℕ, Even n → Odd (n^2) → False :=
  fun n a a_1 =>
    Nat.not_odd_iff_even.mpr a
      ((Nat.odd_pow_iff
            (have checked : 2 ≠ 0 := of_decide_eq_true (id (Eq.refl true));
            checked)).mp
        a_1)
#print axioms AdynatosClaim_even_pow

theorem AdynatosClaim_odd_plus_one : ∀ n : ℕ, Odd n → ¬ Even (n+1) → False :=
  fun n a a_1 => a_1 (Odd.add_one a)
#print axioms AdynatosClaim_odd_plus_one

theorem AdynatosClaim_positive_sqrt : ∀ n : ℕ, n.Prime → ¬ 0 < n.sqrt → False :=
  fun n a a_1 => a_1 (Nat.sqrt_pos.mpr (Nat.Prime.pos a))
#print axioms AdynatosClaim_positive_sqrt

theorem AdynatosClaim_mod_diff : ∀ m a b : ℤ, a ≡ b [ZMOD m] → ¬ m ∣ b-a → False :=
  fun m a b a_1 a_2 => a_2 (Int.ModEq.dvd a_1)
#print axioms AdynatosClaim_mod_diff

theorem AdynatosClaim_mod_reverse : ∀ m a b : ℤ, a ≡ b [ZMOD m] → ¬ m ∣ a-b → False :=
  fun m a b a_1 a_2 => a_2 (Int.ModEq.dvd (Int.ModEq.symm a_1))
#print axioms AdynatosClaim_mod_reverse

theorem AdynatosClaim_image : ∀ (α β : Type) (f : α → β) (s : Set α), s.Nonempty → ¬ (f '' s).Nonempty → False :=
  fun α β f s a a_1 => a_1 (Set.Nonempty.image f a)
#print axioms AdynatosClaim_image

theorem AdynatosClaim_set_chain : ∀ (α : Type) (s t : Set α), s.Nonempty → s ⊆ t → t = ∅ → False :=
  fun α s t a a_1 a_2 => Set.Nonempty.ne_empty a (Set.subset_eq_empty a_1 a_2)
#print axioms AdynatosClaim_set_chain

theorem AdynatosClaim_set_inter : ∀ (α : Type) (s t : Set α), (s ∩ t).Nonempty → s = ∅ → False :=
  fun α s t a a_1 => Set.not_nonempty_iff_eq_empty.mpr a_1 (Set.Nonempty.left a)
#print axioms AdynatosClaim_set_inter

theorem AdynatosClaim_fun_injective : ∀ (α β : Type) (g : β → α) (f : α → β), Function.LeftInverse g f → ¬ Function.Injective f → False :=
  fun α β g f a a_1 => a_1 (Function.RightInverse.injective (Function.LeftInverse.rightInverse a))
#print axioms AdynatosClaim_fun_injective

theorem AdynatosClaim_preimage : ∀ (α β : Type) (g : β → α) (f : α → β), Function.LeftInverse g f → ¬ Function.Surjective (Set.preimage f) → False :=
  fun α β g f a a_1 =>
    a_1 (Function.Injective.preimage_surjective (Function.RightInverse.injective (Function.LeftInverse.rightInverse a)))
#print axioms AdynatosClaim_preimage

theorem AdynatosClaim_involution : ∀ (α : Type) (f : α → α), Function.Involutive f → ¬ Function.Surjective (Set.preimage f) → False :=
  fun α f a a_1 => a_1 (Function.Involutive.surjective (Function.Involutive.preimage a))
#print axioms AdynatosClaim_involution

theorem AdynatosClaim_list_left : ∀ (α : Type) (l r : List α), (l ++ r).Nodup → ¬ l.Nodup → False :=
  fun α l r a a_1 => a_1 (List.Nodup.of_append_left a)
#print axioms AdynatosClaim_list_left

theorem AdynatosClaim_list_nested : ∀ (α : Type) (l m r : List α), ((l ++ m) ++ r).Nodup → ¬ m.Nodup → False :=
  fun α l m r a a_1 => a_1 (List.Nodup.of_append_right (List.Nodup.of_append_left a))
#print axioms AdynatosClaim_list_nested

theorem AdynatosClaim_order : ∀ (α : Type) [LinearOrder α] (x y z : α), x < y → y < z → ¬ x < z → False :=
  fun α [LinearOrder α] x y z a a_1 a_2 => a_2 (LT.lt.trans' a_1 a)
#print axioms AdynatosClaim_order
