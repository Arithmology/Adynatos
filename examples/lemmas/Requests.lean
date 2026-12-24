import Probe
set_option maxHeartbeats 0
set_option maxRecDepth 8192
#probe "coprime_left" 3 : (∀ d e v n : ℕ, d.Coprime e → 0 < n → v ∣ d^n → ¬ v.Coprime e → False)
#probe "coprime_right" 3 : (∀ u d v n : ℕ, u.Coprime d → 0 < n → v ∣ d^n → ¬ u.Coprime v → False)
#probe "inherit_mod" 3 : (∀ m n a b : ℤ, m ∣ n → a ≡ b [ZMOD n] → ¬ m ∣ b-a → False)
#probe "power_mod" 3 : (∀ a b m : ℤ, a ≡ b [ZMOD m] → ¬ m ∣ b^3-a^3 → False)
#probe "merge_mod" 3 : (∀ a b c m : ℤ, a ≡ b [ZMOD m] → b ≡ c [ZMOD m] → ¬ m ∣ c-a → False)
#probe "weak_mod" 3 : (∀ a b m n : ℤ, m ∣ n → a ≡ b [ZMOD n] → ¬ a ≡ b [ZMOD m] → False)
