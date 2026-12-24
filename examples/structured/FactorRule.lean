import Spread
namespace Adynatos

def ProductExcluded (L N : List ℤ) (G m low : ℤ) : Prop :=
  ∀ t a b c : ℤ, ∀ p e : ℕ, low≤t → Shape (evalPoly L t) G a b c →
    Nat.Prime p → a*b*c=evalPoly N t → a*b*c ≠ m*(p:ℤ)^e

theorem productRule {L N : List ℤ} {G m low : ℤ} (hm : 0<m)
    (test : ∀ t : ℤ, low≤t → 0≤evalPoly L t ∧
      spreadLimit (evalPoly L t) G m < evalPoly N t) :
    ProductExcluded L N G m low := by
  intro t a b c p e ht sh prime total eq
  obtain ⟨hl,less⟩ := test t ht
  have bound := spread sh hl hm prime eq
  rw [total] at bound
  exact (not_lt.mpr bound) less

end Adynatos
