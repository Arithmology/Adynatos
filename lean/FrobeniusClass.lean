import ClassCoverage
namespace Adynatos.ClassCoverage
open NumberField Ideal
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]
local notation "I₀" => (Ideal (𝓞 F))⁰

/-- An element of prime-power norm generates the prime ideal containing it
if every smaller possible residue field fails its power identity. -/
theorem byResidueSize {p d : ℕ} (hp : p.Prime) (P : I₀) (prime : (P:Ideal (𝓞 F)).IsPrime)
    (x : 𝓞 F) (mem : x ∈ (P:Ideal (𝓞 F))) (norm : absNorm (span {x}) = p^d)
    (test : ∀ i : ℕ, 0 < i → i < d → ∃ y : 𝓞 F, y^(p^i)-y ∉ (P:Ideal (𝓞 F))) :
    ClassGroup.mk0 P = 1 := by
  let I := (P:Ideal (𝓞 F))
  have small := (span_singleton_le_iff_mem I).mpr mem
  have div := absNorm_dvd_absNorm_of_le small
  rw [norm] at div
  obtain ⟨i,le,sz⟩ := (Nat.dvd_prime_pow hp).mp div
  have eq : i = d := by
    by_contra ne
    have pos : 0 < i := by
      by_contra! h
      rw [show i = 0 by omega,pow_zero] at sz
      exact prime.ne_top (absNorm_eq_one_iff.mp sz)
    obtain ⟨y,bad⟩ := test i pos (by omega)
    have : I.IsMaximal := prime.isMaximal (nonZeroDivisors.coe_ne_zero P)
    let _ := Ideal.Quotient.field I
    have card : Nat.card (𝓞 F ⧸ I) = p^i := (absNorm_eq_natCard I).symm.trans sz
    have : Finite (𝓞 F ⧸ I) := (Nat.card_pos_iff.mp
      (by rw [card];exact pow_pos hp.pos _ : 0 < Nat.card (𝓞 F ⧸ I))).2
    let _ := Fintype.ofFinite (𝓞 F ⧸ I)
    rw [Nat.card_eq_fintype_card] at card
    apply bad
    apply (Ideal.Quotient.eq (I := I)).mp
    rw [map_pow,← card,FiniteField.pow_card]
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr small
  rw [hJ,map_mul,sz,eq] at norm
  have one : J = ⊤ := absNorm_eq_one_iff.mp (mul_left_cancel₀ (pow_ne_zero d hp.ne_zero)
    (by rwa [mul_one]))
  rw [one,Ideal.mul_top] at hJ
  exact (ClassGroup.mk0_eq_one_iff P.property).mpr ⟨x,hJ.symm⟩

end Adynatos.ClassCoverage
