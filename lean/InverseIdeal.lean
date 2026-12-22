import ClassCoverage

namespace Adynatos.ClassCoverage
open NumberField Ideal
open scoped nonZeroDivisors
variable {F : Type*} [Field F] [NumberField F]
local notation "I₀" => (Ideal (𝓞 F))⁰

/-- If x belongs to a prime ideal and its norm has exactly the required
prime part, the cofactor represents the inverse class. For exponent two,
exclude residue fields of size p by excluding maps which kill x. -/
theorem inverseNorm {p f n : ℕ} (hp : p.Prime)
    (P : I₀) (prime : (P:Ideal (𝓞 F)).IsPrime)
    (mem : (p:𝓞 F) ∈ (P:Ideal (𝓞 F))) (x : 𝓞 F) (hx : x ∈ (P:Ideal (𝓞 F)))
    (norm : absNorm (span {x}) = p^f*n) (cop : ¬p ∣ n)
    (degree : f = 1 ∨ (f = 2 ∧ ∀ g : 𝓞 F →+* ZMod p, g x ≠ 0)) :
    ∃ J : I₀, absNorm (J:Ideal (𝓞 F)) = n ∧ ClassGroup.mk0 J = (ClassGroup.mk0 P)⁻¹ := by
  let A := (P:Ideal (𝓞 F))
  have div := absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem A).mpr mem)
  rw [absNorm_span_natCast] at div
  obtain ⟨i,_,size⟩ := (Nat.dvd_prime_pow hp).mp div
  have pos : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega,pow_zero] at size
    exact prime.ne_top (absNorm_eq_one_iff.mp size)
  have lo : f ≤ i := by
    rcases degree with rfl|⟨rfl,test⟩
    · exact pos
    by_contra! lt
    rw [show i = 1 by omega,pow_one] at size
    have card : Nat.card (𝓞 F ⧸ A) = p := by rw [← absNorm_eq_natCard,size]
    have := (Nat.card_pos_iff.mp (by rw [card];exact hp.pos : 0 < Nat.card (𝓞 F ⧸ A))).2
    let _ := Fintype.ofFinite (𝓞 F ⧸ A)
    rw [Nat.card_eq_fintype_card] at card
    let e := ZMod.ringEquivOfPrime (𝓞 F ⧸ A) hp card
    exact test (e.symm.toRingHom.comp (Ideal.Quotient.mk A))
      (show e.symm (Ideal.Quotient.mk A x) = 0 by rw [Quotient.eq_zero_iff_mem.mpr hx, map_zero])
  obtain ⟨B,hB⟩ := Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem A).mpr hx)
  rw [hB,map_mul,size,← Nat.add_sub_of_le lo,pow_add,mul_assoc] at norm
  have eq := mul_left_cancel₀ (pow_ne_zero f hp.ne_zero) norm
  have he : i-f = 0 := by
    by_contra nz
    apply cop
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ nz) _
  rw [he,pow_zero,one_mul] at eq
  have hn : n ≠ 0 := fun h => cop (by rw [h];exact dvd_zero _)
  let J : I₀ := ⟨B,absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (eq ▸ hn)⟩
  refine ⟨J,eq,?_⟩
  have principal : ClassGroup.mk0 (P*J) = 1 :=
    (ClassGroup.mk0_eq_one_iff (P*J).property).mpr ⟨x,hB.symm⟩
  rw [map_mul] at principal
  exact eq_inv_of_mul_eq_one_right principal

end Adynatos.ClassCoverage
