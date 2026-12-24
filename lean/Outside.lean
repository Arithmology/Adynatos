import Projected
import Small
import SingleFields

namespace Check.Principal
open Adynatos.Pure Adynatos.LocalNorm NumberField Ideal
open scoped nonZeroDivisors
variable {K L F : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F] [Algebra K F] [Algebra L F]
local notation "I₀" => (Ideal (𝓞 F))⁰

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem boundAligned {p : ℕ} (hp : p.Prime) (ex : ¬p ∣ 15) (le : p^2 ≤ 599)
    (pair : Compatible 2 10 left right p) : Aligned 2 10 left right p := by
  have shape : ∀ i : Fin 24, (i.val+1).Prime → ¬(i.val+1) ∣ 15 →
      RootShape 2 10 (i.val+1) := by decide +kernel
  apply alignedOfRoots pair
  have sm : p < 25 := by nlinarith
  cases p with
  | zero => exact (hp.ne_zero rfl).elim
  | succ p => exact shape ⟨p,by omega⟩ hp ex

theorem outside (E : Tower K L F) (I : I₀) {p r : ℕ} (hp : p.Prime) (pos : 0 < r)
    (size : absNorm (I:Ideal (𝓞 F)) = p^r) (le : p^r ≤ 599) (ex : ¬p ∣ 15) :
    marked E I 0 := by
  have cop : Nat.Coprime (p^r) 15 := (hp.coprime_iff_not_dvd.mpr ex).pow_left r
  have cop3 : ¬3 ∣ p^r := by
    intro dv
    have := Nat.eq_one_of_dvd_coprimes cop dv (by decide : 3 ∣ 15)
    omega
  have pair := verifyPairs _ _ smallPrimes hp ex
    ((Nat.le_self_pow pos.ne' _).trans le)
  apply projectedPower I (leftRule E.baseA E.a E.rootA E.overA).toOrderRule
    (rightRule E.baseW E.w E.rootW E.overW).toOrderRule
    (principalLeft E.baseA E.a E.rootA) (principalRight E.baseW E.w E.rootW)
    hp pos size (adjustLeft E.baseA E.a E.rootA _)
    (adjustRight E.baseW E.w E.rootW _ cop3) _ pair
  · intro hi
    exact boundAligned hp ex ((Nat.pow_le_pow_right hp.pos hi).trans le) pair
  · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact cop

def exceptionalClasses (E : Tower K L F) :=
  ∀ P : I₀, (P:Ideal (𝓞 F)).IsPrime → absNorm (P:Ideal (𝓞 F)) ≤ 599 →
    ((3:𝓞 F) ∈ (P:Ideal (𝓞 F)) ∨ (5:𝓞 F) ∈ (P:Ideal (𝓞 F))) →
    ∃ J, marked E J 0 ∧ (ClassGroup.mk0 J = ClassGroup.mk0 P ∨
      ClassGroup.mk0 J = (ClassGroup.mk0 P)⁻¹)

theorem coverExcept (E : Tower K L F) (bad : exceptionalClasses E) : covered E 599 := by
  intro P prime le
  have : (P:Ideal (𝓞 F)).IsMaximal := prime.isMaximal (nonZeroDivisors.coe_ne_zero P)
  obtain ⟨p,r,pos,mem,hp,eq⟩ := exists_prime_and_absNorm_eq_pow (P:Ideal (𝓞 F))
  by_cases ex : p ∣ 15
  · apply bad P prime le
    rw [show 15 = 3*5 by decide] at ex
    rcases hp.dvd_mul.mp ex with dvd|dvd
    · have h := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp dvd
      exact Or.inl (by simpa [h] using mem)
    · have h := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp dvd
      exact Or.inr (by simpa [h] using mem)
  exact ⟨P,outside E P hp pos eq (eq ▸ le) ex,Or.inl rfl⟩

end Check.Principal
