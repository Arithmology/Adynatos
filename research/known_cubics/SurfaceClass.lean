import FullPrincipal
import SurfaceRows
import SurfaceGrid
import Projected
import InverseIdeal
import CasselsSeven

namespace Check.Surface
open Adynatos.Pure Adynatos.LocalNorm Adynatos.ClassCoverage NumberField Ideal Module
open scoped nonZeroDivisors
variable {K L F : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F] [Algebra K F] [Algebra L F]
local notation "I₀" => (Ideal (𝓞 F))⁰

theorem principalTwo {a : 𝓞 K} (A : FullBasis a 2) (I : Ideal (𝓞 K))
    (nz : I ≠ ⊥) : I.IsPrincipal := by
  have int : IsIntegral ℤ (A.basis.basis 1) := by rw [← A.root];exact a.property
  have bound := cubicBound A.basis int (-108) (by norm_num [delta]) (m := 2) (by decide)
  refine A.principal bound small2 ?_ I nz
  intro p hp le
  nlinarith [hp.two_le]

theorem principalSix {b : 𝓞 L} (B : FullBasis b 6) (I : Ideal (𝓞 L))
    (nz : I ≠ ⊥) : I.IsPrincipal := by
  have int : IsIntegral ℤ (B.basis.basis 1) := by rw [← B.root];exact b.property
  have bound := cubicBound B.basis int (-972) (by norm_num [delta]) (m := 8) (by decide)
  refine B.principal bound small6 ?_ I nz
  intro p hp le
  have : p = 2 := by nlinarith [hp.two_le]
  subst p
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem boundAligned {p : ℕ} (hp : p.Prime) (ex : ¬p ∣ 3) (neq : p ≠ 7)
    (le : p^2 ≤ 388) (pair : Compatible 6 2 six two p) : Aligned 6 2 six two p := by
  have shape : ∀ i : Fin 19, (i.val+1).Prime → ¬(i.val+1) ∣ 3 → i.val+1 ≠ 7 →
      RootShape 6 2 (i.val+1) := by decide +kernel
  apply alignedOfRoots pair
  have sm : p < 20 := by nlinarith
  cases p with
  | zero => exact (hp.ne_zero rfl).elim
  | succ p => exact shape ⟨p,by omega⟩ hp ex neq

def marked (E : Tower K L F) := Paired (F:=F) E.b E.a 6 2 3 six two

theorem outside (E : Tower K L F) (I : I₀) {p r : ℕ} (hp : p.Prime) (pos : 0 < r)
    (size : absNorm (I:Ideal (𝓞 F)) = p^r) (le : p^r ≤ 388) (ex : ¬p ∣ 3)
    (neq : p ≠ 7) : marked E I 0 := by
  have pair := verifyPairs _ _ paired hp ex ((Nat.le_self_pow pos.ne' _).trans le)
  apply projectedPower I (E.B.rule sixRules) (E.A.rule twoRules)
    (principalSix E.B) (principalTwo E.A) hp pos size (E.B.adjusts _) (E.A.adjusts _) _ pair
  · intro hi
    exact boundAligned hp ex neq ((Nat.pow_le_pow_right hp.pos hi).trans le) pair
  · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact (hp.coprime_iff_not_dvd.mpr ex).pow_left r

theorem cover (E : Tower K L F) : Represents (K:=F) (fun J => marked E J 0) 388 := by
  intro P prime le
  let I := (P:Ideal (𝓞 F))
  have : I.IsMaximal := prime.isMaximal (nonZeroDivisors.coe_ne_zero P)
  obtain ⟨p,r,pos,mem,hp,eq⟩ := exists_prime_and_absNorm_eq_pow I
  by_cases ex : p ∣ 3
  · have e := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp ex
    subst p
    have sz : absNorm (span {E.π}) = 3^1*2 := by
      rw [absNorm_span_singleton,E.M.size (E.A.rule twoRules)]
      decide
    have hπ : E.π ∈ I := by
      apply prime.mem_of_pow_mem 18
      have m : (9:𝓞 F) ∈ I := by
        rw [show (9:𝓞 F) = 3*3 by norm_num]
        exact I.mul_mem_left _ (by simpa using mem)
      exact I.mem_of_dvd (E.M.nil nil) (by simpa using m)
    obtain ⟨J,sj,ej⟩ := inverseNorm (p:=3) (n:=2) (f:=1) hp P prime mem E.π hπ sz
      (by decide) (Or.inl rfl)
    exact ⟨J,outside E J (p:=2) (r:=1) (by decide) (by decide)
      (by simpa using sj) (by decide) (by decide) (by decide),Or.inr ej⟩
  by_cases neq : p = 7
  · subst p
    let a := algebraMap (𝓞 K) (𝓞 F) E.a
    have ha : a^3 = 2 := by unfold a;rw [← map_pow,E.A.cube];simp [map_ofNat]
    have one := Check.Other.seven E.B.basis E.b E.B.root E.W.basis.power.finrank a ha
      P prime (by simpa using mem)
    refine ⟨1,⟨_,_,generatedOne F E.b 6 3,generatedOne F E.a 2 3,?_⟩,Or.inl ?_⟩
    · decide
    · rw [map_one,one]
  exact ⟨P,outside E P hp pos eq (eq ▸ le) ex neq,Or.inl rfl⟩

end Check.Surface
