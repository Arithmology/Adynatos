import OrderBasis
import RootGenerator

/-! A class number one criterion from norm-p representatives at the
linear roots. Larger residue degrees below the bound need a separate
guard. Here that guard is total ramification at a divisor of d. -/
namespace Adynatos.Pure.FullBasis
open NumberField Ideal LocalNorm ClassCoverage
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]
variable {a : 𝓞 K} {d : ℤ} (A : FullBasis a d)
include A

theorem adjusts (n : ℕ) : Adjusts a d n := by
  intro x _
  obtain ⟨z,hz⟩ := A.onto x
  exact ⟨z,by rw [hz],by rw [← A.norm,hz]⟩

private theorem representative (P : Ideal (𝓞 K)) (pr : P.IsPrime)
    {p k : ℕ} (hp : p.Prime) (pos : 0 < k) (mem : (p:𝓞 K) ∈ P)
    (size : absNorm P = p^k) (higher : 2 ≤ k → (p:ℤ) ∣ d)
    (linear : RootGenerators d p) :
    ∃ z, N d z = p ∧ evaluate a z ∈ P := by
  by_cases one : k = 1
  · rw [one,pow_one] at size
    have card : Nat.card (𝓞 K ⧸ P) = p := by rw [← absNorm_eq_natCard,size]
    have := (Nat.card_pos_iff.mp (by rw [card];exact hp.pos : 0 < Nat.card (𝓞 K ⧸ P))).2
    let _ := Fintype.ofFinite (𝓞 K ⧸ P)
    rw [Nat.card_eq_fintype_card] at card
    let e := (ZMod.ringEquivOfPrime _ hp card).symm
    let g := e.toRingHom.comp (Ideal.Quotient.mk P)
    obtain ⟨z,nz,hz⟩ := linear (g a) (by rw [← map_pow,A.cube,map_intCast])
    refine ⟨z,nz,Ideal.Quotient.eq_zero_iff_mem.mp (e.injective ?_)⟩
    rw [map_zero]
    change g (evaluate a z) = 0
    simp only [evaluate,map_add,map_mul,map_pow,map_intCast]
    simp only [ev,red] at hz
    linear_combination hz
  have dvd := higher (by omega)
  obtain ⟨z,nz,hz⟩ := linear 0 (by rw [zero_pow (by decide : 3 ≠ 0),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr dvd])
  have cast (v : ℤ) (hv : (p:ℤ) ∣ v) : (v:𝓞 K) ∈ P := by
    obtain ⟨t,rfl⟩ := hv
    rw [Int.cast_mul,Int.cast_natCast]
    exact P.mul_mem_right _ mem
  have ha : a ∈ P := pr.mem_of_pow_mem 3 (by rw [A.cube];exact cast _ dvd)
  have hc : (z.a:𝓞 K) ∈ P := cast _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    (by simpa [ev,red] using hz))
  exact ⟨z,nz,P.add_mem (P.add_mem hc (P.mul_mem_left _ ha))
    (P.mul_mem_left _ (by rw [sq];exact P.mul_mem_left _ ha))⟩

theorem principal {m : ℕ} (bound : minkowskiNormBound K < (m:ℝ)+1)
    (table : Covers d m)
    (guard : ∀ p : ℕ, p.Prime → p^2 ≤ m → (p:ℤ) ∣ d)
    (I : Ideal (𝓞 K)) (nz : I ≠ ⊥) : I.IsPrincipal := by
  have gen : ∀ c : ClassGroup (𝓞 K), c ∈ (⊥ : Submonoid (ClassGroup (𝓞 K))) := by
    apply generate _ bound
    intro P pr le
    have : (P:Ideal (𝓞 K)).IsMaximal := pr.isMaximal (nonZeroDivisors.coe_ne_zero P)
    obtain ⟨p,k,pos,mem,hp,size⟩ := exists_prime_and_absNorm_eq_pow (P:Ideal (𝓞 K))
    rw [size] at le
    obtain ⟨z,nz,hz⟩ := A.representative _ pr hp pos mem size
      (fun hi => guard p hp ((Nat.pow_le_pow_right hp.pos hi).trans le))
      (table p hp ((Nat.le_self_pow pos.ne' _).trans le))
    have n : (absNorm (span {evaluate a z})).Prime := by
      rwa [absNorm_span_singleton,A.norm,nz,Int.natAbs_natCast]
    have prime := isPrime_of_irreducible_absNorm ((Nat.prime_iff.mp n).irreducible)
    have nn : span {evaluate a z} ≠ ⊥ := by intro h;rw [h,absNorm_bot] at n;exact n.ne_zero rfl
    have eq := (prime.isMaximal nn).eq_of_le pr.ne_top ((span_singleton_le_iff_mem _).mpr hz)
    exact Submonoid.mem_bot.mpr ((ClassGroup.mk0_eq_one_iff P.property).mpr ⟨_,eq.symm⟩)
  have hi := mem_nonZeroDivisors_of_ne_zero nz
  exact (ClassGroup.mk0_eq_one_iff hi).mp (Submonoid.mem_bot.mp (gen (ClassGroup.mk0 ⟨I,hi⟩)))

end Adynatos.Pure.FullBasis
