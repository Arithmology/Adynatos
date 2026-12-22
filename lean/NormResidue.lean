import Mathlib.Tactic.IntervalCases
import NormBasis
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain

namespace Adynatos.LocalNorm
open Ideal

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Infinite R]
variable {π n : R} {p : ℕ}

/-- An element of norm p² is prime when no map to the field of p elements
kills it. This tests irreducibility of the ideal, not just of the element. -/
theorem primeSquare (hp : p.Prime) (hn : absNorm (span {π}) = p^2)
    (test : ∀ f : R →+* ZMod p, f π ≠ 0) : Prime π := by
  apply prime_span_singleton_iff.mp
  apply Irreducible.prime
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · rw [Ideal.isUnit_iff, ← absNorm_eq_one_iff, hn]
    exact ne_of_gt (one_lt_pow₀ hp.one_lt (by decide))
  intro A B he
  have prod : absNorm A * absNorm B = p^2 := by rw [← map_mul, ← he, hn]
  rw [Ideal.isUnit_iff, Ideal.isUnit_iff, ← absNorm_eq_one_iff, ← absNorm_eq_one_iff]
  obtain ⟨i, hi, ea⟩ := (Nat.dvd_prime_pow hp).mp (show absNorm A ∣ p^2 from ⟨_,prod.symm⟩)
  interval_cases i
  · exact Or.inl (by simpa using ea)
  · rw [pow_one] at ea
    have card : Nat.card (R ⧸ A) = p := by rw [← absNorm_eq_natCard, ea]
    have := (Nat.card_pos_iff.mp (by rw [card];exact hp.pos : 0 < Nat.card (R ⧸ A))).2
    let _ := Fintype.ofFinite (R ⧸ A)
    rw [Nat.card_eq_fintype_card] at card
    let e := ZMod.ringEquivOfPrime (R ⧸ A) hp card
    have ha : π ∈ A := (span_singleton_le_iff_mem _).mp (by rw [he];exact Ideal.mul_le_left)
    exact (test (e.symm.toRingHom.comp (Ideal.Quotient.mk A))
      (show e.symm (Ideal.Quotient.mk A π) = 0 by rw [Quotient.eq_zero_iff_mem.mpr ha, map_zero])).elim
  · right
    rw [ea] at prod
    exact mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) (by rwa [mul_one])

variable [Ring.HasFiniteQuotients R]

lemma powResidue (hp : Prime π) (x : R) :
    π ∣ x^(absNorm (span {π})) - x := by
  let I := span ({π} : Set R)
  have ih : I.IsPrime := Ideal.isPrime_of_prime (prime_span_singleton_iff.mpr hp)
  have nz : I ≠ ⊥ := by simpa [I] using hp.ne_zero
  have : I.IsMaximal := ih.isMaximal nz
  let _ := Ideal.Quotient.field I
  have card : Nat.card (R ⧸ I) = absNorm I := (absNorm_eq_natCard I).symm
  have : Finite (R ⧸ I) := (Nat.card_pos_iff.mp (card.symm ▸ absNorm_pos_of_nonZeroDivisors
    (⟨I, mem_nonZeroDivisors_of_ne_zero nz⟩))).2
  let _ := Fintype.ofFinite (R ⧸ I)
  rw [Nat.card_eq_fintype_card] at card
  apply mem_span_singleton.mp
  apply (Ideal.Quotient.eq (I := I)).mp
  rw [map_pow, ← card, FiniteField.pow_card]

lemma unitPower (hp : Prime π) {m : ℕ} (size : absNorm (span {π}) = m+1)
    {x : R} (hx : ¬π ∣ x) : π ∣ x^m-1 := by
  have h := powResidue hp x
  rw [size, pow_succ, ← sub_one_mul] at h
  exact (hp.dvd_or_dvd h).resolve_right hx

omit [IsDedekindDomain R] [Infinite R] [Ring.HasFiniteQuotients R] in
lemma liftPower {x : R} (three : π ∣ (3:R)) (h : π ∣ x-1) : π^2 ∣ x^3-1 := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,hz⟩ := three
  rw [sub_eq_iff_eq_add.mp hy]
  refine ⟨z*y + 3*y^2 + π*y^3, ?_⟩
  linear_combination π*y*hz

omit [IsDedekindDomain R] [Infinite R] [Ring.HasFiniteQuotients R] in
/-- If all units raised to 3m are trivial at depth k, every unit norm
admitting a cube residue has order dividing m there. -/
theorem power {m k : ℕ} (hp : Prime π) (hk : k ≠ 0) (hn : ¬π ∣ n)
    (period : ∀ x : R, ¬π ∣ x → π^k ∣ x^(3*m)-1)
    (h : Shadow π n k) : π^k ∣ n^m-1 := by
  obtain ⟨a,d,hd,eq⟩ := h
  have ha : ¬π ∣ a := by
    intro bad
    have H := (dvd_sub_left (dvd_pow bad (by decide : 3 ≠ 0))).mp
      (dvd_trans (dvd_pow_self π hk) eq)
    exact (hp.dvd_or_dvd H).elim (fun k => hd (hp.dvd_of_dvd_pow k)) hn
  let f := Ideal.Quotient.mk (span ({π^k} : Set R))
  have lift (x y : R) : π^k ∣ x-y ↔ f x = f y := by
    rw [← mem_span_singleton, ← Ideal.Quotient.eq]
  have e := (lift _ _).mp eq
  have u := (lift _ _).mp (period a ha)
  have v := (lift _ _).mp (period d hd)
  apply (lift _ _).mpr
  rw [pow_mul] at u v
  have E := congrArg (fun z => z^m) e
  rw [map_mul, mul_pow, ← map_pow, ← map_pow, ← map_pow, u, v, map_one, one_mul] at E
  simpa only [map_one] using E

variable [WfDvdMonoid R]
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra R K] [IsFractionRing R K]
variable {s t u : R}

/-- The residue field has size 3m+1. -/
theorem tamePower {m : ℕ}
    (C : CubicBasis K L (algebraMap R K (π*s)) (algebraMap R K (π*t)) (algebraMap R K (π*u)))
    (hp : Prime π) (hu : ¬π ∣ u) (size : absNorm (span {π}) = 3*m+1)
    (x : L) (hx : Algebra.norm K x = algebraMap R K n) (hn : ¬π ∣ n) :
    π ∣ n^m-1 := by
  have H := firstDigit C hp hu x hx
  simpa only [pow_one] using power hp (by decide : 1 ≠ 0) hn
    (fun _ nz => by rw [pow_one];exact unitPower hp size nz) H

/-- At residue cardinality three, the linear terms cancel at depth two
provided the scaled coefficients satisfy the two displayed congruences. -/
theorem wildPower
    (C : CubicBasis K L (algebraMap R K (π*s)) (algebraMap R K (π*t)) (algebraMap R K (π*u)))
    (hp : Prime π) (hu : ¬π ∣ u) (size : absNorm (span {π}) = 3)
    (ht : π ∣ t) (hs : π ∣ s+u)
    (x : L) (hx : Algebra.norm K x = algebraMap R K n) (hn : ¬π ∣ n) :
    π^2 ∣ n^2-1 := by
  have three : π ∣ (3:R) := by
    have H := absNorm_mem (span ({π} : Set R))
    rw [size] at H
    exact mem_span_singleton.mp (by simpa using H)
  have H := secondDigit C hp hu three ht hs (fun a => by
    simpa [size] using powResidue hp a) x hx hn
  apply power hp (by decide : 2 ≠ 0) hn _ H
  intro a ha
  have h := liftPower three (unitPower (m := 2) hp size ha)
  rw [← pow_mul] at h
  exact h
end Adynatos.LocalNorm
