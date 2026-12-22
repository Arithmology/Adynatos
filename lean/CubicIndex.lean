import NormBasis
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Discriminant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Adynatos.LocalNorm
open Module Matrix NumberField
variable {K : Type*} [Field K] [NumberField K]

/-- Replacing one column by an algebraic integer multiplies the discriminant
by the square of that coordinate. No integral basis is assumed. -/
theorem indexSquare {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Basis ι ℚ K)
    (integral : ∀ i, IsIntegral ℤ (B i)) (x : 𝓞 K) (j : ι) :
    IsIntegral ℤ ((B.repr (x:K) j)^2 * Algebra.discr ℚ B) := by
  let v : ι → K := Function.update (⇑B) j (x:K)
  have ih : ∀ i, IsIntegral ℤ (v i) := by
    intro i
    by_cases h : i = j
    · subst i; simpa [v] using (show IsIntegral ℤ (x:K) from x.property)
    · simpa [v,h] using integral i
  have H := Algebra.discr_isIntegral ℚ ih
  have e := Algebra.discr_of_matrix_vecMul (⇑B) (B.toMatrix v)
  rw [B.toMatrix_map_vecMul] at e
  rw [e] at H
  unfold v at H
  rwa [B.toMatrix_update, B.toMatrix_self, ← cramer_apply, cramer_one] at H

def delta {R : Type*} [CommRing R] (s t u : R) :=
  s^2*t^2 - 4*t^3 - 4*s^3*u - 27*u^2 + 18*s*t*u

section Trace
variable {E F : Type*} [Field E] [Field F] [Algebra E F]
variable {s t u : E} (B : CubicBasis E F s t u)

theorem CubicBasis.trace_vec (a b c : E) :
    Algebra.trace E F (B.vec a b c) = 3*a + s*b + (s^2-2*t)*c := by
  have two : B.vec a b c * B.basis 2 =
      B.vec (u*(b+s*c)) (u*c-t*(b+s*c)) (a-t*c+s*(b+s*c)) := by
    rw [B.square, sq, ← mul_assoc, shift, shift]
  rw [Algebra.trace_eq_matrix_trace B.basis, Matrix.trace_fin_three]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, two, B.shift, B.one, mul_one]
  simp [vec, Basis.repr_self]
  ring

set_option maxHeartbeats 1000000 in
theorem CubicBasis.discriminant :
    Algebra.discr E B.basis = delta s t u := by
  let g := B.basis 1
  let tr := Algebra.trace E F
  have v0 : B.vec 1 0 0 = 1 := by simp [vec, B.one]
  have v1 : B.vec 0 1 0 = g := by simp [vec, g]
  have v2 : B.vec 0 0 1 = g^2 := by simp [vec, g, B.square]
  have t0 : tr 1 = 3 := by rw [← v0, trace_vec];ring
  have t1 : tr g = s := by rw [← v1, trace_vec];ring
  have t2 : tr (g^2) = s^2-2*t := by rw [← v2, trace_vec];ring
  have t3 : tr (g^3) = s^3-3*s*t+3*u := by
    rw [pow_succ,← v2]
    change tr (B.vec 0 0 1 * B.basis 1) = _
    rw [shift,trace_vec];ring
  have t4 : tr (g^4) = s^4-4*s^2*t+2*t^2+4*s*u := by
    rw [pow_succ, pow_succ g 2, ← v2]
    change tr (B.vec 0 0 1 * B.basis 1 * B.basis 1) = _
    rw [shift,shift,trace_vec];ring
  have e2 : g*g = g^2 := (sq _).symm
  have e3 : g*g^2 = g^3 := by ring
  have f3 : g^2*g = g^3 := by ring
  have e4 : g^2*g^2 = g^4 := by ring
  rw [Algebra.discr_def, Matrix.det_fin_three]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, B.one, B.square,
    one_mul, mul_one]
  change tr 1 * tr (g*g) * tr (g^2*g^2) - tr 1 * tr (g*g^2) * tr (g^2*g) -
    tr g * tr g * tr (g^2*g^2) + tr g * tr (g*g^2) * tr (g^2) +
    tr (g^2) * tr g * tr (g^2*g) - tr (g^2) * tr (g*g) * tr (g^2) = _
  rw [e2,e3,f3,e4,t0,t1,t2,t3,t4]
  unfold delta
  ring
end Trace

/-- Every possible index prime must be tested. The norm condition is
sufficient, and failure is inconclusive. -/
def IndexTest (s t u : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ)^2 ∣ delta s t u → ∀ a b c : ℤ,
    (p:ℤ)^3 ∣ form s t u a b c → (p:ℤ) ∣ a ∧ (p:ℤ) ∣ b ∧ (p:ℤ) ∣ c

private lemma denominator {q : ℚ} {D d a : ℤ}
    (hi : IsIntegral ℤ (q^2 * (D:ℚ))) (eq : (a:ℚ) = d*q) :
    d^2 ∣ a^2 * D := by
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨z,?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  change (z : ℚ) = _ at hz
  rw [hz,eq]
  ring

variable {s t u : ℤ}

private lemma removePrime {p : ℕ} (hp : p.Prime) (test : IndexTest s t u)
    {d a b c : ℤ} (dvd : (p:ℤ) ∣ d)
    (indices : d^2 ∣ a^2 * delta s t u ∧ d^2 ∣ b^2 * delta s t u ∧ d^2 ∣ c^2 * delta s t u)
    (norm : d^3 ∣ form s t u a b c) : (p:ℤ) ∣ a ∧ (p:ℤ) ∣ b ∧ (p:ℤ) ∣ c := by
  have P : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  by_cases h : (p:ℤ)^2 ∣ delta s t u
  · exact test p hp h a b c (dvd_trans (pow_dvd_pow_of_dvd dvd 3) norm)
  have reduce (x : ℤ) (hx : d^2 ∣ x^2 * delta s t u) : (p:ℤ) ∣ x := by
    by_contra e
    apply h
    rw [mul_comm] at hx
    exact P.pow_dvd_of_dvd_mul_right 2 (fun z => e (P.dvd_of_dvd_pow z))
      (dvd_trans (pow_dvd_pow_of_dvd dvd 2) hx)
  exact ⟨reduce _ indices.1, reduce _ indices.2.1, reduce _ indices.2.2⟩

theorem integralCoordinates (B : CubicBasis ℚ K s t u)
    (generator : IsIntegral ℤ (B.basis 1)) (test : IndexTest s t u) (x : 𝓞 K) :
    ∃ a b c : ℤ, B.vec a b c = (x:K) := by
  have integ : ∀ i, IsIntegral ℤ (B.basis i) := by
    intro i
    fin_cases i
    · change IsIntegral ℤ (B.basis 0)
      rw [B.one];exact isIntegral_one
    · exact generator
    · change IsIntegral ℤ (B.basis 2)
      rw [B.square]; exact generator.pow _
  obtain ⟨a,b,c,d,hd,he⟩ := B.clearCoordinates (R := ℤ) (x:K)
  change B.vec a b c = algebraMap ℚ K (d:ℚ) * (x:K) at he
  induction d using (wellFounded_dvdNotUnit (α := ℤ)).induction generalizing a b c with
  | h d ih =>
    by_cases h : IsUnit d
    · rcases Int.isUnit_iff.mp h with rfl|rfl
      · exact ⟨a,b,c,by simpa using he⟩
      · refine ⟨-a,-b,-c,?_⟩
        simp only [CubicBasis.vec,Algebra.smul_def,map_intCast] at he ⊢
        push_cast at he ⊢
        linear_combination -he
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show d.natAbs ≠ 1 by
      intro hx;apply h;rw [Int.isUnit_iff];omega)
    have dvd := Int.natCast_dvd.mpr pd
    have norm : d^3 ∣ form s t u a b c := by
      refine ⟨Algebra.norm ℤ x,?_⟩
      have hh := B.norm_scaled _ _ _ (d:ℚ) (x:K) (by simpa using he)
      apply Int.cast_injective (α := ℚ)
      simpa [form,Algebra.coe_norm_int] using hh
    have all (i : Fin 3) (z : ℤ) (hz : (z:ℚ) = d * B.basis.repr (x:K) i) :
        d^2 ∣ z^2 * delta s t u := by
      apply denominator _ hz
      have h := indexSquare B.basis integ x i
      rw [B.discriminant] at h
      simpa [delta] using h
    have E : B.basis.repr (B.vec a b c) = (d:ℚ) • B.basis.repr (x:K) := by
      rw [he, ← map_smul, Algebra.smul_def]
    have indices : d^2 ∣ a^2 * delta s t u ∧ d^2 ∣ b^2 * delta s t u ∧ d^2 ∣ c^2 * delta s t u := by
      refine ⟨all 0 a ?_,all 1 b ?_,all 2 c ?_⟩
      · simpa [CubicBasis.vec] using DFunLike.congr_fun E 0
      · simpa [CubicBasis.vec] using DFunLike.congr_fun E 1
      · simpa [CubicBasis.vec] using DFunLike.congr_fun E 2
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ := removePrime hp test dvd indices norm
    obtain ⟨d,rfl⟩ := dvd
    have hn := right_ne_zero_of_mul hd
    have P : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
    apply ih d ⟨hn,p,P.not_isUnit,mul_comm _ _⟩ (a := a) (b := b) (c := c) hn
    simp only [CubicBasis.vec,Algebra.smul_def,map_intCast] at he ⊢
    push_cast at he ⊢
    apply mul_left_cancel₀ (show (p:K) ≠ 0 by exact_mod_cast hp.ne_zero)
    linear_combination he

/-- An invertible change modulo p to an Eisenstein norm form rules out p
in the index. The displayed norm and recovery identities are checked in R. -/
theorem byChange {p : ℕ} (hp : p.Prime) {A B C : ℤ}
    (hn : (p:ℤ)^3 ∣ form s t u A B C)
    (S T U D a b c : ℤ) (hu : ¬(p:ℤ) ∣ U) (hd : ¬(p:ℤ) ∣ D)
    (eq : form (p*S) (p*T) (p*U) a b c = D^3 * form s t u A B C)
    (recover : ∀ q : ℤ, q ∣ a → q ∣ b → q ∣ c →
      q ∣ D*A ∧ q ∣ D*B ∧ q ∣ D*C) : (p:ℤ) ∣ A ∧ (p:ℤ) ∣ B ∧ (p:ℤ) ∣ C := by
  have P : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  obtain ⟨i,j,k⟩ := cancelStep (s := S) (t := T) P hu
    (show (p:ℤ)^3 ∣ form (p*S) (p*T) (p*U) a b c by rw [eq]; exact dvd_mul_of_dvd_right hn _)
  obtain ⟨x,y,z⟩ := recover p i j k
  exact ⟨(P.dvd_or_dvd x).resolve_left hd, (P.dvd_or_dvd y).resolve_left hd,
    (P.dvd_or_dvd z).resolve_left hd⟩

theorem linearRecovery {q x a b c : ℤ} (ha : q ∣ a) (hb : q ∣ b) (hc : q ∣ c)
    (r s t : ℤ) (eq : x = r*a+s*b+t*c) : q ∣ x := by
  rw [eq]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _))
    (dvd_mul_of_dvd_right hc _)

theorem indexPrimes (bound : ℕ)
    (le : delta s t u ≠ 0 ∧ (delta s t u).natAbs < (bound+1)^2) {p : ℕ}
    (e : (p:ℤ)^2 ∣ delta s t u) : p ≤ bound := by
  have h : p^2 ∣ (delta s t u).natAbs := by
    apply Int.natCast_dvd.mp
    simpa using e
  have H := Nat.le_of_dvd (Int.natAbs_pos.mpr le.1) h
  by_contra! h
  exact (not_le_of_gt le.2) ((Nat.pow_le_pow_left h 2).trans H)

end Adynatos.LocalNorm
