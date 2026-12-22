import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Discriminant
import Mathlib.NumberTheory.NumberField.Norm

namespace Adynatos
open Algebra NumberField

variable {S L k : Type*} [CommRing S] [Field L] [Field k]

/-- A fixed denominator maps the entire larger ring into the order.
Only the image of this denominator needs to be invertible. -/
theorem extendResidue {A : Subring L} (i : S →+* L) (g : A →+* k)
    (D : A) (unit : g D ≠ 0) (clear : ∀ x, (D:L) * i x ∈ A) :
    ∃ φ : S →+* k, ∀ (x : S) (a : A), i x = (a:L) → φ x = g a := by
  let m (x : S) : A := ⟨(D:L)*i x, clear x⟩
  let f (x : S) := g (m x) / g D
  have agrees (x : S) (a : A) (h : i x = (a:L)) : f x = g a := by
    have e : m x = a*D := Subtype.ext (by change (D:L)*i x = (a:L)*D;rw [h,mul_comm])
    exact (div_eq_iff unit).mpr (by rw [e,map_mul])
  refine ⟨{ toFun := f, map_zero' := agrees 0 0 (map_zero i) |>.trans (map_zero g)
            map_one' := agrees 1 1 (map_one i) |>.trans (map_one g)
            map_add' := ?_, map_mul' := ?_ },agrees⟩
  · intro x y
    have mul : m (x*y)*D = m x * m y := Subtype.ext (by simp [m]; ring)
    unfold f
    rw [div_mul_div_comm, ← map_mul, ← mul, map_mul, mul_div_mul_right _ _ unit]
  · intro x y
    have add : m (x+y) = m x + m y := Subtype.ext (by simp [m,mul_add])
    simp only [f,add,map_add,add_div]

section Root
variable {K R : Type*} [Field K] [Algebra K L] [Algebra.IsSeparable K L]
variable [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra R K] [IsFractionRing R K]
variable [Algebra R S] [Algebra R L] [Algebra S L] [IsScalarTower R K L] [IsScalarTower R S L]
variable [Module.IsTorsionFree R L]

omit [IsDomain R] [Algebra R S] [IsScalarTower R S L] [Module.IsTorsionFree R L] in
/-- At every prime avoiding the relative discriminant, the chosen evaluation
on the simple order extends to all algebraic integers in the extension. -/
private theorem extendRelative (int : ∀ z : S, IsIntegral R (algebraMap S L z))
    (B : PowerBasis K L) (hint : IsIntegral R B.gen)
    (g : (Algebra.adjoin R ({B.gen} : Set L)).toSubring →+* k)
    (D : (Algebra.adjoin R ({B.gen} : Set L)).toSubring)
    (hD : (D:L) = algebraMap K L (Algebra.discr K B.basis)) (unit : g D ≠ 0) :
    ∃ φ : S →+* k, ∀ (x : S) (a : (Algebra.adjoin R ({B.gen} : Set L)).toSubring),
      algebraMap S L x = (a:L) → φ x = g a := by
  refine extendResidue (algebraMap S L) g D unit fun x => ?_
  rw [hD, ← Algebra.smul_def]
  have : Module.Finite K L := Module.Finite.of_basis B.basis
  exact Algebra.discr_mul_isIntegral_mem_adjoin K (B := B) hint (int x)

/-- Prescribe both the base evaluation and a root of the actual relative
minimal polynomial. No unramifiedness over the rational prime is required. -/
theorem liftRoot (int : ∀ z : S, IsIntegral R (algebraMap S L z))
    (B : PowerBasis K L) (x : S) (hx : algebraMap S L x = B.gen)
    (f : R →+* k) (r : k)
    (hr : Polynomial.eval₂ f r (minpoly R B.gen) = 0)
    (d : R) (hd : algebraMap R K d = Algebra.discr K B.basis) (unit : f d ≠ 0) :
    ∃ φ : S →+* k, (∀ a, φ (algebraMap R S a) = f a) ∧ φ x = r := by
  let _ : Algebra R k := f.toAlgebra
  have hint : IsIntegral R B.gen := hx ▸ int x
  let A := Algebra.adjoin R ({B.gen} : Set L)
  let C := Algebra.adjoin.powerBasis' hint
  have hc : Polynomial.aeval r (minpoly R C.gen) = 0 := by
    rw [← Algebra.adjoin.powerBasis'_minpoly_gen hint,Polynomial.aeval_def]
    exact hr
  let g : A →ₐ[R] k := C.lift r hc
  have comm (a : R) : g (algebraMap R A a) = f a := g.commutes a
  have comm' (a : R) : ((algebraMap R A a):L) = algebraMap R L a := by
    rw [← Subalgebra.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  obtain ⟨φ,hφ⟩ := extendRelative int B hint g.toRingHom (algebraMap R A d)
    (by rw [comm',IsScalarTower.algebraMap_apply R K L,← hd])
    (by change g _ ≠ 0; rw [comm];exact unit)
  refine ⟨φ,fun a => ?_,?_⟩
  · refine (hφ _ (algebraMap R A a) ?_).trans (comm a)
    rw [comm', IsScalarTower.algebraMap_apply R S L]
  · refine (hφ x C.gen ?_).trans (C.lift_gen r hc)
    rw [hx, Algebra.adjoin.powerBasis'_gen hint]

end Root

variable {K : Type*} [Field K] [NumberField K] [NumberField L] [Algebra K L]

theorem degreeOne {p : ℕ} [Fact p.Prime] (φ : 𝓞 L →+* ZMod p) :
    (RingHom.ker φ).IsPrime ∧ Ideal.absNorm (RingHom.ker φ) = p := by
  have : Infinite (𝓞 L) := Infinite.of_injective (Nat.cast : ℕ → 𝓞 L) Nat.cast_injective
  refine ⟨RingHom.ker_isPrime φ,?_⟩
  let e := RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective φ)
  rw [Ideal.absNorm_eq_natCard, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

open Ideal

private theorem maximal_of_norm {p : ℕ} [Fact p.Prime] {I : Ideal (𝓞 K)}
    (sz : absNorm I = p) : I.IsMaximal := by
  have hp := isPrime_of_irreducible_absNorm (I := I)
    (by rw [sz];exact (Nat.prime_iff.mp (Fact.out : p.Prime)).irreducible)
  apply hp.isMaximal
  intro e
  rw [e,absNorm_bot] at sz
  exact (Fact.out : p.Prime).ne_zero sz.symm

/-- A degree-one prime projects to the kernel of the restricted evaluation. -/
theorem normKernel {p : ℕ} [Fact p.Prime] (φ : 𝓞 L →+* ZMod p)
    (f : 𝓞 K →+* ZMod p) (h : ∀ a, φ (algebraMap (𝓞 K) (𝓞 L) a) = f a) :
    relNorm (𝓞 K) (RingHom.ker φ) = RingHom.ker f := by
  have sz : absNorm (relNorm (𝓞 K) (RingHom.ker φ)) = p := by
    rw [absNorm_relNorm,(degreeOne φ).2]
  apply (maximal_of_norm sz).eq_of_le (RingHom.ker_isPrime f).ne_top
  intro a ha
  have H := relNorm_le_comap (𝓞 K) (RingHom.ker φ) ha
  change φ (algebraMap (𝓞 K) (𝓞 L) a) = 0 at H
  rw [h] at H
  exact H

/-- Membership and absolute norm p single out the ideal without choosing
a global system of generators or assuming a trivial class group. -/
theorem normKernelGenerator {p : ℕ} [Fact p.Prime] (φ : 𝓞 L →+* ZMod p) (z : 𝓞 K)
    (hz : (Algebra.norm ℤ z).natAbs = p)
    (e : φ (algebraMap (𝓞 K) (𝓞 L) z) = 0) :
    relNorm (𝓞 K) (RingHom.ker φ) = span {z} := by
  let f := φ.comp (algebraMap (𝓞 K) (𝓞 L))
  rw [normKernel φ f (fun _ => rfl)]
  have he : absNorm (span {z}) = p := by rw [absNorm_span_singleton,hz]
  exact ((maximal_of_norm he).eq_of_le (RingHom.ker_isPrime f).ne_top
    (span_singleton_le_iff_mem _ |>.mpr e)).symm

end Adynatos
