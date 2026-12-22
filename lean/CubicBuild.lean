import CubicRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.NumberField.Basic

/-! Certify cubic extensions by residue tests, adjoin their roots, and
identify a power basis for a given root in a field of the correct degree. -/
namespace Adynatos.LocalNorm
open NumberField Polynomial Module
set_option maxHeartbeats 1400000

noncomputable def poly3 {R : Type} [CommRing R] (s t u : R) : R[X] :=
  X^3 - (C s * X^2 - C t * X + C u)

variable {K : Type} [Field K]
theorem poly3_degree (s t u : K) : (poly3 s t u).natDegree = 3 := by
  unfold poly3
  compute_degree!

theorem poly3_monic (s t u : K) : (poly3 s t u).Monic := by
  unfold poly3
  exact monic_X_pow_sub (by compute_degree!)

/-- A root in the fraction field would be integral, so could be tested
using any map out of the integrally closed base ring. -/
theorem irreducibleResidue {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra R K] [IsFractionRing R K] {k : Type} [CommRing k]
    (s t u : R) (f : R →+* k)
    (test : ∀ i : k, i^3 ≠ f s * i^2 - f t * i + f u) :
    Irreducible (poly3 (algebraMap R K s) (algebraMap R K t) (algebraMap R K u)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [poly3_degree];decide)
  intro x hx
  have int : IsIntegral R x := by
    refine ⟨poly3 s t u,monic_X_pow_sub (by compute_degree!),?_⟩
    simpa [poly3,IsRoot] using hx
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral int
  have eq : y^3 = s*y^2 - t*y + u := by
    apply IsFractionRing.injective R K
    simpa [poly3,IsRoot,sub_eq_zero] using hx
  apply test (f y)
  rw [← map_pow,eq]
  simp

theorem cubicOfRoot {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F]
    {s t u : K} (irr : Irreducible (poly3 s t u)) (x : F)
    (eq : x^3 = algebraMap K F s * x^2 - algebraMap K F t * x + algebraMap K F u)
    (rank : finrank K F = 3) : ∃ B : CubicBasis K F s t u, B.basis 1 = x := by
  have ev : aeval x (poly3 s t u) = 0 := by simp [poly3,eq]
  have deg : (minpoly K x).natDegree = 3 := by
    rw [← minpoly.eq_of_irreducible_of_monic irr ev (poly3_monic s t u),poly3_degree]
  have h : LinearIndependent K (fun i : Fin 3 => x^i.val) := by
    rw [← deg]
    exact linearIndependent_pow x
  let B := basisOfLinearIndependentOfCardEqFinrank h (by rw [Fintype.card_fin,rank])
  have he (i : Fin 3) : B i = x^i.val := by simp [B]
  refine ⟨⟨B,?_,?_,?_⟩,?_⟩ <;> simp [he,eq]

theorem eval_poly3 {F : Type} [Field F] [Algebra K F] (s t u : K) (x : F) :
    aeval x (poly3 s t u) = 0 ↔
      x^3 = algebraMap K F s*x^2 - algebraMap K F t*x + algebraMap K F u := by
  simp [poly3,sub_eq_zero]

/-- Discharge an auxiliary field without adding an existence axiom. -/
theorem withCubic [NumberField K] {s t u : K} {goal : Prop}
    (irr : Irreducible (poly3 s t u))
    (next : ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      CubicBasis K F s t u → goal) : goal := by
  let p := poly3 s t u
  let : Fact (Irreducible p) := ⟨irr⟩
  let B := AdjoinRoot.powerBasis (show p ≠ 0 from irr.ne_zero)
  let : Module.Finite K (AdjoinRoot p) := B.finite
  let : NumberField (AdjoinRoot p) := NumberField.of_module_finite K _
  have rank : finrank K (AdjoinRoot p) = 3 :=
    B.finrank.trans ((AdjoinRoot.powerBasis_dim _).trans (poly3_degree s t u))
  have ev : aeval (AdjoinRoot.root p) p = 0 := by
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  have eq : (AdjoinRoot.root p)^3 = algebraMap K _ s * (AdjoinRoot.root p)^2 -
      algebraMap K _ t * AdjoinRoot.root p + algebraMap K _ u := by
    exact (eval_poly3 s t u _).mp ev
  obtain ⟨C,_⟩ := cubicOfRoot irr (AdjoinRoot.root p) eq rank
  exact next _ C

theorem mapCubic {F L : Type} [Field F] [Field L] [Algebra K L] [Algebra K F]
    {s t u : K} (irr : Irreducible (poly3 s t u)) (B : CubicBasis K L s t u)
    (x : F) (eq : x^3 = algebraMap K F s*x^2 - algebraMap K F t*x + algebraMap K F u) :
    ∃ f : L →ₐ[K] F, f (B.basis 1) = x := by
  have root : aeval B.power.gen (poly3 s t u) = 0 :=
    (eval_poly3 s t u _).mpr (by simpa only [CubicBasis.power, B.square] using B.rel)
  have he : aeval x (minpoly K B.power.gen) = 0 := by
    rw [← minpoly.eq_of_irreducible_of_monic irr root (poly3_monic s t u)]
    exact (eval_poly3 s t u _).mpr eq
  exact ⟨B.power.lift x he,B.power.lift_gen x he⟩
theorem overQ {s t u : ℚ} {goal : Prop} (irr : Irreducible (poly3 s t u))
    (next : ∀ (F : Type) [Field F] [NumberField F], CubicBasis ℚ F s t u → goal) : goal := by
  apply withCubic irr
  intro F _ _
  let canonical : Algebra ℚ F := inferInstance
  intro h
  have e : h = canonical := Subsingleton.elim _ _
  subst h
  exact next _

end Adynatos.LocalNorm
