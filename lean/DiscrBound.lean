import ClassCoverage
import CubicIndex

namespace Adynatos.ClassCoverage
open NumberField Module
variable {K : Type*} [Field K] [NumberField K]

/-- Every rational basis of integral elements supplies an upper bound,
without the need to know the index of the order it generates. -/
theorem discBound {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Basis ι ℚ K)
    (integral : ∀ i, IsIntegral ℤ (B i)) (d : ℤ)
    (disc : Algebra.discr ℚ B = (d:ℚ)) : (discr K).natAbs ≤ d.natAbs := by
  classical
  let e := B.indexEquiv (integralBasis K)
  let V := B.reindex e
  have H := Algebra.discr_of_matrix_vecMul (⇑(integralBasis K)) ((integralBasis K).toMatrix V)
  rw [Basis.toMatrix_map_vecMul,← coe_discr] at H
  have dv : Algebra.discr ℚ V = d := by
    rw [← disc, show (⇑V) = B ∘ e.symm from Basis.coe_reindex _ _,Algebra.discr_reindex]
  rw [dv] at H
  have int : IsIntegral ℤ ((integralBasis K).toMatrix V).det := by
    apply IsIntegral.det
    intro i j
    let x : 𝓞 K := ⟨B (e.symm j),integral _⟩
    rw [Basis.toMatrix_apply,Basis.reindex_apply]
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K x) i)
    rw [integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral int
  rw [← hk,algebraMap_int_eq,Int.coe_castRingHom] at H
  refine Int.natAbs_le_of_dvd_ne_zero ⟨k^2,?_⟩ ?_
  · rw [mul_comm];exact_mod_cast H
  · intro hd
    apply Algebra.discr_not_zero_of_basis ℚ B
    rw [disc,hd,Int.cast_zero]


open Adynatos.LocalNorm
theorem cubicBound {s t u : ℚ} (B : CubicBasis ℚ K s t u) (int : IsIntegral ℤ (B.basis 1))
    (d : ℤ) (disc : delta s t u = (d:ℚ)) {m : ℕ}
    (test : ∀ i : Fin 2, (400^i.val * Nat.factorial 3)^2 * d.natAbs <
      ((m+1) * 314^i.val * 3^3)^2) :
    minkowskiNormBound K < (m:ℝ)+1 := by
  have degree : finrank ℚ K = 3 := by rw [finrank_eq_card_basis B.basis,Fintype.card_fin]
  have r := InfinitePlace.card_add_two_mul_card_eq_rank K
  let i : Fin 2 := ⟨InfinitePlace.nrComplexPlaces K,by omega⟩
  have each (j : Fin 3) : IsIntegral ℤ (B.basis j) := by
    fin_cases j
    · simp [B.one]; exact isIntegral_one
    · exact int
    · simpa [B.square] using int.pow 2
  exact cutoff degree (show InfinitePlace.nrComplexPlaces K = i.val from rfl)
    (discBound B.basis each d (B.discriminant.trans disc)) (test i)

end Adynatos.ClassCoverage
