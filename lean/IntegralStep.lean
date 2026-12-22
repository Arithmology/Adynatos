import DiscrBound
namespace Adynatos.ClassCoverage
open NumberField Module Matrix
variable {F ι : Type*} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

/-- Replace a column of an integral lattice by an algebraic integer.
Only the coefficient in the replaced direction matters. -/
theorem enlarge (B : Basis ι ℚ F) (int : ∀ i, IsIntegral ℤ (B i))
    (i : ι) (x : F) (hx : IsIntegral ℤ x) (q : ℚ)
    (coef : q * B.repr x i = 1) :
    ∃ C : Basis ι ℚ F, (∀ j, IsIntegral ℤ (C j)) ∧
      (∀ j, j ≠ i → C j = B j) ∧ Algebra.discr ℚ B = q^2 * Algebra.discr ℚ C := by
  let v : ι → F := Function.update (⇑B) i x
  have det : (B.toMatrix v).det = B.repr x i := by
    unfold v
    rw [B.toMatrix_update,B.toMatrix_self,← cramer_apply,cramer_one]
    rfl
  have ok : IsUnit (B.det v) := by
    rw [Basis.det_apply,det,isUnit_iff_ne_zero]
    exact right_ne_zero_of_mul (coef.symm ▸ one_ne_zero : q * B.repr x i ≠ 0)
  obtain ⟨li,sp⟩ := B.is_basis_iff_det.mpr ok
  let C := Basis.mk li sp.ge
  have eq : ⇑C = v := funext (Basis.mk_apply li sp.ge)
  have old (j : ι) (h : j ≠ i) : C j = B j := by rw [eq];simp [v,h]
  refine ⟨C,?_,old,?_⟩
  · intro j
    by_cases h : j = i
    · subst j;rw [eq];simpa [v] using hx
    · rw [old j h];exact int j
  · have H := Algebra.discr_of_matrix_vecMul (⇑B) (B.toMatrix v)
    rw [B.toMatrix_map_vecMul,det] at H
    rw [eq,H,← mul_assoc,← mul_pow,coef,one_pow,one_mul]

end Adynatos.ClassCoverage
