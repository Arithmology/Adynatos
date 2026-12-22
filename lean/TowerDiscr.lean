import DiscrBound
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace Adynatos.ClassCoverage
open NumberField Module Matrix
open scoped Kronecker
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [Algebra ℚ K] [Algebra ℚ F]
  [IsScalarTower ℚ K F]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A relative trace matrix defined over the rational base gives a product
formula. No integral basis of the compositum is needed. -/
theorem tensorDiscr (A : Basis ι ℚ K) (B : Basis κ K F)
    (M : Matrix κ κ ℚ) (tr : ∀ i j, Algebra.trace K F (B i * B j) = algebraMap ℚ K (M i j)) :
    Algebra.discr ℚ (A.smulTower B) =
      (Algebra.discr ℚ A)^(Fintype.card κ) * M.det^(Fintype.card ι) := by
  have H : Algebra.traceMatrix ℚ (A.smulTower B) = Algebra.traceMatrix ℚ A ⊗ₖ M := by
    ext ⟨i,u⟩ ⟨j,v⟩
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      Basis.smulTower_apply, kronecker_apply]
    rw [← Algebra.trace_trace_of_basis A B,smul_mul_assoc,mul_smul_comm,
      map_smul (Algebra.trace K F),map_smul (Algebra.trace K F),tr]
    rw [smul_eq_mul,smul_eq_mul,← mul_assoc,mul_comm _ (algebraMap ℚ K _),
        ← Algebra.smul_def,map_smul (Algebra.trace ℚ K),smul_eq_mul,mul_comm]
  rw [Algebra.discr_def,H,det_kronecker,Algebra.discr_def]


open Adynatos.LocalNorm

omit [Algebra ℚ F] [IsScalarTower ℚ K F] in
theorem pureTrace (m : ℚ) (B : CubicBasis K F 0 0 (algebraMap ℚ K m))
    (i j : Fin 3) : Algebra.trace K F (B.basis i * B.basis j) =
      algebraMap ℚ K ((!![3,0,0; 0,0,3*m; 0,3*m,0] : Matrix (Fin 3) (Fin 3) ℚ) i j) := by
  let c := B.basis 1
  let tr := Algebra.trace K F
  have t0 : tr 1 = 3 := by simpa [CubicBasis.vec,B.one,tr] using B.trace_vec 1 0 0
  have t1 : tr c = 0 := by simpa [CubicBasis.vec,tr,c] using B.trace_vec 0 1 0
  have t2 : tr (c^2) = 0 := by simpa [CubicBasis.vec,tr,c,B.square] using B.trace_vec 0 0 1
  have r : c^3 = algebraMap K F (algebraMap ℚ K m) := by simpa [c] using B.rel
  have t3 : tr (c*c^2) = 3*algebraMap ℚ K m := by
    rw [← pow_succ',r,← mul_one (algebraMap K F _),← Algebra.smul_def,map_smul tr,t0]
    simp [mul_comm]
  have t4 : tr (c^2*c^2) = 0 := by
    rw [show c^2*c^2=c^3*c by ring,r,← Algebra.smul_def,map_smul tr,t1,smul_zero]
  have e : c*c = c^2 := (sq _).symm
  have f : c^2*c = c*c^2 := mul_comm _ _
  fin_cases i <;> fin_cases j <;> simp [B.one,B.square,← show c = B.basis 1 from rfl,
    ← show tr = Algebra.trace K F from rfl,e,f,t0,t1,t2,t3,t4,map_ofNat]
  all_goals simpa [map_ofNat] using (map_mul (algebraMap ℚ K) (3:ℚ) m).symm


theorem cubicTowerDiscr {s t u : ℚ} (A : CubicBasis ℚ K s t u)
    (m : ℚ) (B : CubicBasis K F 0 0 (algebraMap ℚ K m)) :
    Algebra.discr ℚ (A.basis.smulTower B.basis) = (delta s t u * (-27*m^2))^3 := by
  rw [tensorDiscr _ _ _ (pureTrace m B),A.discriminant,Fintype.card_fin,Matrix.det_fin_three]
  simp
  ring


section Bound
variable {M : Type*} [Field M] [NumberField M]

/-- Every possible signature is checked. No assumption on real embeddings. -/
theorem allSignatures {n d B : ℕ} (rank : finrank ℚ M = n) (disc : (discr M).natAbs ≤ d)
    (test : ∀ i : Fin (n/2+1), (400^i.val * n.factorial)^2 * d <
      ((B+1)*314^i.val*n^n)^2) :
    minkowskiNormBound M < (B:ℝ)+1 := by
  have r := InfinitePlace.card_add_two_mul_card_eq_rank M
  exact cutoff rank (rfl : InfinitePlace.nrComplexPlaces M = _) disc
    (test ⟨InfinitePlace.nrComplexPlaces M,by omega⟩)

variable {N : Type*} [Field N] [NumberField N] [Algebra M N]

/-- A raw integral product basis always suffices for a first bound.
A smaller bound needs an additional index certificate. -/
theorem productBound {s t u : ℚ} (A : CubicBasis ℚ M s t u)
    (m : ℚ) (B : CubicBasis M N 0 0 (algebraMap ℚ M m))
    (ha : IsIntegral ℤ (A.basis 1)) (hb : IsIntegral ℤ (B.basis 1))
    (d : ℤ) (hd : (delta s t u * (-27*m^2))^3 = (d:ℚ))
    {n : ℕ} (test : ∀ i : Fin 5, (400^i.val * Nat.factorial 9)^2 * d.natAbs <
      ((n+1)*314^i.val*9^9)^2) :
    minkowskiNormBound N < (n:ℝ)+1 := by
  have ea (i : Fin 3) : IsIntegral ℤ (A.basis i) := by
    fin_cases i
    · simp [A.one];exact isIntegral_one
    · exact ha
    · simpa [A.square] using ha.pow 2
  have eb (j : Fin 3) : IsIntegral ℤ (B.basis j) := by
    fin_cases j
    · simp [B.one];exact isIntegral_one
    · exact hb
    · simpa [B.square] using hb.pow 2
  let T := A.basis.smulTower B.basis
  have int (v : Fin 3 × Fin 3) : IsIntegral ℤ (T v) := by
    unfold T
    rw [Basis.smulTower_apply,Algebra.smul_def]
    exact ((ea v.1).map (IsScalarTower.toAlgHom ℤ M N)).mul (eb v.2)
  have gd := discBound T int d ((cubicTowerDiscr A m B).trans hd)
  have deg : finrank ℚ N = 9 := by rw [finrank_eq_card_basis T];decide
  exact allSignatures deg gd test
end Bound

end Adynatos.ClassCoverage
