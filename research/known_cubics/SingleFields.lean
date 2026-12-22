import BaseFields
import Joint
import UnitProofs

namespace Check.Principal
open Adynatos.Pure Adynatos.LocalNorm NumberField Module
variable {K : Type} [Field K] [NumberField K]

theorem rightBasis (B : CubicBasis ℚ K 1 (-3) 3) (w : 𝓞 K) (hw : (w:K) = B.basis 1) :
    ∃ C : CubicBasis ℚ K 0 0 ((10:ℤ):ℚ), ((w^2-w-2:𝓞 K):K) = C.basis 1 := by
  let v : Fin 3 → K := ![B.basis 0,(-2:ℚ) • B.basis 0 - B.basis 1 + B.basis 2,
    B.basis 0 + (4:ℚ) • B.basis 1 - B.basis 2]
  have det : B.basis.det v = -3 := by
    simp [v,Basis.det_apply,Matrix.det_fin_three,Basis.toMatrix_apply,Basis.repr_self]
    norm_num
  obtain ⟨li,sp⟩ := B.basis.is_basis_iff_det.mpr (by rw [det];norm_num)
  let A := Basis.mk li sp.ge
  have one : A 0 = 1 := by simp [A,Basis.mk_apply,v,B.one]
  have eq : ((w^2-w-2:𝓞 K):K) = A 1 := by
    simp [A,Basis.mk_apply,v,B.one,B.square,Algebra.smul_def,map_ofNat,hw]
    ring
  have sq : A 2 = A 1 ^ 2 := by
    rw [← eq,← map_pow]
    have tr := translate w (wRel B w hw) ⟨0,0,1⟩
    simp [evaluate,fromB] at tr
    rw [tr]
    simp [A,Basis.mk_apply,v,B.one,B.square,Algebra.smul_def,map_ofNat,hw]
    ring
  refine ⟨⟨A,one,sq,?_⟩,eq⟩
  have pw : (w^2-w-2)^3 = 10 := by linear_combination (w^3-2*w^2-2*w+6)*(wRel B w hw)
  rw [← eq,← map_pow,pw]
  norm_num [map_ofNat]


private theorem guards {p : ℕ} [Fact p.Prime] (lt : 5 < p) :
    (3:ZMod p) ≠ 0 ∧ ((2:ℤ):ZMod p) ≠ 0 ∧ ((10:ℤ):ZMod p) ≠ 0 := by
  have sm (n : ℕ) (pos : 0 < n) (le : n ≤ 5) : (n:ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt (lt_of_le_of_lt le lt)) (Nat.le_of_dvd pos
      ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have two : (2:ZMod p) ≠ 0 := by simpa using sm 2 (by decide) (by decide)
  have five : (5:ZMod p) ≠ 0 := by simpa using sm 5 (by decide) (by decide)
  refine ⟨by simpa using sm 3 (by decide) (by decide),by simpa using two,?_⟩
  rw [show (10:ℤ) = 2*5 by decide,Int.cast_mul,Int.cast_ofNat,Int.cast_ofNat]
  exact mul_ne_zero two five

theorem adjustLeft (B : CubicBasis ℚ K 0 0 2) (a : 𝓞 K) (ha : (a:K) = B.basis 1)
    (n : ℕ) : Adjusts a 2 n := by
  let D : CubicBasis ℚ K ((0:ℤ):ℚ) ((0:ℤ):ℚ) ((2:ℤ):ℚ) :=
    ⟨B.basis,B.one,B.square,by simpa using B.rel⟩
  intro x _
  obtain ⟨z,hz⟩ := fromBasis D a ha cubicIndex_0_0_2 x
  exact ⟨z,by rw [hz],by rw [← normLeft B a ha,hz]⟩

theorem adjustRight (B : CubicBasis ℚ K 1 (-3) 3) (w : 𝓞 K) (hw : (w:K) = B.basis 1)
    (p : ℕ) (cop : ¬3 ∣ p) : Adjusts (w^2-w-2) 10 p := by
  let D : CubicBasis ℚ K ((1:ℤ):ℚ) (((-3):ℤ):ℚ) ((3:ℤ):ℚ) :=
    ⟨B.basis,B.one,B.square,by simpa using B.rel⟩
  have eq : evaluate w ⟨-2,-1,1⟩ = w^2-w-2 := by simp [evaluate];ring
  rw [← eq]
  refine adjustOrder_1_m3_3_m2_m1_1 K w ?_ (fromBasis D w hw cubicIndex_1_m3_3)
    ?_ (by rw [eq];exact normRight B w hw) p cop
  · rw [wRel B w hw]
    ring
  · intro z
    apply Int.cast_injective (α := ℚ)
    rw [normValue B w hw]
    unfold form
    push_cast
    norm_num

theorem singleLeft (B : CubicBasis ℚ K 0 0 2) (a : 𝓞 K) (ha : (a:K) = B.basis 1) :
    Single 2 := by
  intro p hp lt
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,nz,_⟩ := guards lt
  let D : CubicBasis ℚ K ((0:ℤ):ℚ) ((0:ℤ):ℚ) ((2:ℤ):ℚ) :=
    ⟨B.basis,B.one,B.square,by simpa using B.rel⟩
  refine generatorsOfPrincipal D a ha
    (principalLeft B a ha) ?_ g nz
  exact adjustLeft B a ha p

theorem singleRight (B : CubicBasis ℚ K 1 (-3) 3) (w : 𝓞 K) (hw : (w:K) = B.basis 1) :
    Single 10 := by
  intro p hp lt
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,_,nz⟩ := guards lt
  obtain ⟨C,hb⟩ := rightBasis B w hw
  refine generatorsOfPrincipal C _ hb (principalRight B w hw) ?_ g nz
  apply adjustRight B w hw p
  intro h
  rcases (Nat.dvd_prime hp).mp h with h|h <;> omega

end Check.Principal
