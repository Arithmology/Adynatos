import SurfaceFields
import IntegralStep
import TowerDiscr

namespace Check.Surface
open Adynatos.ClassCoverage Adynatos.LocalNorm NumberField Module
variable {F : Type} [Field F] [NumberField F]
abbrev Grid := Fin 3 × Fin 3

private theorem grid (a c : F) (ha : a^3 = 2) (hc : c^3 = 3)
    (ia : IsIntegral ℤ a) (ic : IsIntegral ℤ c)
    (B : Basis Grid ℚ F) (base : ∀ i j : Fin 3, B (i,j) = a^i.val*c^j.val)
    (disc : Algebra.discr ℚ B = (4251528:ℚ)^2) :
    (discr F).natAbs ≤ 157464^2 := by
  let s := (1+a)/c
  have ne : c ≠ 0 := by intro h;rw [h] at hc;norm_num at hc
  have cs : c*s = 1+a := by unfold s;field_simp
  have cube : s^3 = 1+a+a^2 := by
    have e := congrArg (fun z : F => z^3) cs
    rw [mul_pow,hc] at e
    linear_combination (e+ha)/3
  have isi : IsIntegral ℤ s := IsIntegral.of_pow (n:=3) (by decide)
    (by rw [cube];exact (isIntegral_one.add ia).add (ia.pow 2))
  have int (v : Grid) : IsIntegral ℤ (B v) := by
    obtain ⟨i,j⟩ := v
    rw [base]
    exact (ia.pow _).mul (ic.pow _)
  have e : (3:ℕ) • s = B (0,2)+B (1,2) := by
    simp [base,nsmul_eq_mul]
    linear_combination c^2*cs - s*hc
  have cf : (3:ℚ)*B.repr s (0,2) = 1 := by
    have H := congrArg (B.coord (0,2)) e
    simp only [map_add,map_nsmul] at H
    simpa [Basis.coord_apply,Basis.repr_self,nsmul_eq_mul,Finsupp.single_apply] using H
  obtain ⟨C,hC,oC,dC⟩ := enlarge B int (0,2) s isi 3 cf
  have ey : (3:ℕ) • (a*s) = C (1,2)+C (2,2) := by
    rw [oC _ (by decide),oC _ (by decide)]
    simp [base,nsmul_eq_mul]
    linear_combination a*c^2*cs - a*s*hc
  have cy : (3:ℚ)*C.repr (a*s) (1,2) = 1 := by
    have H := congrArg (C.coord (1,2)) ey
    simp only [map_add,map_nsmul] at H
    simpa [Basis.coord_apply,Basis.repr_self,nsmul_eq_mul,Finsupp.single_apply] using H
  obtain ⟨D,hD,oD,dD⟩ := enlarge C hC (1,2) (a*s) (ia.mul isi) 3 cy
  have ez : (3:ℕ) • (s^2) = D (0,1)+2 • D (1,1)+D (2,1) := by
    have old (i : Fin 3) : D (i,1) = B (i,1) := by
      rw [oD _ (by simp),oC _ (by simp)]
    simp [old,base,nsmul_eq_mul]
    linear_combination c*(c*s+1+a)*cs - s^2*hc
  have cz : (3:ℚ)*D.repr (s^2) (0,1) = 1 := by
    have H := congrArg (D.coord (0,1)) ez
    simp only [map_add,map_nsmul] at H
    simpa [Basis.coord_apply,Basis.repr_self,nsmul_eq_mul,Finsupp.single_apply] using H
  obtain ⟨E,hE,_,dE⟩ := enlarge D hD (0,1) (s^2) (isi.pow 2) 3 cz
  have gd : Algebra.discr ℚ E = ((157464^2:ℤ):ℚ) := by
    rw [dC,dD,dE] at disc
    push_cast
    linear_combination disc/729
  exact discBound E hE _ gd

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K F] [Algebra L F]

theorem fieldSize (E : Tower K L F) :
    minkowskiNormBound F < (388:ℝ)+1 := by
  let a := algebraMap (𝓞 K) (𝓞 F) E.a
  have ha : (a:F) = algebraMap K F (E.A.basis.basis 1) := by rw [← E.A.root];rfl
  have h2 : (a:F)^3 = 2 := by rw [ha,← map_pow,E.A.basis.rel];norm_num [map_ofNat]
  have h3 : (E.c:F)^3 = 3 := by rw [E.root,E.C.rel];norm_num [map_ofNat]
  let B : CubicBasis K F 0 0 (algebraMap ℚ K 3) :=
    ⟨E.C.basis,E.C.one,E.C.square,by simpa [map_ofNat] using E.C.rel⟩
  let T := E.A.basis.basis.smulTower B.basis
  have disc : Algebra.discr ℚ T = (4251528:ℚ)^2 := by
    rw [cubicTowerDiscr E.A.basis 3 B]
    norm_num [delta]
  have base (i j : Fin 3) : T (i,j) = (a:F)^i.val*(E.c:F)^j.val := by
    unfold T
    rw [Basis.smulTower_apply]
    change E.A.basis.basis i • E.C.basis j = _
    rw [ha,E.root,Algebra.smul_def]
    fin_cases i <;> fin_cases j <;> simp [E.A.basis.one,E.A.basis.square,E.C.one,E.C.square]
  have gd := grid (a:F) (E.c:F) h2 h3 a.property E.c.property T base disc
  have deg : finrank ℚ F = 9 := by rw [finrank_eq_card_basis T];decide
  have test : ∀ i : Fin 5, (400^i.val * Nat.factorial 9)^2 * 157464^2 <
      ((388+1) * 314^i.val * 9^9)^2 := by decide +kernel
  exact allSignatures deg gd test
end Check.Surface
