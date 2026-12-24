import IntegralStep
import TowerDiscr
import Joint
namespace Check.Principal
open Adynatos.ClassCoverage Adynatos.LocalNorm NumberField Module
variable {F : Type} [Field F] [NumberField F]
abbrev Grid := Fin 3 × Fin 3

private theorem lastVector (a c : F) (ha : a^3 = 2) (hc : c^3 = 5)
    (ia : IsIntegral ℤ a) (ic : IsIntegral ℤ c) :
    ∃ x : F, IsIntegral ℤ x ∧ 3*x = 1 + 2*a + a^2 - 2*c - a*c - 2*(a^2*c) := by
  let b := a*c
  have hb : b^3 = 10 := by unfold b; rw [mul_pow,ha,hc];norm_num
  have ib : IsIntegral ℤ b := ia.mul ic
  have r : (1+a)^3 = 3*(1+a+a^2) := by linear_combination ha
  have s : (1-b)^3 = -3*(3+b-b^2) := by linear_combination -hb
  let x := (1+a)^2*(1-b)/3
  have eq : 3*x = (1+a)^2*(1-b) := by unfold x; field_simp
  refine ⟨x,IsIntegral.of_pow (n:=3) (by decide) ?_,?_⟩
  · have h : x^3 = -((1+a+a^2)^2*(3+b-b^2)) := by
      have h := congrArg (fun z : F => z^3) eq
      rw [mul_pow,mul_pow,← pow_mul,pow_mul' (1+a),r,s] at h
      linear_combination h/27
    rw [h]
    have i3 : IsIntegral ℤ (3:F) := by
      have h : IsIntegral ℤ (1:F) := isIntegral_one
      convert (h.add h).add h using 1;norm_num
    exact (((isIntegral_one.add ia).add (ia.pow 2)).pow 2 |>.mul
      ((i3.add ib).sub (ib.pow 2))).neg
  · rw [eq]
    unfold b
    linear_combination -c*ha


private theorem grid (a c w : F) (ha : a^3 = 2) (hc : c^3 = 5)
    (ia : IsIntegral ℤ a) (ic : IsIntegral ℤ c) (iw : IsIntegral ℤ w)
    (hw : 3*w = 1 + a*c + a^2*c^2)
    (B : Basis Grid ℚ F) (base : ∀ i j : Fin 3, B (i,j) = a^i.val*c^j.val)
    (disc : Algebra.discr ℚ B = (19683000:ℚ)^2) :
    (discr F).natAbs ≤ 243000^2 := by
  have int (v : Grid) : IsIntegral ℤ (B v) := by
    obtain ⟨i,j⟩ := v
    rw [base]
    exact (ia.pow _).mul (ic.pow _)
  have e : (3:ℕ) • w = B (0,0)+B (1,1)+B (2,2) := by
    simp [base,nsmul_eq_mul,hw]
  have cf : (3:ℚ)*B.repr w (2,2) = 1 := by
    have H := congrArg (B.coord (2,2)) e
    simp only [map_add,map_nsmul] at H
    simpa [Basis.coord_apply, Basis.repr_self, nsmul_eq_mul, Finsupp.single_apply] using H
  obtain ⟨C,hC,oC,dC⟩ := enlarge B int (2,2) w iw 3 cf
  have two : IsIntegral ℤ (2:F) := by
    have h : IsIntegral ℤ (1:F) := isIntegral_one
    convert h.add h using 1;norm_num
  let y := 2*a*w - c^2
  have iy : IsIntegral ℤ y := ((two.mul ia).mul iw).sub (ic.pow 2)
  have ey : (3:ℕ) • y = 2 • C (1,0) + 2 • C (2,1) + C (0,2) := by
    rw [oC _ (by decide),oC _ (by decide),oC _ (by decide)]
    simp [base,nsmul_eq_mul,y]
    linear_combination 2*a*hw + 2*c^2*ha
  have cy : (3:ℚ)*C.repr y (0,2) = 1 := by
    have H := congrArg (C.coord (0,2)) ey
    simp only [map_add,map_nsmul] at H
    simpa [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply] using H
  obtain ⟨D,hD,oD,dD⟩ := enlarge C hC (0,2) y iy 3 cy
  let z := 2*a^2*w - a*c^2
  have iz : IsIntegral ℤ z := ((two.mul (ia.pow 2)).mul iw).sub (ia.mul (ic.pow 2))
  have ez : (3:ℕ) • z = 2 • D (2,0) + 4 • D (0,1) + D (1,2) := by
    simp only [oD _ (by decide : ((2,0):Grid) ≠ (0,2)),oD _ (by decide : ((0,1):Grid) ≠ (0,2)),
      oD _ (by decide : ((1,2):Grid) ≠ (0,2))]
    rw [oC _ (by decide),oC _ (by decide),oC _ (by decide)]
    simp [base,nsmul_eq_mul,z]
    linear_combination 2*a^2*hw + (2*c + 2*a*c^2)*ha
  have cz : (3:ℚ)*D.repr z (1,2) = 1 := by
    have H := congrArg (D.coord (1,2)) ez
    simp only [map_add,map_nsmul] at H
    simpa [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply] using H
  obtain ⟨E,hE,oE,dE⟩ := enlarge D hD (1,2) z iz 3 cz
  obtain ⟨x,ix,ex⟩ := lastVector a c ha hc ia ic
  have old (i j : Fin 3) (lt : j.val < 2) : E (i,j) = a^i.val*c^j.val := by
    have ne (k : Fin 3) : (i,j) ≠ (k,(2:Fin 3)) := by intro h;have := (Prod.mk.inj h).2;omega
    rw [oE _ (ne _),oD _ (ne _),oC _ (ne _),base]
  have xe : (3:ℕ) • x = E (0,0) + 2 • E (1,0) + E (2,0) - 2 • E (0,1) -
      E (1,1) - 2 • E (2,1) := by
    simp [old _ 0 (by decide),old _ 1 (by decide),nsmul_eq_mul,ex]
  have cx : (3:ℚ)*E.repr x (0,0) = 1 := by
    have H := congrArg (E.coord (0,0)) xe
    simp only [map_add,map_sub,map_nsmul] at H
    simpa [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply] using H
  obtain ⟨G,hG,_,dG⟩ := enlarge E hE (0,0) x ix 3 cx
  have gd : Algebra.discr ℚ G = ((243000^2:ℤ):ℚ) := by
    rw [dC,dD,dE,dG] at disc
    push_cast
    linear_combination disc/6561
  exact discBound G hG _ gd


variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K F] [Algebra L F]

theorem fieldSize (E : Tower K L F) (link : Linked E) :
    minkowskiNormBound F < (599:ℝ)+1 := by
  obtain ⟨c,hc,hb⟩ := link
  let a := algebraMap (𝓞 K) (𝓞 F) E.a
  let w := algebraMap (𝓞 L) (𝓞 F) E.w
  have ha : (a:F) = algebraMap K F (E.baseA.basis 1) := by
    rw [← E.rootA];rfl
  have h2 : (a:F)^3 = 2 := by rw [ha,← map_pow,E.baseA.rel];norm_num [map_ofNat]
  have h5 : (c:F)^3 = 5 := by rw [hc,E.overA.rel];norm_num [map_ofNat]
  have h3 : 3*w = 1 + a*c + a^2*c^2 := by
    have H := wRel E.baseW E.w E.rootW
    have eq : 3*E.w = 1 + (E.w^2-E.w-2) + (E.w^2-E.w-2)^2 := by
      linear_combination -(E.w-1)*H
    rw [← mul_pow,← show algebraMap (𝓞 L) (𝓞 F) (E.w^2-E.w-2) = a*c from hb]
    simpa only [w,map_mul,map_add,map_one,map_ofNat,map_pow,map_sub] using
      congrArg (algebraMap (𝓞 L) (𝓞 F)) eq
  have W : 3*(w:F) = 1 + (a:F)*c + (a:F)^2*(c:F)^2 := by
    simpa only [map_mul,map_add,map_one,map_ofNat,map_pow] using
      congrArg (algebraMap (𝓞 F) F) h3
  let B : CubicBasis K F 0 0 (algebraMap ℚ K 5) :=
    ⟨E.overA.basis,E.overA.one,E.overA.square,by simpa [map_ofNat] using E.overA.rel⟩
  let T := E.baseA.basis.smulTower B.basis
  have disc : Algebra.discr ℚ T = (19683000:ℚ)^2 := by
    rw [cubicTowerDiscr E.baseA 5 B]
    norm_num [delta]
  have base (i j : Fin 3) : T (i,j) = (a:F)^i.val*(c:F)^j.val := by
    unfold T
    rw [Basis.smulTower_apply]
    change E.baseA.basis i • E.overA.basis j = _
    rw [ha,hc, Algebra.smul_def]
    fin_cases i <;> fin_cases j <;> simp [E.baseA.one,E.baseA.square,E.overA.one,E.overA.square]
  have gd := grid (a:F) (c:F) (w:F) h2 h5 a.property c.property w.property W T base disc
  have deg : finrank ℚ F = 9 := by rw [finrank_eq_card_basis T];decide
  have test : ∀ i : Fin 5, (400^i.val * Nat.factorial 9)^2 * 243000^2 <
      ((599+1) * 314^i.val * 9^9)^2 := by decide +kernel
  exact allSignatures deg gd test

end Check.Principal
