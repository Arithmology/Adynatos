import CubicBuild
import Exceptional
import Grid
namespace Check.Principal
open Adynatos.LocalNorm NumberField Module
set_option maxHeartbeats 3200000
set_option maxRecDepth 60000

theorem irrA : Irreducible (poly3 (0:ℚ) 0 2) := by
  have h := irreducibleResidue (K:=ℚ) (0:ℤ) 0 2 (Int.castRingHom (ZMod 7)) (by decide)
  simpa [map_ofNat] using h

theorem irrW : Irreducible (poly3 (1:ℚ) (-3) 3) := by
  have h := irreducibleResidue (K:=ℚ) (1:ℤ) (-3) 3 (Int.castRingHom (ZMod 7)) (by decide)
  simpa [map_ofNat] using h

variable {K L F : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F]

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

/-- At the root 4 of the first polynomial modulo 31, 5 has no cube root. -/
theorem irrC (A : CubicBasis ℚ K 0 0 2) (a : 𝓞 K) (ha : (a:K) = A.basis 1) :
    Irreducible (poly3 (0:K) 0 5) := by
  let D : CubicBasis ℚ K 0 0 ((2:ℤ):ℚ) := ⟨A.basis,A.one,A.square,by simpa using A.rel⟩
  obtain ⟨f,_,_⟩ := liftCube 2 D a ha (Int.castRingHom (ZMod 31)) 4 (by decide) (by decide) (by decide)
  have h := irreducibleResidue (K:=K) (0:𝓞 K) 0 5 f
    (by simp only [map_zero,map_ofNat];decide)
  simpa [map_ofNat] using h

/-- At b = 7 modulo 37 we have w = 19, and the relative cubic has no root. -/
theorem irrT (B : CubicBasis ℚ L 1 (-3) 3) (w : 𝓞 L) (hw : (w:L) = B.basis 1) :
    Irreducible (poly3 (↑(w*V w):L) (↑(w*(-(w*V w^2)))) (↑(w*V w^2))) := by
  obtain ⟨D,hD⟩ := rightBasis B w hw
  obtain ⟨f,_,hb⟩ := liftCube 10 D _ hD (Int.castRingHom (ZMod 37)) 7 (by decide) (by decide) (by decide)
  apply irreducibleResidue (K:=L) (w*V w) (w*(-(w*V w^2))) (w*V w^2) f
  have eq := congrArg f (wRel B w hw)
  simp only [map_pow,map_sub,map_ofNat,map_add,map_mul] at eq hb
  have fw := (by decide +kernel : ∀ i : ZMod 37, i^3 = i^2+3*i+3 → i^2-i-2 = 7 → i = 19) (f w) eq hb
  simp only [V,map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,fw]
  decide +kernel

theorem makeA (A : CubicBasis ℚ K 0 0 2) :
    ∃ a : 𝓞 K, (a:K) = A.basis 1 := by
  have h : A.basis 1 ^ 3 = 2 := by rw [A.rel];norm_num
  exact ⟨⟨_,integralCubic 0 0 2 (A.basis 1) (by simp [h,map_ofNat])⟩,rfl⟩

theorem makeW (B : CubicBasis ℚ L 1 (-3) 3) :
    ∃ w : 𝓞 L, (w:L) = B.basis 1 := by
  exact ⟨⟨_,integralCubic 1 3 3 (B.basis 1) (by rw [B.rel,B.square];norm_num [map_ofNat])⟩,rfl⟩

variable [Algebra K F]

omit [NumberField K] [NumberField F] in
theorem makeC (C : CubicBasis K F 0 0 5) :
    ∃ c : 𝓞 F, (c:F) = C.basis 1 ∧ (c:F)^3 = 5 := by
  have h : C.basis 1 ^ 3 = 5 := by rw [C.rel];norm_num [map_ofNat]
  exact ⟨⟨_,integralCubic 0 0 5 (C.basis 1) (by simp [h,map_ofNat])⟩,rfl,h⟩

omit [Algebra K F] in
theorem embedW (B : CubicBasis ℚ L 1 (-3) 3) (w : 𝓞 L) (hw : (w:L) = B.basis 1)
    (b : F) (hb : b^3 = 10) :
    ∃ f : L →ₐ[ℚ] F, f ((w:L)^2-w-2) = b := by
  let W := (1+b+b^2)/3
  have ww : W^2-W-2 = b := by
    unfold W
    linear_combination (b+2)*hb/9
  have cube : W^3 = W^2+3*W+3 := by
    have H : (b-1)*W = 3 := by unfold W;linear_combination hb/3
    linear_combination W*ww + H
  obtain ⟨f,h⟩ := mapCubic irrW B W (by norm_num [cube])
  exact ⟨f,by rw [map_sub,map_sub,map_pow,map_ofNat,hw,h,ww]⟩

omit [Algebra K F] in
theorem relativeRoot (a W v : F) (ha : a^3 = 2) (wv : W^2*v = 3) :
    ∃ t : F, t^3 = W*v*t^2 - W*(-(W*v^2))*t + W*v^2 := by
  have nz : W ≠ 0 := by intro h;rw [h] at wv;norm_num at wv
  let t := (1+a)^2 / W
  have r : W*t = (1+a)^2 := by unfold t; field_simp
  have p : (W*t)^3 = 3*(W*t)^2 + 9*(W*t) + 9 := by
    rw [r]
    linear_combination (a^3+6*a^2+12*a+10)*ha
  refine ⟨t,mul_left_cancel₀ (pow_ne_zero 3 nz) ?_⟩
  linear_combination p - ((W*t)^2+(W^2*v+3)*(W*t+1))*wv

/-- Embed the second cubic field by mapping w to (1 + ac + (ac)²)/3.
Degree multiplication gives relative degree three in both directions. -/
theorem realize {goal : Prop}
    (next : ∀ (K L F : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Field F] [NumberField F] [Algebra K F] [Algebra L F] (E : Tower K L F), Linked E → goal) :
    goal := by
  apply overQ irrA
  intro K _ _ A
  obtain ⟨a,ha⟩ := makeA A
  apply withCubic (irrC A a ha)
  intro F _ _ _ C
  obtain ⟨c,hc,cp⟩ := makeC C
  let X := algebraMap K F (a:K)
  have xc : X^3 = 2 := by
    have e : (a:K)^3 = 2 := by rw [← map_pow,aRel A a ha,map_ofNat]
    rw [← map_pow,e,map_ofNat]
  apply overQ irrW
  intro L _ _ B
  obtain ⟨w,hw⟩ := makeW B
  obtain ⟨f,hf⟩ := embedW B w hw (X*c) (by rw [mul_pow,xc,cp];norm_num)
  let : Algebra L F := f.toRingHom.toAlgebra
  have rank : finrank L F = 3 := by
    have ka : finrank ℚ K = 3 := A.power.finrank
    have lb : finrank ℚ L = 3 := B.power.finrank
    have fc : finrank K F = 3 := C.power.finrank
    have eq := (finrank_mul_finrank ℚ K F).trans (finrank_mul_finrank ℚ L F).symm
    rw [ka,lb,fc] at eq
    omega
  have ev : (w:L)^2 * (V w:L) = 3 := by
    have e : w^2 * V w = 3 := by
      unfold V
      linear_combination -(w-1)*(wRel B w hw)
    rw [← map_pow,← map_mul,e,map_ofNat]
  obtain ⟨t,ht⟩ := relativeRoot X (algebraMap L F (w:L)) (algebraMap L F (V w:L))
    xc (by rw [← map_pow,← map_mul,ev,map_ofNat])
  obtain ⟨T,_⟩ := cubicOfRoot (irrT B w hw) t (by
    simp only [map_mul,map_neg,map_pow]
    exact ht) rank
  refine next K L F ⟨a,w,A,B,ha,hw,C,T⟩ ⟨c,hc,?_⟩
  apply RingOfIntegers.ext
  change f ((algebraMap (𝓞 L) L) (w^2-w-2)) = (algebraMap (𝓞 F) F) (algebraMap (𝓞 K) (𝓞 F) a * c)
  simp only [map_sub,map_pow,map_ofNat,map_mul] at hf ⊢
  exact hf

open Adynatos.Pure

theorem obstruction {q x y z : ℤ} {u : T ℤ} (hq : q%9 = 8) (nu : N 10 u = q)
    (conflict : 1 + right u ≠ 0) (eq : 125*x^3 + 5*q*y^3 + 4*q*z^3 = 2) : False := by
  apply realize
  intro K L F _ _ _ _ _ _ _ _ E link
  exact sufficient E link (fieldSize E link) (coverExcept E (exceptionalCoverage E link))
    (singleLeft E.baseA E.a E.rootA) (singleRight E.baseW E.w E.rootW)
    hq nu conflict eq
end Check.Principal
