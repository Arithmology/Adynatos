import SurfaceLocal
import CubicBuild
import CubicWitness
import CubicRoot
import IndexProofs

namespace Check.Surface
open Adynatos.Pure Adynatos.LocalNorm NumberField Module Ideal
open scoped nonZeroDivisors
set_option maxHeartbeats 2600000
set_option maxRecDepth 35000

structure Tower (K L F : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Field F] [NumberField F] [Algebra K F] [Algebra L F] where
  a : 𝓞 K
  b : 𝓞 L
  c : 𝓞 F
  π : 𝓞 F
  A : FullBasis a 2
  B : FullBasis b 6
  C : CubicBasis K F 0 0 3
  root : (c:F) = C.basis 1
  link : algebraMap (𝓞 L) (𝓞 F) b = algebraMap (𝓞 K) (𝓞 F) a * c
  M : U.Model a π
  W : V.Model b π

variable {K L F : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F]

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem overFirst {a : 𝓞 K} (A : FullBasis a 2) :
    Irreducible (poly3 (0:K) 0 3) ∧
    Irreducible (poly3 (ShiftData.val a U.s) (ShiftData.val a U.t) (ShiftData.val a U.u)) := by
  obtain ⟨f,_,ha⟩ := liftCube 2 A.basis a A.root (Int.castRingHom (ZMod 31))
    4 (by decide) (by decide) (by decide)
  constructor
  · have h := irreducibleResidue (K:=K) (0:𝓞 K) 0 3 f
      (by simp only [map_zero,map_ofNat];decide)
    simpa [map_ofNat] using h
  · apply irreducibleResidue (K:=K) (evaluate a U.s) (evaluate a U.t) (evaluate a U.u) f
    simp only [U,evaluate,emb,map_add,map_mul,map_pow,map_intCast,ha]
    decide +kernel

theorem overSecond {b : 𝓞 L} (B : FullBasis b 6) :
    Irreducible (poly3 (ShiftData.val b V.s) (ShiftData.val b V.t) (ShiftData.val b V.u)) := by
  obtain ⟨f,_,hb⟩ := liftCube 6 B.basis b B.root (Int.castRingHom (ZMod 7))
    6 (by decide) (by decide) (by decide)
  apply irreducibleResidue (K:=L) (evaluate b V.s) (evaluate b V.t) (evaluate b V.u) f
  simp only [V,evaluate,emb,map_add,map_mul,map_pow,map_intCast,hb]
  decide +kernel

theorem full {d : ℤ} (B : CubicBasis ℚ K 0 0 d) (idx : IndexTest 0 0 d) :
    ∃ a : 𝓞 K, Nonempty (FullBasis a d) := by
  have h : B.basis 1 ^ 3 = d := by rw [B.rel];simp
  exact ⟨⟨_,integralCubic 0 0 (d:𝓞 K) (B.basis 1) (by simp [h])⟩,⟨B,rfl,idx⟩⟩

theorem common (x c : F) (hx : x^3 = 2) (hc : c^3 = 3) :
    ∃ t : 𝓞 F, (t:F)^3 = -3*(t:F)^2 - 3*t + (x+x^2) ∧
      (t:F)^3 = -3*(t:F)^2 - (3-x*c)*t + x*c := by
  let y := (1+x)/c-1
  have cy : c*(1+y) = 1+x := by
    have ne : c ≠ 0 := by intro h;rw [h] at hc;norm_num at hc
    simp [y]
    field_simp
  have first : y^3 = -3*y^2 - 3*y + (x+x^2) := by
    have e : 3*(1+y)^3 = (1+x)^3 := by rw [← hc,← mul_pow,cy]
    linear_combination (e+hx)/3
  have second : y^3 = -3*y^2 - (3-x*c)*y + x*c := by
    linear_combination first - x*cy
  have ix : IsIntegral ℤ x := integralCubic 0 0 2 x (by simp [hx,map_ofNat])
  let a : 𝓞 F := ⟨x,ix⟩
  have iy := integralCubic (-3) (-3) (a+a^2) y (by
    simp only [map_neg,map_ofNat,map_add,map_pow]
    change y^3 = -3*y^2 + -3*y + (x+x^2)
    linear_combination first)
  exact ⟨⟨y,iy⟩,first,second⟩

theorem realize {goal : Prop}
    (next : ∀ (K L F : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Field F] [NumberField F] [Algebra K F] [Algebra L F], Tower K L F → goal) :
    goal := by
  have irr (d p : ℕ) (test : ∀ i : ZMod p, i^3 ≠ (d:ZMod p)) :
      Irreducible (poly3 (0:ℚ) 0 (d:ℚ)) := by
    have h := irreducibleResidue (K:=ℚ) (0:ℤ) 0 d (Int.castRingHom (ZMod p))
      (by simpa using test)
    simpa using h
  have two : Irreducible (poly3 (0:ℚ) 0 ((2:ℤ):ℚ)) := by simpa using irr 2 7 (by decide)
  have six : Irreducible (poly3 (0:ℚ) 0 ((6:ℤ):ℚ)) := by simpa using irr 6 13 (by decide)
  apply overQ two
  intro K _ _ A₀
  obtain ⟨a,⟨A⟩⟩ := full A₀ cubicIndex_0_0_2
  obtain ⟨irrC,irrU⟩ := overFirst A
  apply withCubic irrC
  intro F _ _ _ C
  have cp : C.basis 1 ^ 3 = 3 := by rw [C.rel];norm_num [map_ofNat]
  let c : 𝓞 F := ⟨C.basis 1,integralCubic 0 0 3 _ (by simp [map_ofNat,cp])⟩
  let X := algebraMap K F (a:K)
  have xc : X^3 = 2 := by
    have e : (a:K)^3 = 2 := by
      change (algebraMap (𝓞 K) K a)^3 = 2
      rw [← map_pow,A.cube]
      simp [map_ofNat]
    rw [← map_pow,e,map_ofNat]
  apply overQ six
  intro L _ _ B₀
  obtain ⟨b,⟨B⟩⟩ := full B₀ cubicIndex_0_0_6
  obtain ⟨f,hf⟩ := mapCubic six B.basis (X*C.basis 1) (by rw [mul_pow,xc,cp];norm_num)
  let : Algebra L F := f.toRingHom.toAlgebra
  have link : algebraMap L F (b:L) = X*C.basis 1 := by rw [B.root];exact hf
  have rank : finrank L F = 3 := by
    have ka : finrank ℚ K = 3 := A₀.power.finrank
    have lb : finrank ℚ L = 3 := B₀.power.finrank
    have fc : finrank K F = 3 := C.power.finrank
    have eq := (finrank_mul_finrank ℚ K F).trans (finrank_mul_finrank ℚ L F).symm
    rw [ka,lb,fc] at eq
    omega
  obtain ⟨t,ht,ht'⟩ := common X (C.basis 1) xc cp
  obtain ⟨M,hm⟩ := cubicOfRoot irrU (t:F) (by
    simp [U,ShiftData.val,evaluate,emb,map_ofNat]
    linear_combination ht) C.power.finrank
  obtain ⟨W,hw⟩ := cubicOfRoot (overSecond B) (t:F) (by
    simp [V,ShiftData.val,evaluate,emb,map_ofNat,link]
    linear_combination ht') rank
  refine next K L F ⟨a,b,c,t,A,B,C,rfl,?_,⟨A.cube,M,hm.symm⟩,⟨B.cube,W,hw.symm⟩⟩
  apply RingOfIntegers.ext
  exact link

variable [Algebra K F] [Algebra L F]

theorem principal (E : Tower K L F)
    (I : ↥(nonZeroDivisors (Ideal (𝓞 F)))) (v : ZMod 3)
    (w : Paired (F:=F) E.a E.b 2 6 3 two six I v)
    (hi : ClassGroup.mk0 I = 1) : v = 0 :=
  jointPrincipal (E.A.rule twoRules) (E.B.rule sixRules)
    (annihilate E.A E.B E.M E.W) I v w hi

end Check.Surface
