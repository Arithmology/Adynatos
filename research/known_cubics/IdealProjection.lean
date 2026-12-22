import Units
import OrderProjection
import IndexProofs

namespace Check.Principal

open NumberField Ideal Adynatos.Pure Adynatos.LocalNorm Adynatos.ClassCoverage
open scoped nonZeroDivisors

variable {K L F : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F] [Algebra K F] [Algebra L F]

theorem leftRule (B : CubicBasis ℚ K 0 0 2) (a : 𝓞 K) (ha : (a:K) = B.basis 1)
    (C : CubicBasis K F 0 0 5) : ProjectionRule F a 2 15 left := by
  refine ⟨⟨?_,leftRules,normLeft B a ha,unitsLeft cubicIndex_0_0_2 B a ha⟩,leftZero B a ha C⟩
  simpa using aRel B a ha

theorem rightRule (B : CubicBasis ℚ L 1 (-3) 3) (w : 𝓞 L) (hw : (w:L) = B.basis 1)
    (C : CubicBasis L F (↑(w*V w)) (↑(w*(-(w*V w^2)))) (↑(w*V w^2))) :
    ProjectionRule F (w^2-w-2) 10 15 right := by
  refine ⟨⟨?_,rightRules,normRight B w hw,unitsRight cubicIndex_1_m3_3 B w hw⟩,rightZero B w hw C⟩
  norm_num
  linear_combination (w^3-2*w^2-2*w+6)*(wRel B w hw)

/-- Field data only. The bounded ideal table and the existence of a
simultaneous lift of two principal ideals are separate obligations. -/
structure Tower (K L F : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Field F] [NumberField F] [Algebra K F] [Algebra L F] where
  a : 𝓞 K
  w : 𝓞 L
  baseA : CubicBasis ℚ K 0 0 2
  baseW : CubicBasis ℚ L 1 (-3) 3
  rootA : (a:K) = baseA.basis 1
  rootW : (w:L) = baseW.basis 1
  overA : CubicBasis K F 0 0 5
  overW : CubicBasis L F (↑(w*V w)) (↑(w*(-(w*V w^2)))) (↑(w*V w^2))

variable (E : Tower K L F)
local notation "I₀" => (Ideal (𝓞 F))⁰

def marked (J : I₀) (v : ZMod 3) :=
  Paired (F := F) E.a (E.w^2-E.w-2) 2 10 15 left right J v

theorem principal {J : I₀} {v : ZMod 3} (h : marked E J v) (one : ClassGroup.mk0 J = 1) :
    v = 0 := by
  obtain ⟨x,y,hx,hy,rfl⟩ := h
  rw [(leftRule E.baseA E.a E.rootA E.overA).principal hx one,
      (rightRule E.baseW E.w E.rootW E.overW).principal hy one,add_zero]

def lifts (x y : T ℤ) := ∃ I : I₀, Generated (F := F) I E.a 2 15 x ∧
  Generated (F := F) I (E.w^2-E.w-2) 10 15 y

def covered (m : ℕ) := Represents (K := F) (fun J => marked E J 0) m

theorem cancellation {x y : T ℤ} {m : ℕ} (size : minkowskiNormBound F < (m:ℝ)+1)
    (table : covered E m) (lift : lifts E x y) : left x + right y = 0 := by
  obtain ⟨I,hx,hy⟩ := lift
  exact projectionTransfer (leftRule E.baseA E.a E.rootA E.overA)
    (rightRule E.baseW E.w E.rootW E.overW) size table hx hy

theorem exceptional {q x y z : ℤ} {u : T ℤ}
    (size : minkowskiNormBound F < (599:ℝ)+1)
    (hq : q%9 = 8) (nu : N 10 u = q) (conflict : 1 + right u ≠ 0)
    (eq : 125*x^3 + 5*q*y^3 + 4*q*z^3 = 2) :
    ¬lifts E ⟨5*x,-1,0⟩ (mul 10 (sc (-1) u) (proj y z)) ∨ ¬covered E 599 := by
  by_cases lift : lifts E ⟨5*x,-1,0⟩ (mul 10 (sc (-1) u) (proj y z))
  · right
    intro table
    obtain ⟨_,_,_,_,hl,hr⟩ := projection hq nu eq
    have H := cancellation E size table lift
    rw [hl,hr] at H
    exact conflict H
  · exact Or.inl lift
end Check.Principal
