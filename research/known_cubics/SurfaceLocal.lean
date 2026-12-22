import OrderBasis
import FieldChecks
import SurfaceUnits

namespace Check.Surface
open Adynatos.Pure Adynatos.Pure.ShiftData NumberField Module
variable {K L F : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F] [Algebra K F] [Algebra L F]
variable {a : 𝓞 K} {b : 𝓞 L} {π : 𝓞 F}

theorem precisionTwo (A : FullBasis a 2) : Precise a two 9 := by
  apply A.precision
  intro x hx
  have ha := congrArg T.a hx
  have hb := congrArg T.b hx
  have hc := congrArg T.c hx
  change (x.a:ZMod 9) = 1 at ha
  change (x.b:ZMod 9) = 0 at hb
  change (x.c:ZMod 9) = 0 at hc
  rw [two,ha,hb,hc]
  decide

theorem precisionSix (B : FullBasis b 6) : Precise b six 9 := by
  apply B.precision
  intro x hx
  have zero (n : ℤ) (e : (n:ZMod 9) = 0) : (n:ZMod 3) = 0 := by
    simpa using congrArg (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) e
  rw [six,zero x.b (congrArg T.b hx),zero x.c (congrArg T.c hx)]
  simp

/-- Both relative norms use the same generator in the same integer ring. -/
theorem annihilate (A : FullBasis a 2) (B : FullBasis b 6)
    (M : U.Model a π) (W : V.Model b π)
    (x : 𝓞 F) (v : ZMod 3) (mk : JointMark a b 2 6 3 two six x v) : v = 0 := by
  have rank : finrank ℚ F = 9 := by
    rw [← finrank_mul_finrank ℚ K F,finrank_eq_card_basis A.basis.basis,
      finrank_eq_card_basis M.basis.basis,Fintype.card_fin]
  exact ShiftData.cancel (p:=3) (q:=9) (n:=18) M W (A.rule twoRules) (B.rule sixRules)
    (by decide) (by decide) (by decide) (by decide) (by rw [rank]; decide)
    (by decide) nil (precisionTwo A) (precisionSix B) test x v mk

/-- Separate vanishing fails. Reversing one character also breaks the pair. -/
theorem nontrivial : two (U.normFactor 2) = 1 ∧ six (V.normFactor 2) = 2 ∧
    ¬passes U V two (fun z => -six z) 3 2 ∧ ¬U.clears 9 17 := by decide +kernel

end Check.Surface
