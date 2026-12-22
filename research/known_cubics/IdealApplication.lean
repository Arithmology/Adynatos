import IdealProjection
import Projection

namespace Check.Principal
open NumberField Adynatos.Pure
variable {K L F : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F] [Algebra K F] [Algebra L F] (E : Tower K L F)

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
