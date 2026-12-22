import LinkedFields
import JointApplication

namespace Check.Principal

open Adynatos.Pure

theorem obstruction {q x y z : ℤ} {u : T ℤ} (hq : q%9 = 8) (nu : N 10 u = q)
    (conflict : 1 + right u ≠ 0) (eq : 125*x^3 + 5*q*y^3 + 4*q*z^3 = 2) : False := by
  apply realize
  intro K L F _ _ _ _ _ _ _ _ E link
  exact sufficient E link (fieldSize E link) (coverExcept E (exceptionalCoverage E link))
    (singleLeft E.baseA E.a E.rootA) (singleRight E.baseW E.w E.rootW)
    hq nu conflict eq
end Check.Principal
