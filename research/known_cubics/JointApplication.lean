import Joint
import Projection

namespace Check.Principal
open Adynatos.Pure NumberField
variable {K L F : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F] [Algebra K F] [Algebra L F]

theorem sufficient (E : Tower K L F) (link : Linked E)
    (size : minkowskiNormBound F < (599:ℝ)+1) (table : covered E 599)
    (first : Single 2) (second : Single 10)
    {q x y z : ℤ} {u : T ℤ} (hq : q%9 = 8) (nu : N 10 u = q)
    (conflict : 1 + right u ≠ 0) (eq : 125*x^3 + 5*q*y^3 + 4*q*z^3 = 2) : False := by
  have small : pairedTable 2 10 left right 15 5 [(2,0,⟨-6,1,3⟩)] [(2,0,⟨-2,1,0⟩)] = true :=
    by decide +kernel
  obtain ⟨p,hp,lt,_,bad⟩ := largePrime small hq nu conflict eq
  exact bad (joint E link size table hp lt (first p hp lt) (second p hp lt))

end Check.Principal
