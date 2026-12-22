import PairLaw
import LinkedFields

namespace Check.Principal
open Adynatos.Pure

theorem cancelAll {x y : T ℤ} (nz : N 2 x ≠ 0) (cop : IsCoprime (N 2 x) 15)
    (simple : Simple 2 x) (eq : N 2 x = N 10 y) : left x + right y = 0 := by
  apply realize
  intro K L F _ _ _ _ _ _ _ _ E link
  refine transfer leftRules rightRules nz cop simple eq ?_
  intro p hp dv
  by_cases le : p ≤ 5
  · have small : pairedTable 2 10 left right 15 5 [(2,0,⟨-6,1,3⟩)] [(2,0,⟨-2,1,0⟩)] = true :=
      by decide +kernel
    apply verifyPairs _ _ small hp _ le
    intro ex
    have dp : (p:ℤ) ∣ 15 := by exact_mod_cast ex
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (cop.isUnit_of_dvd' dv dp)
  · have lt := lt_of_not_ge le
    exact joint E link (fieldSize E link) (coverExcept E (exceptionalCoverage E link)) hp lt
      (singleLeft E.baseA E.a E.rootA p hp lt) (singleRight E.baseW E.w E.rootW p hp lt)
end Check.Principal

namespace Adynatos.Pure

def readPlain (x y : T (ZMod 15)) : ZMod 3 :=
  let f := ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5)
  let g := ZMod.castHom (by decide : 3 ∣ 15) (ZMod 3)
  plane (f (x.a+x.c)) (f (x.b+2*x.c)) + g ((y.a+y.b+y.c)*(y.b-y.c))

theorem plainLaw : PairLaw.Cancels 2 10 15 15 readPlain := by
  intro x y nz cop simple same
  simpa only [readPlain,red,map_add,map_mul,map_sub,map_ofNat,map_intCast,left,right] using
    Check.Principal.cancelAll nz cop simple same

end Adynatos.Pure
