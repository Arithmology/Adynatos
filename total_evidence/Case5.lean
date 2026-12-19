import Reduction
import Sieve
import Rules
import Allocation
import Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem SignedCubes.total_732_552 : ∀ x y z : ℤ, x^3+y^3+z^3=732 → x+y+z≠552 := by
  exact Adynatos.excludeTotal (p:=4591) (M:=12212) (H:=2) (by decide +kernel) (by decide +kernel) (Adynatos.smallPrime (by decide) (by decide +kernel)) (by decide +kernel)
