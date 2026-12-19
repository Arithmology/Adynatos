import Reduction
import Sieve
import Rules
import Allocation
import Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem SignedCubes.total_975_489 : ∀ x y z : ℤ, x^3+y^3+z^3=975 → x+y+z≠489 := by
  exact Adynatos.excludeTotal (p:=2113) (M:=18446) (H:=4) (by decide +kernel) (by decide +kernel) (Adynatos.smallPrime (by decide) (by decide +kernel)) (by decide +kernel)
