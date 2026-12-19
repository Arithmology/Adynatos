import Reduction
import Sieve
import Rules
import Allocation
import Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem SignedCubes.total_114_234 : ∀ x y z : ℤ, x^3+y^3+z^3=114 → x+y+z≠234 := by
  exact Adynatos.excludeTotal (p:=1787) (M:=2390) (H:=1) (by decide +kernel) (by decide +kernel) (Adynatos.smallPrime (by decide) (by decide +kernel)) (by decide +kernel)
