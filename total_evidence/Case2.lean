import Reduction
import Sieve
import Rules
import Allocation
import Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem SignedCubes.total_390_312 : ∀ x y z : ℤ, x^3+y^3+z^3=390 → x+y+z≠312 := by
  exact Adynatos.excludeTotal (p:=971) (M:=10426) (H:=4) (by decide +kernel) (by decide +kernel) (Adynatos.smallPrime (by decide) (by decide +kernel)) (by decide +kernel)
