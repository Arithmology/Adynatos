import Reduction
import Sieve
import Rules
import Allocation
import Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem SignedCubes.total_732_2928 : ∀ x y z : ℤ, x^3+y^3+z^3=732 → x+y+z≠2928 := by
  exact Adynatos.excludeTotal (p:=5857) (M:=1428620) (H:=22) (by decide +kernel) (by decide +kernel) (Adynatos.smallPrime (by decide) (by decide +kernel)) (by decide +kernel)
