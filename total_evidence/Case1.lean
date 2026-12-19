import Reduction
import Sieve
import Rules
import Allocation
import Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem SignedCubes.total_114_4104 : ∀ x y z : ℤ, x^3+y^3+z^3=114 → x+y+z≠4104 := by
  exact Adynatos.excludeTotal (p:=24623) (M:=935750) (H:=8) (by decide +kernel) (by decide +kernel) (Adynatos.smallPrime (by decide) (by decide +kernel)) (by decide +kernel)
