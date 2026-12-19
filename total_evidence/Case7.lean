import Reduction
import Sieve
import Rules
import Allocation
import Fixed
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem SignedCubes.total_921_237 : ∀ x y z : ℤ, x^3+y^3+z^3=921 → x+y+z≠237 := by
  exact Adynatos.excludeTotal (p:=1223) (M:=3628) (H:=2) (by decide +kernel) (by decide +kernel) (Adynatos.smallPrime (by decide) (by decide +kernel)) (by decide +kernel)
