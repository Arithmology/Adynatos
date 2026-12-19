import Reduction
import Sieve
import Rules
import Descent
import Spread
import Gap
import Allocation
import Pin
import Balance
import Cone
import Product
import Joint
import Exact
import Distance
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem SignedCubes.additive_390 : SignedCubes.AdditiveResult 390 130 ∧
    (∀ x y z : ℤ, x^3+y^3+z^3=390 → ((x+y+z)/3)%2 ∈ ([0] : List ℤ)) ∧
    (∀ x y z : ℤ, x^3+y^3+z^3=390 → ((x+y+z)/3)%7 ∈ ([1, 2, 3, 4, 5, 6] : List ℤ)) ∧
    (∀ x y z : ℤ, x^3+y^3+z^3=390 → ((x+y+z)/3)%9 ∈ ([2, 5, 8] : List ℤ)) ∧
    (∀ x y z j : ℤ, x^3+y^3+z^3=390 → x+y+z ≠ 390*(2*j)^2) := by
  have res : SignedCubes.AdditiveResult 390 130 := SignedCubes.additive (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨res,
    SignedCubes.baseFilter (k:=390) (n:=130) (by decide) (m:=2) (keep:=[0]) (by decide) (by decide +kernel),
    SignedCubes.baseFilter (k:=390) (n:=130) (by decide) (m:=7) (keep:=[1, 2, 3, 4, 5, 6]) (by decide) (by decide +kernel),
    SignedCubes.baseFilter (k:=390) (n:=130) (by decide) (m:=9) (keep:=[2, 5, 8]) (by decide) (by decide +kernel),
    SignedCubes.noSlice res (Adynatos.balanceRule (m:=9) (by decide) (by decide +kernel))⟩
