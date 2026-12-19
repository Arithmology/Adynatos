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
theorem SignedCubes.additive_975 : SignedCubes.AdditiveResult 975 325 ∧
    (∀ x y z : ℤ, x^3+y^3+z^3=975 → ((x+y+z)/3)%2 ∈ ([1] : List ℤ)) ∧
    (∀ x y z : ℤ, x^3+y^3+z^3=975 → ((x+y+z)/3)%7 ∈ ([1, 2, 3, 4, 5, 6] : List ℤ)) ∧
    (∀ x y z : ℤ, x^3+y^3+z^3=975 → ((x+y+z)/3)%27 ∈ ([1, 4, 10, 13, 19, 22] : List ℤ)) ∧
    (∀ x y z j : ℤ, x^3+y^3+z^3=975 → x+y+z ≠ 975*(2*j)^2) := by
  have res : SignedCubes.AdditiveResult 975 325 := SignedCubes.additive (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨res,
    SignedCubes.baseFilter (k:=975) (n:=325) (by decide) (m:=2) (keep:=[1]) (by decide) (by decide +kernel),
    SignedCubes.baseFilter (k:=975) (n:=325) (by decide) (m:=7) (keep:=[1, 2, 3, 4, 5, 6]) (by decide) (by decide +kernel),
    SignedCubes.baseFilter (k:=975) (n:=325) (by decide) (m:=27) (keep:=[1, 4, 10, 13, 19, 22]) (by decide) (by decide +kernel),
    SignedCubes.noSlice res (Adynatos.balanceRule (m:=2) (by decide) (by decide +kernel))⟩
