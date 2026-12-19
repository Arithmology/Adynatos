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
theorem SignedCubes.additive_633 : SignedCubes.AdditiveResult 633 211 ∧
    (∀ x y z : ℤ, x^3+y^3+z^3=633 → ((x+y+z)/3)%2 ∈ ([1] : List ℤ)) ∧
    (∀ x y z : ℤ, x^3+y^3+z^3=633 → ((x+y+z)/3)%5 ∈ ([0, 1, 3, 4] : List ℤ)) ∧
    (∀ x y z : ℤ, x^3+y^3+z^3=633 → ((x+y+z)/3)%9 ∈ ([2, 5, 8] : List ℤ)) ∧
    (∀ x y z j : ℤ, x^3+y^3+z^3=633 → x+y+z ≠ 633*(2*j)^2) := by
  have res : SignedCubes.AdditiveResult 633 211 := SignedCubes.additive (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨res,
    SignedCubes.baseFilter (k:=633) (n:=211) (by decide) (m:=2) (keep:=[1]) (by decide) (by decide +kernel),
    SignedCubes.baseFilter (k:=633) (n:=211) (by decide) (m:=5) (keep:=[0, 1, 3, 4]) (by decide) (by decide +kernel),
    SignedCubes.baseFilter (k:=633) (n:=211) (by decide) (m:=9) (keep:=[2, 5, 8]) (by decide) (by decide +kernel),
    SignedCubes.noSlice res (Adynatos.balanceRule (m:=2) (by decide) (by decide +kernel))⟩
