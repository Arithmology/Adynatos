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
theorem SignedCubes.additive_732 : SignedCubes.AdditiveResult 732 244 ∧
    (∀ x y z : ℤ, x^3+y^3+z^3=732 → ((x+y+z)/3)%2 ∈ ([0] : List ℤ)) ∧
    (∀ x y z : ℤ, x^3+y^3+z^3=732 → ((x+y+z)/3)%5 ∈ ([0, 1, 2, 4] : List ℤ)) ∧
    (∀ x y z : ℤ, x^3+y^3+z^3=732 → ((x+y+z)/3)%27 ∈ ([1, 4, 10, 13, 19, 22] : List ℤ)) ∧
    (∀ x y z j : ℤ, x^3+y^3+z^3=732 → x+y+z=732*(2*j)^2 → j%27 ∈ ([1, 4, 5, 8, 10, 13, 14, 17, 19, 22, 23, 26] : List ℤ)) := by
  have res : SignedCubes.AdditiveResult 732 244 := SignedCubes.additive (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨res,
    SignedCubes.baseFilter (k:=732) (n:=244) (by decide) (m:=2) (keep:=[0]) (by decide) (by decide +kernel),
    SignedCubes.baseFilter (k:=732) (n:=244) (by decide) (m:=5) (keep:=[0, 1, 2, 4]) (by decide) (by decide +kernel),
    SignedCubes.baseFilter (k:=732) (n:=244) (by decide) (m:=27) (keep:=[1, 4, 10, 13, 19, 22]) (by decide) (by decide +kernel),
    SignedCubes.sliceFilter res (m:=27) (keep:=[1, 4, 5, 8, 10, 13, 14, 17, 19, 22, 23, 26]) (by decide) (by decide +kernel)⟩
