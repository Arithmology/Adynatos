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
theorem SignedCubes.additive_114 : SignedCubes.AdditiveResult 114 38 ∧
    (∀ x y z : ℤ, x^3+y^3+z^3=114 → ((x+y+z)/3)%2 ∈ ([0] : List ℤ)) ∧
    (∀ x y z : ℤ, x^3+y^3+z^3=114 → ((x+y+z)/3)%5 ∈ ([0, 1, 2, 3] : List ℤ)) ∧
    (∀ x y z : ℤ, x^3+y^3+z^3=114 → ((x+y+z)/3)%7 ∈ ([1, 2, 3, 4, 5, 6] : List ℤ)) ∧
    (∀ x y z : ℤ, x^3+y^3+z^3=114 → ((x+y+z)/3)%9 ∈ ([0, 3, 6] : List ℤ)) ∧
    (∀ x y z j : ℤ, x^3+y^3+z^3=114 → x+y+z=114*(2*j)^2 → j%7 ∈ ([1, 2, 3, 4, 5, 6] : List ℤ)) ∧
    (∀ x y z j : ℤ, x^3+y^3+z^3=114 → x+y+z=114*(2*j)^2 → j%9 ∈ ([0, 3, 6] : List ℤ)) := by
  have res : SignedCubes.AdditiveResult 114 38 := SignedCubes.additive (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨res,
    SignedCubes.baseFilter (k:=114) (n:=38) (by decide) (m:=2) (keep:=[0]) (by decide) (by decide +kernel),
    SignedCubes.baseFilter (k:=114) (n:=38) (by decide) (m:=5) (keep:=[0, 1, 2, 3]) (by decide) (by decide +kernel),
    SignedCubes.baseFilter (k:=114) (n:=38) (by decide) (m:=7) (keep:=[1, 2, 3, 4, 5, 6]) (by decide) (by decide +kernel),
    SignedCubes.baseFilter (k:=114) (n:=38) (by decide) (m:=9) (keep:=[0, 3, 6]) (by decide) (by decide +kernel),
    SignedCubes.sliceFilter res (m:=7) (keep:=[1, 2, 3, 4, 5, 6]) (by decide) (by decide +kernel),
    SignedCubes.sliceFilter res (m:=9) (keep:=[0, 3, 6]) (by decide) (by decide +kernel)⟩
