import Reduction
import Sieve
import Rules
import Descent
import Spread
import Height
import Cone
import Product
import Global
import Survival
import Links
import LocalForms
import CubesTrial
import PriorModular
import Survivors
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem SignedCubes.height_114 : SignedCubes.GlobalBound 114 411264 := by
  apply SignedCubes.globalBound (H:=7) (u:=4) (v:=1) (R:=714) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    _ (by decide) (by decide) (by decide) (by decide) (by decide)
  intro s N K x t hs eq sg hx xs dt dn
  apply Adynatos.sparseGap (q:=(1)*s^1*x^0 + (-1)*s^0*x^1) (M:=12) (d:=3) (e:=1) (f:=4) (n:=1)
    (K:=K) (k:=114) dt dn (by linear_combination -4*eq) hs hx xs
    (by rw [abs_le]; omega) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  intro small
  omega
