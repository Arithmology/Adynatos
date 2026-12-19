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
theorem ThreeCubes.survivors_390 : ThreeCubes.Survives 390 130 := by
  exact ThreeCubes.survives (by decide) simultaneous_390
