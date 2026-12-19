import Adynatos
import Rules
import Balance
import Allocation

open Adynatos
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Certified.result0 : ExcludedBalance [0, 1] [1, 0, 1] := by
  exact balanceRule (m:=4) (L:=[0, 1]) (N:=[1, 0, 1]) (by decide) (by decide +kernel)
#print axioms Certified.result0

theorem Certified.result1 : ExcludedBalance [1, 0, 1] [1, 0, 1] := by
  exact balanceRule (m:=3) (L:=[1, 0, 1]) (N:=[1, 0, 1]) (by decide) (by decide +kernel)
#print axioms Certified.result1

theorem Certified.result2 : ExcludedBalance [1, 1] [5, 1, 0, 3] := by
  exact balanceRule (m:=4) (L:=[1, 1]) (N:=[5, 1, 0, 3]) (by decide) (by decide +kernel)
#print axioms Certified.result2

theorem Certified.result3 : ¬ Assigned 2 3 10 := by
  exact noAssignment_sound (L:=2) (R:=3) (M:=10) (H:=2) (by decide +kernel)
#print axioms Certified.result3

theorem Certified.result4 : ¬ Assigned 4 13 351 := by
  exact noAssignment_sound (L:=4) (R:=13) (M:=351) (H:=7) (by decide +kernel)
#print axioms Certified.result4
