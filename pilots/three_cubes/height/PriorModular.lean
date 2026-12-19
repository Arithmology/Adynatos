import CubesTrial
open ThreeCubes
set_option maxHeartbeats 3000000

theorem simultaneous_114 : Passes 114 38 :=
  simultaneous (by decide : (114:ℤ) = 3*38) (by decide : Nat.Coprime 3 22)
    (x := 6) (y := 1) (z := -54) (X := 24) (Y := -16) (Z := -211)
    (by decide +kernel) (by decide +kernel)
#print axioms simultaneous_114

theorem simultaneous_390 : Passes 390 130 :=
  simultaneous (by decide : (390:ℤ) = 3*130) (by decide : Nat.Coprime 4 21)
    (x := 20) (y := 1) (z := -320) (X := 10) (Y := -11) (Z := -355)
    (by decide +kernel) (by decide +kernel)
#print axioms simultaneous_390

theorem simultaneous_627 : Passes 627 209 :=
  simultaneous (by decide : (627:ℤ) = 3*209) (by decide : Nat.Coprime 2 3)
    (x := 0) (y := 19) (z := -11) (X := 3) (Y := -5) (Z := -40)
    (by decide +kernel) (by decide +kernel)
#print axioms simultaneous_627

theorem simultaneous_633 : Passes 633 211 :=
  simultaneous (by decide : (633:ℤ) = 3*211) (by decide : Nat.Coprime 3 4)
    (x := 7) (y := -18) (z := -29) (X := -10) (Y := 97) (Z := -29)
    (by decide +kernel) (by decide +kernel)
#print axioms simultaneous_633

theorem simultaneous_732 : Passes 732 244 :=
  simultaneous (by decide : (732:ℤ) = 3*244) (by decide : Nat.Coprime 3 10)
    (x := 8) (y := -9) (z := -44) (X := 40) (Y := -83) (Z := -125)
    (by decide +kernel) (by decide +kernel)
#print axioms simultaneous_732

theorem simultaneous_921 : Passes 921 307 :=
  simultaneous (by decide : (921:ℤ) = 3*307) (by decide : Nat.Coprime 3 5)
    (x := 7) (y := -17) (z := -34) (X := 17) (Y := 2) (Z := -127)
    (by decide +kernel) (by decide +kernel)
#print axioms simultaneous_921

theorem simultaneous_975 : Passes 975 325 :=
  simultaneous (by decide : (975:ℤ) = 3*325) (by decide : Nat.Coprime 3 4)
    (x := 13) (y := -18) (z := -47) (X := 52) (Y := 13) (Z := -512)
    (by decide +kernel) (by decide +kernel)
#print axioms simultaneous_975

theorem impossible_4 : ∀ x y z : ℤ, x^3+y^3+z^3=4 → False :=
  obstruction 4 (by decide)
#print axioms impossible_4

theorem impossible_5 : ∀ x y z : ℤ, x^3+y^3+z^3=5 → False :=
  obstruction 5 (by decide)
#print axioms impossible_5

theorem represented_3 : ∃ x y z : ℤ, x^3+y^3+z^3=3 :=
  ⟨1,1,1,by decide +kernel⟩
#print axioms represented_3

theorem represented_6 : ∃ x y z : ℤ, x^3+y^3+z^3=6 :=
  ⟨2,-1,-1,by decide +kernel⟩
#print axioms represented_6

theorem represented_42 : ∃ x y z : ℤ, x^3+y^3+z^3=42 :=
  ⟨-80538738812075974,80435758145817515,12602123297335631,by decide +kernel⟩
#print axioms represented_42
