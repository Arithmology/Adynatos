import ShiftNorm

namespace Check.Surface
open Adynatos.Pure Adynatos.Pure.ShiftData

def digit (i j : ZMod 9) : ZMod 3 :=
  ((i.val/3:ℕ):ZMod 3) +
  match i.val%3, j.val%3 with
  | 0,2 => 2
  | 0,_ => 0
  | 1,1 => 1
  | 1,_ => 2
  | _,2 => 0
  | _,_ => 1

def readTwo (u v w : ZMod 9) := digit (v*u^5) (w*u^5)
def two (x : T ℤ) := readTwo (x.a-x.b+x.c) (x.b-2*x.c) x.c
def six (x : T ℤ) : ZMod 3 := x.a*(x.b-x.c:ZMod 3) - (x.b:ZMod 3)^2

end Check.Surface
