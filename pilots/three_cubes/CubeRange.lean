import DivisorRange
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Positivity

namespace SignedCubes.Range
open Adynatos.DivisorRange
set_option maxHeartbeats 3200000

def possible (N : ℕ) : Bool :=
  decide (N%9≤2 ∨ 7≤N%9) && decide (N%7≤2 ∨ 5≤N%7)

theorem localTest (x y : ℤ) : possible (x^3+y^3).natAbs = true := by
  have one (m : ℕ) (pos : 0 < (m:ℤ))
      (table : (List.range m).all (fun i => decide ((i:ℤ)^3%m≤1 ∨ (i:ℤ)^3%m=m-1))=true)
      (z : ℤ) : z^3%m≤1 ∨ z^3%m=m-1 := by
    have row := List.all_eq_true.mp table (z%m).toNat (List.mem_range.mpr
      (by have := Int.emod_lt_of_pos z pos; omega))
    have h := of_decide_eq_true row
    have eq := (Int.mod_modEq z m).pow 3
    unfold Int.ModEq at eq
    rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'),eq] at h
  have u := one 9 (by decide) (by decide +kernel) x
  have v := one 9 (by decide) (by decide +kernel) y
  have r := one 7 (by decide) (by decide +kernel) x
  have t := one 7 (by decide) (by decide +kernel) y
  simp only [possible,Bool.and_eq_true,decide_eq_true_eq]
  norm_num at u v r t
  constructor
  · clear r t
    omega
  · clear u v
    omega

theorem cube (x : ℤ) : x^3 ≡ x [ZMOD 6] := by
  have h := (Int.mod_modEq x 6).pow 3
  apply h.symm.trans
  apply Int.ModEq.trans _ (Int.mod_modEq x 6)
  have := Int.emod_nonneg x (by decide : (6:ℤ)≠0)
  have := Int.emod_lt_of_pos x (by decide : (0:ℤ)<6)
  rcases (show x%6=0 ∨ x%6=1 ∨ x%6=2 ∨ x%6=3 ∨ x%6=4 ∨ x%6=5 by omega)
    with e|e|e|e|e|e <;> rw [e] <;> decide

def slice (k z : ℤ) : Bool :=
  let N := (k-z^3).natAbs
  !possible N || check 4 1 3 6 N (z.natAbs/3+5)

theorem sliceClosed {k x y z : ℤ} (test : slice k z=true)
    (eq : x^3+y^3+z^3=k) : False := by
  have res : k-z^3=x^3+y^3 := by omega
  simp only [slice,res,localTest,Bool.not_true,Bool.false_or] at test
  let Q := x^2-x*y+y^2
  have h : x^3+y^3=(x+y)*Q := by unfold Q; ring
  have hs : 4*Q=(x+y)^2+3*(x-y)^2 := by unfold Q; ring
  have hq : 0≤Q := by nlinarith [sq_nonneg (x+y),sq_nonneg (x-y)]
  have he : (x^3+y^3).natAbs=(x+y).natAbs*Q.natAbs := by rw [h,Int.natAbs_mul]
  apply excluded (d:=(x+y).natAbs) (w:=(x-y).natAbs) (by decide) (by decide) test
  · exact ⟨_,he⟩
  · have cong := (cube x).add (cube y)
    rw [h] at cong ⊢
    unfold Int.ModEq at cong
    rcases le_total 0 (x+y) with pos|neg
    · have := mul_nonneg pos hq
      omega
    · have := mul_nonpos_of_nonpos_of_nonneg neg hq
      omega
  · have lift : 4*Q.natAbs=(x+y).natAbs*(x+y).natAbs+3*((x-y).natAbs*(x-y).natAbs) := by
      have hh : (4:ℤ)*Q.natAbs=((x+y).natAbs:ℤ)^2+3*((x-y).natAbs:ℤ)^2 := by
        rw [Int.natAbs_of_nonneg hq,Int.natCast_natAbs,Int.natCast_natAbs,sq_abs,sq_abs,hs]
      rw [sq,sq] at hh
      exact_mod_cast hh
    rw [he,mul_left_comm,lift,one_mul]

def test (k : ℤ) (B : ℕ) :=
  (List.range (2*B+1)).all fun i => slice k ((i:ℤ)-B)

theorem closed {k : ℤ} {B : ℕ} (ok : test k B=true) (x y z : ℤ)
    (bound : |z|≤B) (eq : x^3+y^3+z^3=k) : False := by
  rw [abs_le] at bound
  have row := List.all_eq_true.mp ok (z+B).toNat (List.mem_range.mpr (by omega))
  rw [show ((z+B).toNat:ℤ)-B=z by omega] at row
  exact sliceClosed row eq

end SignedCubes.Range
