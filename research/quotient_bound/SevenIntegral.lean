import SevenNodes
import Mathlib.Algebra.Field.ZMod
namespace Seven
open Finset
set_option maxHeartbeats 1500000

/-- Two real evaluations and their two specializations modulo three.
The witnesses give the same affine polynomial at X and -Y. -/
def Lift (X Y : ℝ) (s : ℤ) (A B : ℝ) (p q : ZMod 3) : Prop :=
  ∃ c d : ℤ, A = c*X + d ∧ B = c*(-Y) + d ∧ p = c*(s:ZMod 3)+d ∧ q = d

variable {X Y : ℝ} {s t : ℤ} {A B C D : ℝ} {p q r z : ZMod 3}
lemma lift_int (a : ℤ) : Lift X Y s a a a a := ⟨0,a,by simp⟩
lemma lift_X : Lift X Y s X (-Y) s 0 := ⟨1,0,by simp⟩
lemma lift_Y (h : X-Y=s) : Lift X Y s Y (-X) 0 (-(s:ZMod 3)) := by
  refine ⟨1,-s,?_,?_,?_,?_⟩ <;> push_cast <;> first | ring1 | linarith
lemma Lift.add (h : Lift X Y s A B p q) (g : Lift X Y s C D r z) :
    Lift X Y s (A+C) (B+D) (p+r) (q+z) := by
  obtain ⟨a,b,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl,rfl,rfl⟩ := g
  refine ⟨a+c,b+d,?_,?_,?_,?_⟩ <;> push_cast <;> ring

structure Quad (X Y : ℝ) (s t : ℤ) : Prop where
  sub : X-Y = s
  mul : X*Y = t
  zero : (t:ZMod 3) = 0

lemma Lift.mul (k : Quad X Y s t) (h : Lift X Y s A B p q) (g : Lift X Y s C D r z) :
    Lift X Y s (A*C) (B*D) (p*r) (q*z) := by
  obtain ⟨a,b,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨c,d,rfl,rfl,rfl,rfl⟩ := g
  refine ⟨a*c*s+a*d+b*c,a*c*t+b*d,?_,?_,?_,?_⟩ <;> push_cast
  · rw [← k.sub,← k.mul];ring
  · rw [← k.sub,← k.mul];ring
  · rw [k.zero];ring
  · rw [k.zero];ring

lemma Lift.pow (k : Quad X Y s t) (h : Lift X Y s A B p q) (n : ℕ) :
    Lift X Y s (A^n) (B^n) (p^n) (q^n) := by
  induction n with
  | zero => simpa using (lift_int (X:=X) (Y:=Y) (s:=s) 1)
  | succ n ih => simp only [pow_succ]; exact ih.mul k h

lemma Lift.sum (f g : ℕ → ℝ) (m l : ℕ → ZMod 3) (S : Finset ℕ)
    (h : ∀ i, Lift X Y s (f i) (g i) (m i) (l i)) :
    Lift X Y s (∑ i ∈ S, f i) (∑ i ∈ S, g i) (∑ i ∈ S, m i) (∑ i ∈ S, l i) := by
  induction S using Finset.induction_on with
  | empty => simpa using (lift_int (X:=X) (Y:=Y) (s:=s) 0)
  | @insert a S ha ih => simp only [sum_insert ha]; exact (h a).add ih

lemma odd_form (n : ℕ) (hn : Odd n) (x y : ℝ) : form n (-x) (-y) = - form n x y := by
  rw [form,form,← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ n := by simpa using hi
  rw [neg_eq_neg_one_mul x,neg_eq_neg_one_mul y,mul_pow,mul_pow]
  have e : (-1:ℝ)^i * (-1:ℝ)^(n-i) = -1 := by rw [← pow_add,Nat.add_sub_of_le h,hn.neg_one_pow]
  linear_combination (wt n i:ℝ) * x^i * y^(n-i) * e

lemma lift_form (k : Quad X Y s t) (n : ℕ) (hn : Odd n) :
    ∃ r : ZMod 3, Lift X Y s (form n Y X) (-form n X Y) ((wt n 0 : ZMod 3) * s^n) r := by
  have H := Lift.sum (X:=X) (Y:=Y) (s:=s)
    (fun i => (wt n i:ℝ)*Y^i*X^(n-i))
    (fun i => (wt n i:ℝ)*(-X)^i*(-Y)^(n-i))
    (fun i => (wt n i:ZMod 3)*0^i*(s:ZMod 3)^(n-i))
    (fun i => (wt n i:ZMod 3)*(-(s:ZMod 3))^i*0^(n-i))
    (range (n+1)) (by
      intro i
      have hw : Lift X Y s (wt n i) (wt n i) (wt n i) (wt n i) := by
        simpa using (lift_int (X:=X) (Y:=Y) (s:=s) (wt n i))
      exact (hw.mul k ((lift_Y k.sub).pow k i)).mul k (lift_X.pow k _))
  rw [sum_eq_single_of_mem (f:=fun i => (wt n i:ZMod 3)*0^i*(s:ZMod 3)^(n-i))
    0 (by simp) (by intro i _ ne; simp [zero_pow ne]),pow_zero,mul_one,Nat.sub_zero] at H
  rw [← odd_form n hn X Y]
  exact ⟨_,H⟩

theorem integral_gap (k : Quad X Y s t) (ns : (s:ZMod 3) ≠ 0)
    (n : ℕ) (hn : Odd n) (c w : ℤ) (hc : (c:ZMod 3)=0) (hw : (w:ZMod 3) ≠ 0)
    (hp : 0 < X+Y) :
    X+Y ≤ |(c-X*w)*form n Y X + (c+Y*w)*form n X Y| := by
  obtain ⟨r,h⟩ := lift_form k n hn
  have e := ((lift_int c).add (lift_X.mul k (lift_int (-w)))).mul k h
  obtain ⟨a,b,ha,hb,hm,hl⟩ := e
  have na : a ≠ 0 := by
    intro he
    rw [he,Int.cast_zero,zero_mul,zero_add,← hl,hc] at hm
    have ne : (wt n 0:ZMod 3) ≠ 0 := fun h0 => wt0 n ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    simp [ne,hw,ns] at hm
  have aa : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs na
  push_cast at ha hb
  have eq : (c-X*w)*form n Y X + (c+Y*w)*form n X Y = (a:ℝ)*(X+Y) := by
    linear_combination ha - hb
  rw [eq,abs_mul,abs_of_pos hp]
  exact le_mul_of_one_le_left hp.le aa
