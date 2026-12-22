import BranchLift
import PeriodicSeparation
import LiftDigits

namespace Check.Branches
open Adynatos Adynatos.LocalForms Adynatos.Periodic

set_option maxHeartbeats 3200000
def F (x u v : ℤ) := 125*x^3-355*u^3-284*v^3

theorem near (r s : ℤ) (hr : r%3=2) (hs : s%3=1) (n : ℕ) :
    ∃ x : ℤ, F x (-r) (-s) ≡ 2 [ZMOD (3:ℤ)^n] := by
  obtain ⟨D,hD⟩ : ∃ D : ℤ, -127+355*r^3+284*s^3 = 9*D := by
    obtain ⟨i,rfl⟩ : ∃ i : ℤ, r = -1+3*i := ⟨(r+1)/3,by omega⟩
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, s = 1+3*j := ⟨s/3,by omega⟩
    exact ⟨-22+355*(i-3*i^2+3*i^3)+284*(j+3*j^2+3*j^3),by ring⟩
  let f (t : ℤ) := 375*(t+D)^3-375*(t+D)^2+125*(t+D)+D
  have base : 3 ∣ f 0 := ⟨125*D^3-125*D^2+42*D,by unfold f;ring⟩
  have linear (i j : ℤ) (_ : 3 ∣ i) (_ : 3 ∣ j) :
      ∃ h : ℤ, f j-f i=(j-i)*(125+3*h) :=
    ⟨125*((i+D)^2+(i+D)*(j+D)+(j+D)^2-(i+D)-(j+D)),by unfold f;ring⟩
  obtain ⟨t,_,_,_,good⟩ := liftDigits (d:=3) (inv:=2) (D:=125)
    (by decide) (by decide) base linear 0 (dvd_zero _) n 0
  rw [sub_zero] at good
  refine ⟨-1+3*(t+D),Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)⟩
  rw [show F (-1+3*(t+D)) (-r) (-s)-2 = 9*f t by unfold F f;linear_combination hD]
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by omega)) good) _

def left (N : ℤ) := ∃ x : ℤ, N = 125*x^3-2

def right (h : ℕ) (r s N : ℤ) :=
  ∃ y z : ℤ, y ≡ r [ZMOD (3:ℤ)^h] ∧ z ≡ s [ZMOD (3:ℤ)^h] ∧ N = -355*y^3-284*z^3

private theorem grow {x : ℤ} (hx : 2 < x) : x ≤ x^3 := by
  rw [pow_succ]
  exact le_mul_of_one_le_left (by omega) (by nlinarith)

theorem overlap (h : ℕ) (r s : ℤ) (hr : r%3=2) (hs : s%3=1) :
    Collide left (right h r s) := by
  intro m hm H
  have resp : Respects F := by
    intro m x y z u v w i j l
    exact (((i.pow 3).mul_left 125).sub ((j.pow 3).mul_left 355)).sub ((l.pow 3).mul_left 284)
  have hom : Homogeneous F 3 := by intro q x y z; unfold F; ring
  obtain ⟨x,u,v,hx,hu,hv,eu,ev,eq⟩ :=
    branch (d:=3) (x:=1) (y:=1) (z:=-1) (k:=2) resp hom (by decide)
      (by decide) (near r s hr hs) m hm h (max H 2)
  have gx := grow (x:=x) (by omega)
  have gu := grow (x:=u) (by omega)
  have gv := grow (x:=v) (by omega)
  refine ⟨125*x^3-2,355*u^3+284*v^3,by omega,by omega,⟨x,rfl⟩,
    ⟨-u,-v,by simpa using eu.neg,by simpa using ev.neg,by ring⟩,?_⟩
  rw [Int.modEq_iff_dvd] at eq ⊢
  convert eq using 1
  unfold F
  ring

theorem obstruction (h : ℕ) (r s : ℤ) (hr : r%3=2) (hs : s%3=1) :
    ¬Separated left (right h r s) :=
  (criterion _ _).mp (overlap h r s hr hs)

end Check.Branches
