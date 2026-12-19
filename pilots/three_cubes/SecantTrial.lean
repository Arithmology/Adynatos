import Product
import Secant

namespace SignedCubes
open Adynatos.Secant

private theorem high {x y z : ℤ} (h : 204<x+y+z)
    (hx : x≤204) (hy : y≤204) (hz : z≤204) : 1000<x^3+y^3+z^3 := by
  have pair {u v : ℤ} (hp : 0<u+v) : 0≤u^3+v^3 := by
    have := cubeMono (show -u≤v by omega)
    rw [neg_pow] at this
    norm_num at this
    omega
  have large {u : ℤ} (hu : 11≤u) : 1000<u^3 :=
    lt_of_lt_of_le (by decide : (1000:ℤ)<11^3) (cubeMono hu)
  by_cases a : 11≤x
  · have := pair (u:=y) (v:=z) (by omega)
    have := large a
    omega
  by_cases b : 11≤y
  · have := pair (u:=x) (v:=z) (by omega)
    have := large b
    omega
  have := pair (u:=x) (v:=y) (by omega)
  have := large (u:=z) (by omega)
  omega

theorem box {k : ℤ} (plan : Pilot k) (win : window k 204=true) : Floor 1 1 1 k 205 := by
  intro x y z eq
  simp only [form,one_mul] at eq
  have hs := onSplit plan (fun s _ => 204<s)
    (fun _ _ _ _ _ sg h => outside plan win sg h) x y z eq
  have hk := plan.1
  unfold radius
  by_contra! h
  simp only [max_lt_iff,abs_lt] at h
  by_cases pos : 204<x+y+z
  · have := high pos (by omega) (by omega) (by omega)
    omega
  have hsum : 204< -(x+y+z) := (lt_abs.mp hs).resolve_left pos
  have g := high (x:=-x) (y:=-y) (z:=-z) (by omega) (by omega) (by omega) (by omega)
  norm_num [neg_pow] at g
  omega

/-- Exhibit a certified move and cover every anchor passing the same test. -/
def Trial (k d p q r : ℤ) := Anchor 1 1 1 k 205 d p q r ∧
  ∀ D P Q R, Anchor 1 1 1 k 205 D P Q R → Blocked 1 1 1 k 205 D P Q R

theorem trial {k d p q r : ℤ} (plan : Pilot k) (win : window k 204=true)
    (hp : Anchor 1 1 1 k 205 d p q r) : Trial k d p q r :=
  ⟨hp,fun _ _ _ _ => blocked (box plan win)⟩

end SignedCubes
