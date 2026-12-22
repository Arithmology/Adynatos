import LocalForms
import CubicLift

namespace Controls
open Adynatos.LocalForms Adynatos.CubicImage

def Local (F : ℤ → ℤ → ℤ) := ∀ m : ℕ, 0<m → ∃ t v : ℤ, F t v ≡ 0 [ZMOD m]

private theorem assemble {F : ℤ → ℤ → ℤ}
    (resp : ∀ {m t v x y : ℤ}, t ≡ x [ZMOD m] → v ≡ y [ZMOD m] → F t v ≡ F x y [ZMOD m])
    (odd : ∀ u : ℕ, u.Coprime 2 → ∃ t v : ℤ, F t v ≡ 0 [ZMOD u])
    (two : ∀ n : ℕ, ∃ t v : ℤ, F t v ≡ 0 [ZMOD (2^n:ℕ)]) : Local F := by
  intro m hm
  obtain ⟨u,v,n,mul,ud,hn,vd⟩ := partition 2 m hm
  have uv : u.Coprime v := by
    by_contra bad
    exact AdynatosClaim_coprime_right u 2 v n ud hn vd bad
  rw [mul] at hm
  obtain ⟨a,b,ab⟩ := odd u ud
  obtain ⟨c,d,cd⟩ := two n
  obtain ⟨x,_,xa,xc⟩ := combine uv hm a c 0
  obtain ⟨y,_,yb,yd⟩ := combine uv hm b d 0
  refine ⟨x,y,?_⟩
  rw [mul,Nat.cast_mul]
  exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using uv)).mp
    ⟨(resp xa yb).trans ab,(resp xc yd).trans (cd.of_dvd (Int.ofNat_dvd.mpr vd))⟩

theorem variableLocal : Local (fun t v => 4*(t^2+1)*v*(v+1)-(t^3+8*t-1)) := by
  apply assemble
  · intro m t v x y e f
    exact (((((e.pow 2).add_right 1).mul_left 4).mul f).mul (f.add_right 1)).sub
      (((e.pow 3).add (e.mul_left 8)).sub_right 1)
  · intro u co
    refine ⟨0,-u.gcdB 2,?_⟩
    have h : (u.gcdB 2)*2 ≡ 1 [ZMOD u] := by simpa using inv co
    convert (h.sub_right 1).pow 2 using 1 <;> ring
  intro n
  obtain ⟨z,h⟩ := digits (p:=2) (by decide) n 1 3 11 8 1 (by decide) (by decide)
  refine ⟨1+z,0,Int.modEq_iff_dvd.mpr ?_⟩
  convert h using 1
  ring

theorem quarticLocal : Local (fun t v =>
    4*(t^2+1)*v*(v+t)-(t^2+1)*(t^4+14*t^2+1)) := by
  apply assemble
  · intro m t v x y e f
    have a := (e.pow 2).add_right 1
    exact ((((a.mul_left 4).mul f).mul (f.add e))).sub
      (a.mul (((e.pow 4).add ((e.pow 2).mul_left 14)).add_right 1))
  · intro u co
    refine ⟨0,u.gcdB 2,?_⟩
    have h : (u.gcdB 2)*2 ≡ 1 [ZMOD u] := by simpa using inv co
    convert (h.pow 2).sub_right 1 using 1 <;> ring
  intro n
  obtain ⟨z,h⟩ := digits (p:=2) (by decide) n 0 1 1 (-4) 1 (by decide) (by decide)
  refine ⟨1,z,Int.modEq_iff_dvd.mpr ?_⟩
  convert dvd_mul_of_dvd_right h (-8) using 1
  ring

end Controls
