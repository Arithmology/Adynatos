import LocalSeven
import BandLimit

namespace Trials
open Adynatos.Refutation.Product

def Signed (k : ℤ) := Survives 3 32 11 (fun h => 2*h) (fun h => h^3-k)

private theorem lift {k : ℤ}
    (loc : ∀ m : ℕ, 0<m → ∃ h u v : ℤ, 3*u*v*(2*h+u+v) ≡ h^3-k [ZMOD (m:ℤ)]) :
    Signed k := by
  apply survivesBand (by decide) _ _ loc
  · intro m a b eq
    exact ⟨eq.mul_left 2,(eq.pow 3).sub_right k⟩
  intro u hu
  refine ⟨4*u+|k|,?_⟩
  intro h hh
  constructor
  · have := abs_nonneg k
    omega
  suffices 3*u^2*(2*h+2*u) ≤ h^3-|k| by linarith [le_abs_self k]
  obtain ⟨w,hw,eq⟩ : ∃ w : ℤ, 0≤w ∧ h=4*u+|k|+1+w :=
    ⟨h-(4*u+|k|+1),by omega,by omega⟩
  rw [eq,←sub_nonneg]
  ring_nf
  positivity

theorem signs {k n : ℤ} (hk : k=3*n) (src : ThreeCubes.Passes k n) :
    Signed k ∧ Signed (-k) := by
  have point : ∀ m : ℕ, 0<m → ∃ h u v : ℤ,
      3*u*v*(2*h+u+v) ≡ h^3-k [ZMOD (m:ℤ)] := by
    intro m hm
    obtain ⟨t,a,b,_,_,_,ok⟩ := src [m] (by simp [hm]) 0
    refine ⟨3*t,a,b,?_⟩
    rw [hk]
    convert (ok m (by simp)).1.mul_left 3 using 1 <;> ring
  refine ⟨lift point,lift ?_⟩
  intro m hm
  obtain ⟨h,u,v,e⟩ := point m hm
  refine ⟨-h,-u,-v,?_⟩
  convert e.neg using 1 <;> ring

end Trials
