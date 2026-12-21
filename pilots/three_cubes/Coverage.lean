import FamilyCover
import CubesTrial

namespace ThreeCubes
open Adynatos.FamilyCover

def Local (k : ℤ) := ∀ M : ℕ, 0<M →
  ∃ x y z : ℤ, x^3+y^3-z^3 ≡ k [ZMOD (M:ℤ)]

theorem ofPasses {k n : ℤ} (p : Passes k n) : Local k := by
  intro M hm
  obtain ⟨t,a,b,_,_,_,row⟩ := p [M] (by simpa) 0
  refine ⟨3*t+b,3*t+a,3*t+a+b,?_⟩
  rw [sub_eq_add_neg,show -(3*t+a+b)^3=(-(3*t+a+b))^3 by ring]
  exact (row M (by simp)).2

theorem ofSolution {k x y z : ℤ} (eq : x^3+y^3+z^3=k) : Local k := by
  intro M _
  refine ⟨x,y,-z,?_⟩
  rw [show x^3+y^3-(-z)^3=k by rw [←eq]; ring]

/-- Every finite list of sparse rays and every finite list of moduli can
    be evaded simultaneously on all three absolute coordinates. -/
def Escapes (k : ℤ) := ∀ rs : List Ray, (∀ r ∈ rs, Sparse r) →
  ∀ ms : List ℕ, (∀ m ∈ ms, 0<m) → ∀ B : ℕ,
    ∃ x y z : ℤ, B<x ∧ x<y ∧ y+B<z ∧ 4*(z-y)≤x ∧
      ¬Hit rs x.natAbs ∧ ¬Hit rs y.natAbs ∧ ¬Hit rs z.natAbs ∧
      ∀ m ∈ ms, x^3+y^3+(-z)^3 ≡ k [ZMOD (m:ℤ)]

theorem escape {k : ℤ} (localSol : Local k) : Escapes k := by
  intro rs sparse ms pos B
  let M := ms.prod
  have pm : 0<M := Adynatos.LocalForms.productPos ms pos
  obtain ⟨u,v,w,eq⟩ := localSol M pm
  let L := B+M
  obtain ⟨s,hs,clear⟩ := gaps rs (16*L) (4*L)
  have pick (a : ℤ) (i : ℕ) (bound : i≤3*L) :
      ∃ x : ℤ, ↑s+↑i≤x ∧ x<↑s+↑i+↑M ∧ ¬Hit rs x.natAbs ∧ x ≡ a [ZMOD (M:ℤ)] := by
    let start : ℤ := ↑s+↑i
    have low := Int.emod_nonneg (a-start) (by omega : (M:ℤ)≠0)
    have high := Int.emod_lt_of_pos (a-start) (by omega : (0:ℤ)<M)
    refine ⟨start+(a-start)%M,by omega,by omega,?_,?_⟩
    · rintro ⟨r,hr,j,e⟩
      have := clear r hr (sparse r hr) j
      unfold L at *
      omega
    · simpa only [add_sub_cancel] using (Int.mod_modEq (a-start) M).add_left start
  obtain ⟨x,xl,xh,xm,xr⟩ := pick u 0 (by omega)
  obtain ⟨y,yl,yh,ym,yr⟩ := pick v L (by omega)
  obtain ⟨z,zl,zh,zm,zr⟩ := pick w (3*L) le_rfl
  have size : L=B+M := rfl
  refine ⟨x,y,z,by omega,by omega,by omega,by omega,xm,ym,zm,?_⟩
  intro m mem
  rw [show x^3+y^3+(-z)^3=x^3+y^3-z^3 by ring]
  exact ((((xr.pow 3).add (yr.pow 3)).sub (zr.pow 3)).trans eq).of_dvd
    (Int.ofNat_dvd.mpr (List.dvd_prod mem))

end ThreeCubes
