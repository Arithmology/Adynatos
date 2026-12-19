import LocalForms

open Adynatos.LocalForms

namespace ThreeCubes
set_option maxHeartbeats 3000000

def form (t a b : ℤ) := 9*t^3-a*b*(a+b+6*t)

theorem respectsForm : Respects form := by
  intro m t a b u v w ht ha hb
  exact ((ht.pow 3).mul_left 9).sub ((ha.mul hb).mul ((ha.add hb).add (ht.mul_left 6)))

theorem homogeneousForm : Homogeneous form 3 := by
  intro q t a b
  unfold form
  ring

theorem identity (t a b : ℤ) :
    (3*t+b)^3+(3*t+a)^3+(-(3*t+a+b))^3 = 3 * form t a b := by
  unfold form
  ring

/-- All tests use the same triple. These two equalities are required only modulo m. -/
def Passes (k n : ℤ) : Prop :=
  ∀ (ms : List ℕ), (∀ m ∈ ms, 0 < m) → ∀ L : ℕ,
    ∃ t a b : ℤ, (L:ℤ) < t ∧ t < a ∧ a < b ∧
      ∀ m ∈ ms, a*b*(a+b+6*t) ≡ 9*t^3-n [ZMOD (m:ℤ)] ∧
        (3*t+b)^3+(3*t+a)^3+(-(3*t+a+b))^3 ≡ k [ZMOD (m:ℤ)]

theorem simultaneous {k n : ℤ} (hk : k=3*n) {d e : ℕ} (co : d.Coprime e)
    {x y z X Y Z : ℤ} (h : form x y z = n * (d:ℤ)^3) (g : form X Y Z = n * (e:ℤ)^3) :
    Passes k n := by
  intro ms positive L
  obtain ⟨t,a,b,ht,ha,hb,sol⟩ :=
    everyModulus respectsForm homogeneousForm co h g ms.prod (productPos ms positive) L
  refine ⟨t,a,b,ht,ha,hb,?_⟩
  intro m mem
  have dv : (m:ℤ) ∣ (ms.prod:ℤ) := Int.ofNat_dvd.mpr (List.dvd_prod mem)
  constructor
  · have eq : a*b*(a+b+6*t) ≡ 9*t^3-n [ZMOD (ms.prod:ℤ)] := by
      have sub := (Int.ModEq.refl (9*t^3)).sub sol
      unfold form at sub
      rwa [sub_sub_cancel] at sub
    apply Int.modEq_iff_dvd.mpr
    by_contra bad
    exact AdynatosClaim_inherit_mod _ _ _ _ dv eq bad
  · rw [identity,hk]
    by_contra bad
    exact AdynatosClaim_weak_mod _ _ _ _ dv (sol.mul_left 3) bad

/-- An independent positive control for the modulo-nine obstruction. -/
theorem cubeResidue (x : ℤ) : x^3%9 = 0 ∨ x^3%9 = 1 ∨ x^3%9 = 8 := by
  have hx := ((Int.mod_modEq x 9).pow 3).eq
  rw [← hx]
  have choices : x%9=0 ∨ x%9=1 ∨ x%9=2 ∨ x%9=3 ∨ x%9=4 ∨
      x%9=5 ∨ x%9=6 ∨ x%9=7 ∨ x%9=8 := by omega
  rcases choices with h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide

theorem obstruction (k : ℤ) (hk : k%9=4 ∨ k%9=5) :
    ∀ x y z : ℤ, x^3+y^3+z^3=k → False := by
  intro x y z h
  have hx := cubeResidue x
  have hy := cubeResidue y
  have hz := cubeResidue z
  omega

end ThreeCubes
