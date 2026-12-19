import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A limitation of affine descent on nonzero levels in any finite dimension. -/
namespace Adynatos.AffineCubic
variable {ι : Type} [Fintype ι]

def cubic (x : ι → ℚ) := ∑ i, x i ^ 3
def energy (x : ι → ℚ) := ∑ i, x i ^ 2
private def polar (x y : ι → ℚ) := ∑ i, x i ^ 2 * y i

private theorem diff (y x : ι → ℚ) :
    cubic (y+x)+cubic (y-x)-2*cubic y=6*polar x y := by
  unfold cubic polar
  rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

/-- Returning the defining polynomial up to a nonzero scalar forces a
    coordinate permutation. The identity is required on the whole space. -/
def Rigidity : Prop := ∀ {I : Type} [Fintype I] (A : (I → ℚ) →ₗ[ℚ] (I → ℚ))
    (b : I → ℚ) (k s : ℚ), k≠0 → s≠0 → (∀ x, cubic (A x+b)-k=s*(cubic x-k)) →
    b=0 ∧ s=1 ∧ (∃ σ : Equiv.Perm I, ∀ x i, A x (σ i)=x i) ∧
      ∀ x, energy (A x+b)=energy x

theorem rigid : Rigidity := by
  intro ι _ A b k s hk hs pres
  classical
  have pol (x y : ι → ℚ) : polar (A x) (A y+b)=s*polar x y := by
    have hp := pres (y+x)
    have hm := pres (y-x)
    rw [map_add,add_right_comm] at hp
    rw [map_sub,sub_add_eq_add_sub] at hm
    linarith only [hp,hm,pres y,diff (A y+b) (A x),congrArg (s*·) (diff y x)]
  let e (i j : ι) : ℚ := if i=j then 1 else 0
  have full : Function.Surjective A := by
    apply LinearMap.surjective_of_injective
    intro x y he
    funext i
    have h := pol (e i) x
    rw [he,pol] at h
    simpa [polar,e,ite_pow,ite_mul] using (mul_left_cancel₀ hs h).symm
  have zero : b=0 := by
    funext i
    obtain ⟨x,hx⟩ := full (e i)
    have h := pol x 0
    rw [hx] at h
    simpa [polar,e,ite_pow,ite_mul] using h
  subst b
  simp only [add_zero] at pres pol ⊢
  have scalar : s=1 := by
    have h := pres 0
    simp [cubic] at h
    apply mul_right_cancel₀ hk
    linarith only [h]
  subst s
  simp only [one_mul,sub_left_inj] at pres pol
  -- Mixed polar terms vanish. Surjectivity lets us select any output row.
  have disjoint (i j l : ι) (ne : i≠j) : A (e i) l * A (e j) l=0 := by
    obtain ⟨z,hz⟩ := full (e l)
    have h : polar (e i+e j) z=polar (e i) z+polar (e j) z := by
      unfold polar
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      by_cases a : i=m
      · subst m
        simp [e,Ne.symm ne]
      simp [e,a]
    have aux := pol (e i+e j) z
    rw [h,← pol (e i) z,← pol (e j) z,map_add,hz] at aux
    simp [polar,e] at aux
    linarith only [aux]
  have entry (i : ι) : ∃ j, A (e i) j ≠ 0 := by
    by_contra! h
    have hc := pres (e i)
    simp [cubic,h,e,ite_pow] at hc
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice entry
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have h := (mul_eq_zero.mp (disjoint i j (f i) ne)).resolve_left (hf i)
    rw [eq] at h
    exact hf j h
  let σ : Equiv.Perm ι := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have perm (x) (i : ι) : A x (σ i)=x i := by
    have off (l : ι) (ne : l≠σ i) : A (e i) l=0 := by
      obtain ⟨j,rfl⟩ := σ.surjective l
      have neq : i≠j := fun h => ne (by rw [h])
      exact (mul_eq_zero.mp (disjoint i j (σ j) neq)).resolve_right (hf j)
    have diag : A (e i) (σ i)=1 := by
      have h := pres (e i)
      unfold cubic at h
      rw [Finset.sum_eq_single_of_mem (σ i) (Finset.mem_univ _)
        (fun l _ ne => by simp [off l ne])] at h
      apply (show Odd 3 from ⟨1,rfl⟩).strictMono_pow.injective
      simpa [e,ite_pow] using h
    have h := pol (e i) x
    unfold polar at h
    rw [Finset.sum_eq_single_of_mem (σ i) (Finset.mem_univ _)
      (fun l _ ne => by simp [off l ne]),diag] at h
    simpa [e,ite_pow,ite_mul] using h
  refine ⟨True.intro,rfl,⟨σ,perm⟩,fun x => ?_⟩
  unfold energy
  rw [← Equiv.sum_comp σ (fun i => (A x i)^2)]
  simp only [perm]

end Adynatos.AffineCubic
