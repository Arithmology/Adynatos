import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

namespace Adynatos
namespace CubeSymbol
open Finset
set_option maxHeartbeats 1200000

private lemma orbitDvd {α : Type*} (s : Finset α) (f : α → α) (k : ℕ)
    (step : ∀ x ∈ s, f x ∈ s ∧ f x ≠ x ∧
      (k = 2 ∧ f (f x) = x ∨ k = 3 ∧ f (f (f x)) = x)) :
    k ∣ s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · simp [h]
    have reduce (u : Finset α) (hu : u ⊆ s) (hxu : x ∈ u) (hsize : u.card = k)
        (closed : ∀ y ∈ s, f y ∈ u → y ∈ u) : k ∣ s.card := by
      have sub : s \ u ⊂ s := ⟨sdiff_subset, fun h ↦ (mem_sdiff.mp (h hx)).2 hxu⟩
      have recu := ih _ sub (fun y hy ↦ by
        obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
        exact ⟨mem_sdiff.mpr ⟨(step y hy).1,mt (closed y hy) hn⟩, (step y hy).2⟩)
      simpa [card_sdiff_add_card_eq_card hu] using dvd_add recu (show k ∣ u.card by rw [hsize])
    obtain ⟨hy,ne,h⟩ := step x hx
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · refine reduce {f x,x} (by intro a ha; simp at ha; grind) (by simp) (by simp [ne]) ?_
      intro y why
      have e : f (f y) = y := by simpa using (step y why).2.2
      simp only [mem_insert, mem_singleton]
      rintro (a | a)
      · exact Or.inr (by rw [← e, a, h])
      · exact Or.inl (by rw [← e, a])
    · have hz := (step (f x) hy).1
      have ne' := (step (f x) hy).2.1
      have ne'' : f (f x) ≠ x := fun he ↦ ne (by grind)
      refine reduce {f (f x),f x,x} (by intro a ha; simp at ha; grind) (by simp)
        (by simp [ne,ne',ne'']) ?_
      intro y why
      have e : f (f (f y)) = y := by simpa using (step y why).2.2
      simp only [mem_insert, mem_singleton]
      grind

variable {F : Type*} [Field F] [Fintype F]

/-- The nontrivial fibers of the Jacobi summand have even size when 2 is
a cube, and size divisible by 3 via cyclic permutation of the three slots. -/
private lemma six {χ : MulChar F ℂ} (hc : χ ^ 3 = 1) (two : χ 2 = 1)
    {w : ℂ} (nz : w ≠ 0) (ne : w ≠ 1) [DecidableEq ℂ] :
    6 ∣ #{x : F | χ (x*(1-x)) = w} := by
  let s : Finset F := {x : F | χ (x*(1-x)) = w}
  have value (x : F) (hx : x ∈ s) : χ (x*(1-x)) = w := (mem_filter.mp hx).2
  have twoD : 2 ∣ s.card := by
    refine orbitDvd s (fun x ↦ 1-x) 2 ?_
    intro x hx
    have e := value x hx
    refine ⟨mem_filter.mpr ⟨mem_univ _, by simpa [mul_comm] using e⟩, ?_, by simp⟩
    intro h
    have hh : 2*x = 1 := by linear_combination -h
    have c := congrArg χ hh
    rw [map_mul,two,one_mul,map_one] at c
    exact ne (by rw [← e,h,map_mul,c,one_mul])
  have threeD : 3 ∣ s.card := by
    let f := fun x : F ↦ (1-x)⁻¹
    refine orbitDvd s f 3 ?_
    intro x hx
    have e := value x hx
    have hn : x*(1-x) ≠ 0 := fun h ↦ nz (by rw [← e,h,MulChar.map_zero])
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp hn
    have c : χ ((x-1)^3) = 1 := by
      rw [map_pow,← MulChar.pow_apply' χ (by decide : 3 ≠ 0),hc]
      exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (by grind))
    refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_, Or.inr ⟨rfl,?_⟩⟩
    · have h : f x * (1-f x) * (x-1)^3 = x*(1-x) := by
        unfold f
        field_simp
        ring
      rw [← e,← h,map_mul χ _ ((x-1)^3),c,mul_one]
    · intro h
      have h' : x*(1-x) = 1 := by exact (congrArg (· * (1-x)) h).symm.trans (inv_mul_cancel₀ b)
      exact ne (by rw [← e,h',map_one])
    · have h : 1-f x = -x/(1-x) := by unfold f; field_simp; ring
      change (1-(1-f x)⁻¹)⁻¹ = x
      rw [h]
      field_simp
      ring
  change 6 ∣ s.card
  omega

/-- The direction of Gauss's cubic criterion needed for prime divisors.
A split odd prime at which 2 is a cube is an Eisenstein norm with
second coordinate a multiple of six. -/
theorem norm_of_cube {p : ℕ} [hp : Fact p.Prime] (split : 3 ∣ p-1)
    (two : ∃ t : ZMod p, t^3 = 2) :
    ∃ r s : ℤ, r^2-r*s+s^2 = (p : ℤ) ∧ 6 ∣ s := by
  classical
  let w := Complex.exp (2 * Real.pi * Complex.I / (↑(3:ℕ) : ℂ))
  have prim : IsPrimitiveRoot w 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have w3 := prim.pow_eq_one
  have n1 := prim.ne_one (by decide)
  have n0 : w ≠ 0 := by intro h; simp [h] at w3
  have rel : w^2 + w + 1 = 0 := by
    apply (mul_eq_zero.mp (show (w-1)*(w^2+w+1)=0 by linear_combination w3)).resolve_left
    exact sub_ne_zero.mpr n1
  have n2 : w^2 ≠ 1 := fun h ↦ n1 (by linear_combination w3 - w*h)
  have nd : w^2 ≠ w := fun h ↦ n2 (by linear_combination w3 - w*h)
  obtain ⟨χ,hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) (by rwa [ZMod.card]) prim
  have hc : χ^3 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have non : χ ≠ 1 := by intro h; simp [h] at hχ
  have sq : χ*χ ≠ 1 := by
    intro h
    rw [pow_succ,sq, h, one_mul] at hc
    exact non hc
  have inv : χ⁻¹ = χ^2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ',hc]
  have two' : χ 2 = 1 := by
    obtain ⟨t,ht⟩ := two
    have tn : t ≠ 0 := by
      intro h
      have h2 : (2 : ZMod p) ≠ 0 := by
        have hlt : 2 < p := by have := hp.out.two_le; omega
        intro h2
        have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
        exact (not_le_of_gt hlt) (Nat.le_of_dvd (by decide) hdiv)
      exact h2 (by rw [← ht,h]; simp)
    rw [← ht,map_pow,← MulChar.pow_apply' χ (by decide : 3 ≠ 0),hc]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr tn)
  let N := fun a : ℂ ↦ #{x : ZMod p | χ (x*(1-x)) = a}
  have hw : 6 ∣ N w := six hc two' n0 n1
  have hw' : 6 ∣ N (w^2) := six hc two' (pow_ne_zero _ n0) n2
  have expand (k : ℕ) (hk : k ≠ 0) : jacobiSum (χ^k) (χ^k) =
      (N 1 : ℂ) + N w * w^k + N (w^2) * (w^2)^k := by
    unfold N jacobiSum
    rw [← sum_boole,← sum_boole,← sum_boole,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [← map_mul,MulChar.pow_apply' _ hk]
    by_cases h : x*(1-x) = 0
    · simp [h,MulChar.map_zero,zero_pow hk,Ne.symm n0,Ne.symm (pow_ne_zero 2 n0)]
    obtain ⟨j,hj,hv⟩ := MulChar.exists_apply_eq_pow hc prim h
    interval_cases j <;> simp [hv,n1,n2,nd,Ne.symm n1,Ne.symm n2,Ne.symm nd]
  have h := jacobiSum_mul_jacobiSum_inv (F' := ℂ) (F := ZMod p)
    (by rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]; exact hp.out.pos.ne) non non sq
  have e := expand 1 (by decide)
  simp only [pow_one] at e
  rw [inv,e,expand 2 (by decide),ZMod.card] at h
  refine ⟨(N 1:ℤ)-N (w^2),(N w:ℤ)-N (w^2),?_,dvd_sub (by exact_mod_cast hw) (by exact_mod_cast hw')⟩
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [show (w^2)^2=w by linear_combination w*w3] at h
  linear_combination h - ((N 1:ℂ)*N w + N 1*N (w^2) + N w*N (w^2)*(w^2-w+1)
    + ((N w:ℂ)^2+(N (w^2):ℂ)^2)*(w-1))*rel

end CubeSymbol
end Adynatos
