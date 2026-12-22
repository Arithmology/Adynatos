import Coupled
import Mathlib.Data.List.Range

namespace Adynatos.Coupled

def divisors (c : ℤ) : List ℤ :=
  ((List.range (c.natAbs+1)).map Nat.cast).filter (fun u => decide (0<u ∧ u ∣ c))

/-- The nonzero constant is essential. The case c=0 has infinitely many divisors. -/
theorem fixed (q c : ℤ) (S R B : ℤ → ℤ → ℤ) (ds : List ℤ)
    (hq : q≠0) (hc : c≠0) (table : divisors c=ds)
    (split : ∀ u i : ℤ, R u i=q*(c+u*B u i))
    (cases : ∀ u ∈ ds, ∀ n w : ℤ, 0≤n → w^2=S u (n^2)^2+4*(B u (n^2)+c/u) → False) :
    ∀ u n : ℤ, 0<u → Joint (q*u) (S u (n^2)) (R u (n^2)) → False := by
  rintro u n hu ⟨Q,w,eq,sq⟩
  rw [split,mul_assoc] at eq
  have e := mul_left_cancel₀ hq eq
  have div : c=u*(Q-B u (n^2)) := by linear_combination -e
  have dv : u∣c := ⟨_,div⟩
  have le : u≤|c| := Int.le_of_dvd (abs_pos.mpr hc) (by
    rcases le_total 0 c with h|h
    · rwa [abs_of_nonneg h]
    rwa [abs_of_nonpos h,dvd_neg])
  have mem : u ∈ ds := by
    rw [←table,divisors,List.mem_filter,List.mem_map]
    refine ⟨⟨u.toNat,List.mem_range.mpr ?_,by omega⟩,decide_eq_true ⟨hu,dv⟩⟩
    rw [←Int.natCast_natAbs] at le
    omega
  apply cases u mem |n| w (abs_nonneg n)
  have quotient : c/u=Q-B u (n^2) := by
    rw [div,Int.mul_ediv_cancel_left _ hu.ne']
  rw [sq_abs,quotient,sq]
  ring

def checkPoints (F : ℤ → ℤ) (roots : List ℤ) :=
  (List.range roots.length).all fun i =>
    let p := roots[i]!
    decide (F i<0 ∨ (0≤p ∧ p^2<F i ∧ F i<(p+1)^2))

theorem forever (F : ℤ → ℤ) (roots : List ℤ) (p : ℤ → ℤ)
    (small : checkPoints F roots=true)
    (tail : ∀ j : ℤ, 0≤j → 0≤p j ∧ (p j)^2<F (roots.length+j) ∧
      F (roots.length+j)<(p j+1)^2) :
    ∀ n w : ℤ, 0≤n → w^2=F n → False := by
  intro n w hn eq
  by_cases h : n<roots.length
  · have mem := List.mem_range.mpr (show n.toNat<roots.length by omega)
    have ok := of_decide_eq_true (List.all_eq_true.mp small n.toNat mem)
    rw [Int.toNat_of_nonneg hn,←eq] at ok
    rcases ok with neg|⟨hp,lo,hi⟩
    · exact (sq_nonneg _).not_gt neg
    exact gap hp lo hi
  obtain ⟨hp,lo,hi⟩ := tail (n-roots.length) (by omega)
  rw [add_sub_cancel,←eq] at lo hi
  exact gap hp lo hi

end Adynatos.Coupled
