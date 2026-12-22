import ClassCoverage

namespace Adynatos.ClassCoverage
open NumberField Ideal
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

/-- A nonzero integer divides a product of prime-norm elements. -/
def Factors (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  ∃ xs : List (𝓞 K), (n:𝓞 K) ∣ xs.prod ∧ ∀ x ∈ xs, (Algebra.norm ℤ x).natAbs.Prime

theorem Factors.one (K : Type*) [Field K] [NumberField K] : Factors K 1 := by
  exact ⟨[],by simp,by simp⟩

theorem Factors.mul {m n : ℕ} (a : Factors K m) (b : Factors K n) : Factors K (m*n) := by
  obtain ⟨xs,hx,ax⟩ := a
  obtain ⟨ys,hy,ay⟩ := b
  refine ⟨xs++ys,by rw [Nat.cast_mul,List.prod_append];exact mul_dvd_mul hx hy,?_⟩
  intro x h
  exact (List.mem_append.mp h).elim (ax x) (ay x)

omit [NumberField K] in
private theorem extract {P : Ideal (𝓞 K)} (hp : P.IsPrime)
    (xs : List (𝓞 K)) (m : xs.prod ∈ P) : ∃ x ∈ xs, x ∈ P := by
  induction xs with
  | nil => exact (hp.one_notMem m).elim
  | cons a xs ih =>
    rw [List.prod_cons] at m
    rcases hp.mem_or_mem m with h|h
    · exact ⟨a,by simp,h⟩
    · obtain ⟨x,hx,xm⟩ := ih h
      exact ⟨x,List.mem_cons_of_mem _ hx,xm⟩

/-- It is enough to account for every possible small integer norm.
No assumption of principal ideals in the large field is needed. -/
theorem principalByFactors {B : ℕ} (size : minkowskiNormBound K < (B:ℝ)+1)
    (rows : ∀ n : ℕ, 0 < n → n ≤ B → Factors K n)
    (I : Ideal (𝓞 K)) (nz : I ≠ ⊥) : I.IsPrincipal := by
  have gen : ∀ c : ClassGroup (𝓞 K), c ∈ (⊥ : Submonoid (ClassGroup (𝓞 K))) := by
    apply generate _ size
    intro P hp le
    obtain ⟨xs,dv,all⟩ := rows _ (absNorm_pos_of_nonZeroDivisors P) le
    obtain ⟨x,hx,xm⟩ := extract hp xs (Ideal.mem_of_dvd _ dv (absNorm_mem _))
    have n : (absNorm (span {x})).Prime := by rw [absNorm_span_singleton]; exact all x hx
    have pr := isPrime_of_irreducible_absNorm ((Nat.prime_iff.mp n).irreducible)
    have nn : span {x} ≠ ⊥ := by intro h;rw [h,absNorm_bot] at n;exact n.ne_zero rfl
    have eq := (pr.isMaximal nn).eq_of_le hp.ne_top ((span_singleton_le_iff_mem _).mpr xm)
    exact Submonoid.mem_bot.mpr ((ClassGroup.mk0_eq_one_iff P.property).mpr ⟨x,eq.symm⟩)
  have hi := mem_nonZeroDivisors_of_ne_zero nz
  exact (ClassGroup.mk0_eq_one_iff hi).mp (Submonoid.mem_bot.mp (gen (ClassGroup.mk0 ⟨I,hi⟩)))

end Adynatos.ClassCoverage
