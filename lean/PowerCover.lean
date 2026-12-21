import FamilyCover
import PowerGap

namespace Adynatos.FamilyCover

def bracket (a : ℤ) (n : ℕ) (f : ℤ) (p : ℕ) :=
  decide (n%2=0 ∧ f<0 ∨ a*(p:ℤ)^n < |f| ∧ |f| < a*((p:ℤ)+1)^n)

theorem sound {a f y : ℤ} {n p : ℕ} (pa : 0<a)
    (test : bracket a n f p=true) (eq : a*y^n=f) : False := by
  simp only [bracket,decide_eq_true_eq] at test
  rcases test with ⟨even,h⟩|⟨lo,hi⟩
  · have e : y^n=(y^(n/2))^2 := by rw [←pow_mul,show n/2*2=n by omega]
    rw [←eq,e] at h
    exact h.not_ge (mul_nonneg pa.le (sq_nonneg _))
  · have norm : a*|y|^n=|f| := by rw [←eq,abs_mul,abs_pow,abs_of_pos pa]
    rcases (show |y|≤(p:ℤ) ∨ (p:ℤ)+1≤|y| by omega) with l | r
    · rw [←norm] at lo
      exact lo.not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) l n) pa.le)
    · rw [←norm] at hi
      exact hi.not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) r n) pa.le)

/-- Every branch has to exclude the original power equation. The checks
    also include all indices before the periodic part starts. -/
theorem arm {a : ℤ} {n : ℕ} {F : ℕ → ℤ} (rs : List Ray) (m : ℕ)
    (cuts : List ℕ) (pa : 0<a) (pm : 0<m)
    (large : (List.range m).all (fun i => ready rs m (cuts.length+i))=true)
    (small : (List.range cuts.length).all (fun i =>
       bracket a n (F i) (cuts[i]?.getD 0))=true)
    (cases : ∀ r ∈ rs, ∀ j : ℕ, ∀ y : ℤ, a*y^n=F (val r j) → False) :
    ∀ x : ℕ, ∀ y : ℤ, a*y^n=F x → False := by
  refine partition (P:=fun i => ∀ y : ℤ, a*y^n=F i → False) cuts.length m pm large ?_ cases
  intro i hi y eq
  exact sound pa (List.all_eq_true.mp small i (List.mem_range.mpr hi)) eq

theorem signed {a x y : ℤ} {n : ℕ} (F : ℤ → ℤ)
    (eq : a*y^n=F x)
    (pos : ∀ i : ℕ, ∀ w : ℤ, a*w^n=F i → False)
    (neg : ∀ i : ℕ, ∀ w : ℤ, a*w^n=F (-(i:ℤ)) → False) : False := by
  by_cases h : 0≤x
  · exact pos x.toNat y (by rwa [Int.toNat_of_nonneg h])
  · exact neg (-x).toNat y (by rwa [Int.toNat_of_nonneg (by omega),neg_neg])

end Adynatos.FamilyCover
