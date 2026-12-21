import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

namespace Adynatos.Integrality

def Bound (F : ℤ → ℤ → ℤ) (e : ℕ) (s z : ℤ) : Prop :=
  ∀ m n g : ℤ, n ≠ 0 → g ∣ s → g ∣ n →
    s*g^e ∣ F (n*z-m*s) n ∧ |s*g^e| ≤ |F (n*z-m*s) n|

theorem original {F : ℤ → ℤ → ℤ} {e : ℕ} {s z : ℤ} (h : Bound F e s z) :
    s ∣ F z 1 := by
  simpa using (h 0 1 1 (by decide) (one_dvd _) (one_dvd _)).1

/-- A homogeneous form without rational roots gives a size condition
for every shift m and nonzero scale n at once. Common factors of the
scale and the divisor contribute another power to the lower bound. -/
theorem project (F : ℤ → ℤ → ℤ) (e : ℕ)
    (hom : ∀ u a b : ℤ, F (u*a) (u*b) = u^(e+1)*F a b)
    (diff : ∀ a b v : ℤ, ∃ q, F a v - F b v = (a-b)*q)
    (free : ∀ a b, F a b = 0 → b = 0)
    {s z : ℤ} (div : s ∣ F z 1) : Bound F e s z := by
  intro m n g hn gs gn
  have nz := mt (free (n*z-m*s) n) hn
  suffices h : s*g^e ∣ F (n*z-m*s) n by
    refine ⟨h,Int.le_of_dvd (abs_pos.mpr nz) ?_⟩
    obtain ⟨q,hq⟩ := h
    exact ⟨|q|, by rw [hq,←Int.natCast_natAbs,Int.natAbs_mul,Nat.cast_mul,
      Int.natCast_natAbs,Int.natCast_natAbs]⟩
  obtain ⟨b,rfl⟩ := gs
  obtain ⟨u,rfl⟩ := gn
  obtain ⟨w,hw⟩ := div
  obtain ⟨q,hq⟩ := diff (u*z-m*b) (u*z) u
  have base : F (u*z) u = u^(e+1)*F z 1 := by simpa using hom u z 1
  refine ⟨u^(e+1)*g*w-m*q,?_⟩
  rw [show g*u*z-m*(g*b)=g*(u*z-m*b) by ring, hom,
      sub_eq_iff_eq_add.mp hq,base,hw]
  ring

end Adynatos.Integrality
