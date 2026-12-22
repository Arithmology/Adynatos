import FixedOffset

namespace Offsets
open Adynatos.Coupled

def Denied (k t : ℤ) := ∀ u n : ℤ, 0<u →
  Joint (3*u) (2*(t+3*u*n^2)+u) ((t+3*u*n^2)^3-k) → False

/-- Only three offsets in this interval can pass the divisibility test. -/
theorem separate {k : ℤ} (div : 3 ∣ k)
    (low : Denied k (-3)) (mid : Denied k 0) (high : Denied k 3)
    (h u : ℤ) (hu : 0<u) (joint : Joint (3*u) (2*h+u) (h^3-k)) (n : ℤ) :
    6≤|h-3*u*n^2| := by
  obtain ⟨Q,eq⟩ := (unique (by omega) joint).1
  have eq := eq.symm
  obtain ⟨b,hb⟩ := div
  have hc : h^3%3=0 := by
    have e : h^3=3*(u*Q+b) := by linear_combination -eq+hb
    rw [e,Int.mul_emod_right]
  have dz : h%3=0 := by
    rw [pow_succ,pow_two,Int.mul_emod (h*h) h,Int.mul_emod h h] at hc
    rcases (show h%3=0 ∨ h%3=1 ∨ h%3=2 by omega) with hz|hz|hz
    · exact hz
    all_goals rw [hz] at hc;contradiction
  have d : 3*u*n^2=3*(u*n^2) := by ring
  by_contra! short
  rcases (show h= -3+3*u*n^2 ∨ h=0+3*u*n^2 ∨ h=3+3*u*n^2 by
    rw [d] at short ⊢
    obtain ⟨l,r⟩ := abs_lt.mp short
    omega) with rfl|rfl|rfl
  · exact low u n hu joint
  · exact mid u n hu joint
  exact high u n hu joint

end Offsets
