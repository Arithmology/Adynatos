import CoprimeCases
import ForcedPrimes
import Patterns

namespace SignedCubes
open Adynatos.Coverage Adynatos.Tangent
set_option maxHeartbeats 3200000

/-- After removing the common cube the remaining factors are nonunits,
    and each prime power belongs entirely to one of them. -/
def Proper (k x y z : ℤ) := ∃ g u v : ℤ,
  0<g ∧ x=g*u ∧ y=g*v ∧ u.natAbs.Coprime v.natAbs ∧
  1< |u+v| ∧ 1<u^2-u*v+v^2 ∧ k-z^3=g^3*((u+v)*(u^2-u*v+v^2)) ∧
  Adynatos.Forced.Allocation 3 (u+v) (u^2-u*v+v^2) ∧
  Whole (u+v) (u^2-u*v+v^2) ∧ NoPrimePower ((u+v)*(u^2-u*v+v^2)) ∧ NoPrimePower (k-z^3)

def ProperCover (k : ℤ) := ∀ x y z : ℤ, x^3+y^3+z^3=k →
  Proper k x y z ∨ Proper k y z x ∨ Proper k z x y

theorem properCover {k t : ℤ} (res : t=1 ∨ t=2)
    (test : View.test ⟨9,3,false,[t]⟩ (1,1,1) k=true)
    (unit : ∀ g : ℤ, 0<g → g^3∣k → g=1)
    (same : ∀ a : ℤ, 3*a^3-k=0 → False)
    (plus : ∀ a : ℤ, 2*a^3+(1-a)^3-k=0 → False)
    (minus : ∀ a : ℤ, 2*a^3+(-1-a)^3-k=0 → False)
    (split : ∀ u v : ℤ, u.natAbs.Coprime v.natAbs → (u+v).natAbs.Coprime 3 →
      Whole (u+v) (u^2-u*v+v^2)) : ProperCover k := by
  have base (x y z : ℤ) (eq : x^3+y^3+z^3=k) : x%3=t := by
    have h := covering (show 0<(9:ℕ) by decide) (show (3:ℤ) ∣ 9 by decide) test (x,y,z) (by simpa [form] using eq)
    simpa [View.cells,View.label] using h
  have pair (x y z : ℤ) (eq : x^3+y^3+z^3=k) (ne : x≠y)
      (large : ∀ g : ℤ, 0<g → g∣x → g∣y → g< |x+y|) : Proper k x y z := by
    have hx := base x y z eq
    have hy := base y z x (by linear_combination eq)
    obtain ⟨g,u,v,hg,hu,hv,prim⟩ := reducePair (y:=y) (show x≠0 by omega)
    have big := large g hg ⟨u,hu⟩ ⟨v,hv⟩
    rw [hu,hv,← mul_add,abs_mul,abs_of_pos hg] at big
    have L : 1< |u+v| := lt_of_mul_lt_mul_left (by simpa using big : g*1<g*|u+v|) hg.le
    have Q : 1<u^2-u*v+v^2 := by
      have diff : u≠v := fun h => ne (by rw [hu,hv,h])
      have a : 4≤(u+v)^2 := by
        have h := pow_le_pow_left₀ (by decide : (0:ℤ)≤2) (show 2≤|u+v| by omega) 2
        rwa [sq_abs] at h
      have b : 1≤(u-v)^2 := by
        have hd := abs_pos.mpr (sub_ne_zero.mpr diff)
        have h := pow_le_pow_left₀ (by decide : (0:ℤ)≤1) (show 1≤|u-v| by omega) 2
        rwa [sq_abs] at h
      nlinarith
    have cop : (u+v).natAbs.Coprime 3 := by
      apply Nat.Coprime.symm
      apply Nat.prime_three.coprime_iff_not_dvd.mpr
      intro h
      have div : (3:ℤ)∣x+y := by
        rw [hu,hv,← mul_add]
        exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr h) g
      omega
    have fq : k-z^3=g^3*((u+v)*(u^2-u*v+v^2)) := by
      rw [← eq,hu,hv]
      ring
    have wholePair := split u v prim cop
    have size : 1 < |u^2-u*v+v^2| := Q.trans_le (le_abs_self _)
    have allocation := Adynatos.Forced.allocate Nat.prime_three (by decide)
      wholePair.1 (by omega) (by ring)
    exact ⟨g,u,v,hg,hu,hv,prim,L,Q,fq,allocation,wholePair,noPrimePower wholePair L size (dvd_refl _),
      noPrimePower wholePair L size (by rw [fq]; exact dvd_mul_left _ _)⟩
  have choose (x y z : ℤ) (eq : x^3+y^3+z^3=k)
      (sg : (0<x ∧ 0<y) ∨ (x<0 ∧ y<0)) : Proper k x y z ∨ Proper k y z x := by
    by_cases h : x=y
    · subst x
      right
      apply pair y z y (by linear_combination eq)
      · intro sameYZ
        apply same y
        rw [← eq,← sameYZ]
        ring
      intro g pos dy dz
      have dv : g^3∣k := by
        rw [←eq]
        exact dvd_add (dvd_add (pow_dvd_pow_of_dvd dy 3) (pow_dvd_pow_of_dvd dy 3))
          (pow_dvd_pow_of_dvd dz 3)
      have one := unit g pos dv
      have hy := base y y z eq
      have hz := base z y y (by linear_combination eq)
      by_contra! small
      rw [abs_le] at small
      rcases (show z=1-y ∨ z= -1-y by omega) with hz|hz
      · apply plus y
        rw [←eq,hz]
        ring
      · apply minus y
        rw [←eq,hz]
        ring
    left
    apply pair x y z eq h
    intro g pos dx dy
    have a := Int.le_of_dvd (abs_pos.mpr (show x≠0 by omega)) (by simpa using dx : g∣|x|)
    have b := Int.le_of_dvd (abs_pos.mpr (show y≠0 by omega)) (by simpa using dy : g∣|y|)
    rcases sg with ⟨px,py⟩|⟨nx,ny⟩
    · rw [abs_of_pos px] at a
      rw [abs_of_pos (add_pos px py)]
      omega
    · rw [abs_of_neg ny] at b
      rw [abs_of_neg (add_neg nx ny)]
      omega
  intro x y z eq
  have hx := base x y z eq
  have hy := base y z x (by linear_combination eq)
  have hz := base z x y (by linear_combination eq)
  rcases (show ((0<x ∧ 0<y) ∨ (x<0 ∧ y<0)) ∨ ((0<y ∧ 0<z) ∨ (y<0 ∧ z<0)) ∨
      ((0<z ∧ 0<x) ∨ (z<0 ∧ x<0)) by omega) with h|h|h
  · exact (choose x y z eq h).imp_right Or.inl
  · exact Or.inr (choose y z x (by linear_combination eq) h)
  · exact (choose z x y (by linear_combination eq) h).elim (fun p => Or.inr (Or.inr p)) Or.inl

end SignedCubes
