import ScaleWitness
import Integrality

namespace SignedCubes.ScaleTrial
open Adynatos.ScaleWitness

def Unbounded (k : ℤ) : Prop :=
  ∀ M B : ℕ, 0 < M → ∃ (d : ℕ) (x y z : ℤ),
    B < d ∧ M.Coprime d ∧ d.Coprime x.natAbs ∧ x^3+y^3+z^3=k*(d:ℤ)^3

theorem via {k : ℤ} {D X Y Z : ℤ → ℤ} (arb : Arbitrary D X)
    (identity : ∀ t, (X t)^3+(Y t)^3+(Z t)^3=k*(D t)^3) : Unbounded k := by
  intro M B hm
  obtain ⟨t,large,co,copr⟩ := arb M B hm
  have h : (X t)^3+(Y t)^3+(Z t)^3=k*(D t)^3 := identity t
  by_cases pos : 0 ≤ D t
  · exact ⟨(D t).natAbs,X t,Y t,Z t,large,co,copr,by
      rw [Int.natCast_natAbs,abs_of_nonneg pos]; exact h⟩
  · refine ⟨(D t).natAbs,-X t,-Y t,-Z t,large,co,by simpa using copr,?_⟩
    rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge pos)]
    linear_combination -h

/-- Exact divisors and the square condition already force parity. -/
theorem parity {s q w : ℤ} (h : 4*q=s^2+3*w^2) : s%2=w%2 := by
  have two (x : ℤ) : x^2%2=x%2 := by
    rw [sq,Int.mul_emod]
    rcases (show x%2=0 ∨ x%2=1 by omega) with hz|hz <;> rw [hz] <;> decide
  have hs := two s
  have hw := two w
  omega

/-- Allow s=0 to include the zero remainder without division. -/
theorem exactPair (n : ℤ) :
    (∃ x y : ℤ, x^3+y^3=n) ↔
    (∃ s q w : ℤ, s*q=n ∧ 4*q=s^2+3*w^2) := by
  constructor
  · rintro ⟨x,y,rfl⟩
    exact ⟨x+y,x^2-x*y+y^2,x-y,by ring,by ring⟩
  · rintro ⟨s,q,w,prod,sq⟩
    have := parity sq
    let x := (s+w)/2
    let y := (s-w)/2
    have a : s=x+y := by unfold x y; omega
    have b : w=x-y := by unfold x y; omega
    rw [a,b] at sq
    rw [a] at prod
    refine ⟨x,y,?_⟩
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    linear_combination 4*prod - (x+y)*sq

def Pass (k : ℤ) (d : ℕ) :=
  ∃ z s q w : ℤ, s ≠ 0 ∧ s*q=k*(d:ℤ)^3-z^3 ∧ 4*q=s^2+3*w^2 ∧
    s%2=w%2 ∧ d.Coprime ((s+w)/2).natAbs

private theorem make {k x y z : ℤ} {d : ℕ} (co : d.Coprime x.natAbs)
    (eq : x^3+y^3+z^3=k*(d:ℤ)^3) (nz : x+y≠0) : Pass k d := by
  refine ⟨z,x+y,x^2-x*y+y^2,x-y,nz,?_,by ring,by omega,?_⟩
  · linear_combination eq
  · rw [show (x+y+(x-y))/2=x by omega]
    exact co

/-- A nonzero sum s is available in one ordering when d > 1 is reduced. -/
theorem scaled {k : ℤ} (unb : Unbounded k) (M B : ℕ) (hm : 0 < M) :
    ∃ d : ℕ, B<d ∧ M.Coprime d ∧ Pass k d := by
  obtain ⟨d,x,y,z,hd,md,co,eq⟩ := unb M (B+1) hm
  refine ⟨d,by omega,md,?_⟩
  by_cases a : x+y=0
  · have b : x+z ≠ 0 := by
      intro c
      rw [show y = -x by omega,show z = -x by omega] at eq
      have dv : (d:ℤ) ∣ x^3 := ⟨-k*(d:ℤ)^2,by linear_combination -eq⟩
      have ha := Int.natCast_dvd.mp dv
      rw [Int.natAbs_pow] at ha
      have := (co.pow_right 3).eq_one_of_dvd ha
      omega
    apply make (y:=z) (z:=y) co _ b
    linear_combination eq
  · exact make co eq a

/-- The nonzero divisor form has exactly one exceptional case to include. -/
theorem integer (k : ℤ) :
    (∃ x y z : ℤ, x^3+y^3+z^3=k) ↔ (∃ z : ℤ, z^3=k) ∨ Pass k 1 := by
  constructor
  · rintro ⟨x,y,z,eq⟩
    by_cases h : x+y=0
    · left
      refine ⟨z,?_⟩
      rw [show y = -x by omega] at eq
      linear_combination eq
    · right
      exact make (x:=x) (y:=y) (z:=z) (by simp) (by simpa using eq) h
  · rintro (⟨z,h⟩ | ⟨z,s,q,w,_,e,h,_,_⟩)
    · exact ⟨0,0,z,by simpa using h⟩
    · obtain ⟨x,y,r⟩ := (exactPair (k-z^3)).mpr ⟨s,q,w,by simpa using e,h⟩
      exact ⟨x,y,z,by linear_combination r⟩

/-- The gap is universal in the integer parameter of this family.
No surjectivity onto the original surface is assumed. -/
def Trial (k : ℤ) (D X Y Z : ℤ → ℤ) : Prop :=
  (∀ t, (X t)^3+(Y t)^3+(Z t)^3=k*(D t)^3) ∧
  (∀ t, ¬ D t ∣ X t) ∧ Arbitrary D X ∧
  (∀ M B : ℕ, 0 < M → ∃ d : ℕ, B<d ∧ M.Coprime d ∧ Pass k d) ∧
  ((∃ x y z : ℤ, x^3+y^3+z^3=k) ↔ (∃ z : ℤ, z^3=k) ∨ Pass k 1)

theorem certify {k : ℤ} {D X Y Z : ℤ → ℤ}
    (arb : Arbitrary D X)
    (identity : ∀ t, (X t)^3+(Y t)^3+(Z t)^3=k*(D t)^3)
    (gap : ∀ t, ¬ D t ∣ X t) : Trial k D X Y Z :=
  ⟨identity,gap,arb,scaled (via arb identity),integer k⟩

end SignedCubes.ScaleTrial
