import Coherent
import LocalSeven
import ScaleWitness
import Steps
import Mathlib.Data.Nat.Factorial.Basic

namespace Godel
open ThreeCubes Adynatos
set_option maxHeartbeats 1200000

abbrev Triple := ℤ × ℤ × ℤ

def coords (w : Triple) (i : Fin 3) : ℤ :=
  if i = 0 then w.1 else if i = 1 then w.2.1 else w.2.2

def cubicTest (k : ℤ) (m : ℕ) (w : Triple) : Prop :=
  w.1^3+w.2.1^3+w.2.2^3 ≡ k [ZMOD (m:ℤ)]

def ordered (k : ℤ) (m : ℕ) (w : Triple) : Prop :=
  (m:ℤ) < w.2.1 ∧ w.2.1 < w.1 ∧ w.1 < -w.2.2 ∧ cubicTest k m w

def Limit (k : ℤ) : Prop :=
  (∃ v, Model (ordered k) coords v) ∧ ¬ Refutes (ordered k) coords

theorem seven {k n : ℤ} (src : Passes k n) : Limit k := by
  suffices has : ∃ v, Model (ordered k) coords v from ⟨has,blocked has⟩
  apply coherent
  intro j
  let ms := (List.range j).map Nat.succ
  have pos : ∀ m ∈ ms, 0 < m := by
    intro m h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    omega
  obtain ⟨t,a,b,ht,ha,hb,sol⟩ := src ms pos j
  refine ⟨(3*t+b,3*t+a,-(3*t+a+b)),?_⟩
  intro m hm mj
  have mem : m ∈ ms :=
    List.mem_map.mpr ⟨m-1,List.mem_range.mpr (by omega),by omega⟩
  exact ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,(sol m mem).2⟩

theorem detectable : Refutes (cubicTest 4) coords := by
  refine Derives.step (.read 9 (by decide)) (.read 9 (by decide)) ?_
  intro v h _
  rcases hw : v 9 with ⟨x,y,z⟩
  rw [hw] at h
  change (x^3+y^3+z^3)%9 = 4%9 at h
  have a := cubeResidue x
  have b := cubeResidue y
  have c := cubeResidue z
  omega

def growth (m : ℕ) (p : ℤ × ℤ) : Prop :=
  (p.1^2+2)*p.2 ≡ p.1^4+2*p.1^2+1 [ZMOD (m:ℤ)]

def pair (p : ℤ × ℤ) (i : Bool) : ℤ := if i then p.1 else p.2

/-- Same input, certified failure of one proof method and a proof by another. -/
theorem separate :
    (∃ v, Model growth pair v) ∧ ¬ Refutes growth pair ∧
    (∀ t y : ℤ, (t^2+2)*y=t^4+2*t^2+1 → False) := by
  have has : ∃ v, Model growth pair v := by
    apply coherent
    intro j
    let d (t : ℤ) := t^2+2
    obtain ⟨t,_,co⟩ := ScaleWitness.parameter d
      (fun h => (h.pow 2).add_right 2) (by decide) j.factorial j.factorial_pos 0
    let b := j.factorial.gcdB (d t).natAbs
    have e : b*d t ≡ 1 [ZMOD (j.factorial:ℤ)] := by
      have h := Adynatos.LocalForms.inv co
      rw [Int.natCast_natAbs,abs_of_pos (show 0<d t by unfold d; positivity)] at h
      exact h
    refine ⟨(t,t^2+b),?_⟩
    intro m hm le
    have em := e.of_dvd (Int.ofNat_dvd.mpr (Nat.dvd_factorial hm le))
    change (t^2+2)*(t^2+b) ≡ t^4+2*t^2+1 [ZMOD (m:ℤ)]
    rw [show (t^2+2)*(t^2+b)=t^4+2*t^2+b*d t by unfold d; ring]
    exact em.add_left _
  refine ⟨has,blocked has,?_⟩
  intro t y eq
  apply AdynatosStep0 t y
  linear_combination eq

end Godel
