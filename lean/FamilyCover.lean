import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Adynatos.FamilyCover

/-- Natural parameters. Constants and affine rays are included. -/
structure Ray where
  a : ℕ
  b : ℕ
  c : ℕ

def val (r : Ray) (j : ℕ) := r.a*j^2+r.b*j+r.c
def Hit (rs : List Ray) (n : ℕ) := ∃ r ∈ rs, ∃ j, val r j=n
def Covers (rs : List Ray) := ∀ n, Hit rs n

theorem close {rs : List Ray} {P : ℕ → Prop} (cover : Covers rs)
    (branches : ∀ r ∈ rs, ∀ j, ¬ P (val r j)) (n : ℕ) : ¬ P n := by
  obtain ⟨r,h,j,rfl⟩ := cover n
  exact branches r h j

/-- An exhaustiveness certificate has a finite prefix and one affine
    witness per residue. Moving forward by m must stay on that ray. -/
def reaches (rs : List Ray) (n : ℕ) :=
  rs.any fun r => (List.range (n+1)).any fun j => decide (val r j=n)

theorem atPoint (rs : List Ray) (n : ℕ) : reaches rs n=true ↔ Hit rs n := by
  simp only [reaches,List.any_eq_true,List.mem_range,decide_eq_true_eq,Hit]
  constructor
  · rintro ⟨r,hr,j,_,e⟩
    exact ⟨r,hr,j,e⟩
  · rintro ⟨r,hr,j,e⟩
    refine ⟨r,hr,?_⟩
    by_cases h : r.a=0 ∧ r.b=0
    · exact ⟨0,by omega,by simpa [val,h.1,h.2] using e⟩
    have low : j≤val r j := by
      unfold val
      by_cases a : r.a=0
      · have := Nat.le_mul_of_pos_left j (show 0<r.b by omega)
        omega
      have := Nat.le_mul_of_pos_left (j^2) (show 0<r.a by omega)
      have : j≤j^2 := by nlinarith
      omega
    exact ⟨j,by omega,e⟩

def ready (rs : List Ray) (m n : ℕ) := rs.any fun r =>
  decide (r.a=0 ∧ r.c≤n ∧ r.b ∣ n-r.c ∧ r.b ∣ m)

theorem partition {rs : List Ray} {P : ℕ → Prop} (h m : ℕ) (pm : 0<m)
    (large : (List.range m).all (fun i => ready rs m (h+i))=true)
    (small : ∀ n<h, P n) (cases : ∀ r ∈ rs, ∀ j, P (val r j)) : ∀ n, P n := by
  intro n
  by_cases hn : n<h
  · exact small n hn
  let i := (n-h)%m
  have row := List.all_eq_true.mp large i (List.mem_range.mpr (Nat.mod_lt _ pm))
  simp only [ready,List.any_eq_true,decide_eq_true_eq] at row
  obtain ⟨r,hr,ha,le,⟨j,ej⟩,⟨step,em⟩⟩ := row
  have en : val r (j+step*((n-h)/m))=n := by
    have div : i+m*((n-h)/m)=n-h := Nat.mod_add_div _ _
    simp only [val,ha,zero_mul,zero_add,Nat.mul_add,← Nat.mul_assoc,← em,← ej]
    omega
  exact en ▸ cases r hr (j+step*((n-h)/m))

theorem tiled {rs : List Ray} (h m : ℕ) (pm : 0<m)
    (small : (List.range h).all (reaches rs)=true)
    (large : (List.range m).all (fun i => ready rs m (h+i))=true) : Covers rs :=
  partition h m pm large
    (fun n hn => (atPoint rs n).mp (List.all_eq_true.mp small n (List.mem_range.mpr hn)))
    (fun r hr j => ⟨r,hr,j,rfl⟩)

def Sparse (r : Ray) := r.a≠0 ∨ r.b=0

theorem increasing (r : Ray) : Monotone (val r) := by
  intro i j h
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) (Nat.mul_le_mul_left _ h)) _

/-- Above a threshold, one sparse ray cannot hit both halves of a block.
    Inductively carve out arbitrarily long blocks missed by the whole list. -/
theorem gaps (rs : List Ray) (B L : ℕ) :
    ∃ s>B, ∀ r ∈ rs, Sparse r → ∀ j, val r j<s ∨ s+L<val r j := by
  induction rs generalizing B L with
  | nil => exact ⟨B+1,by omega,by simp⟩
  | cons r rs ih =>
    obtain ⟨s,hs,clear⟩ := ih (B+val r (2*L+1)) (2*L+1)
    have half : ∃ t, s≤t ∧ t≤s+L+1 ∧
        (Sparse r → ∀ j, val r j<t ∨ t+L<val r j) := by
      by_cases left : ∃ i, s≤val r i ∧ val r i≤s+L
      · obtain ⟨i,lo,hi⟩ := left
        refine ⟨s+L+1,by omega,le_rfl,?_⟩
        intro sparse j
        have big : 2*L+1<i := by
          by_contra! h
          have := increasing r h
          omega
        have pos : 0<r.a := by
          by_contra! h
          have ha : r.a=0 := by omega
          have hb := sparse.resolve_left (by omega)
          simp only [val,ha,hb,zero_mul,zero_add] at lo hs
          omega
        rcases Nat.lt_or_ge i j with gt|le
        · have jump : val r i+2*L+1<val r (i+1) := by
            have := Nat.le_mul_of_pos_left i pos
            unfold val
            nlinarith only [this,big,pos,Nat.zero_le r.b]
          have : val r (i+1)≤val r j := increasing r gt
          omega
        have := increasing r le
        omega
      · exact ⟨s,le_rfl,by omega,fun _ j => by have := not_exists.mp left j; omega⟩
    obtain ⟨t,lo,hi,ok⟩ := half
    refine ⟨t,by omega,?_⟩
    intro w hw h j
    rcases List.mem_cons.mp hw with e|mem
    · subst w; exact ok h j
    have := clear w mem h j
    omega

def Missing (rs : List Ray) (m a : ℕ) :=
  ∀ B : ℕ, ∃ n>B, n%m=a%m ∧ ¬ Hit rs n

theorem missed {rs : List Ray} (m a : ℕ) (pm : 0<m)
    (test : rs.all (fun r => decide
      (r.a≠0 ∨ r.b=0 ∨ (r.b ∣ m ∧ a%r.b≠r.c%r.b)))=true) : Missing rs m a := by
  intro B
  obtain ⟨s,hs,clear⟩ := gaps rs B (2*m)
  let n := a%m+m*(s/m+1)
  have div := Nat.mod_add_div s m
  have sm := Nat.mod_lt s pm
  have am := Nat.mod_lt a pm
  have low : s≤n := by unfold n; rw [Nat.mul_add,Nat.mul_one]; omega
  have high : n≤s+2*m := by unfold n; rw [Nat.mul_add,Nat.mul_one]; omega
  have res : n%m=a%m := by simp [n]
  refine ⟨n,by omega,res,?_⟩
  rintro ⟨r,hr,j,e⟩
  have hit : ¬Sparse r := by intro h; have := clear r hr h j; omega
  have row := of_decide_eq_true (List.all_eq_true.mp test _ hr)
  have ha : r.a=0 := by by_contra bad; exact hit (.inl bad)
  obtain ⟨dvd,ne⟩ := (row.resolve_left (by omega)).resolve_left (fun h => hit (.inr h))
  have small : n%r.b=a%r.b := Nat.ModEq.of_dvd dvd res
  apply ne
  rw [←small,←e]
  simp [val,ha,Nat.add_mod]

end Adynatos.FamilyCover
