import Mathlib.Data.Int.ModEq

/-! When can two integer images be distinguished by any eventually periodic
predicate on their values? We allow an unrestricted finite initial region. -/
namespace Adynatos.Periodic

def Separated (A B : ℤ → Prop) : Prop :=
  ∃ (m : ℕ) (H : ℤ) (P : ℤ → Prop), 0 < m ∧
    (∀ x y : ℤ, H < x → H < y → x ≡ y [ZMOD (m:ℤ)] → (P x ↔ P y)) ∧
    (∀ x, H < x → A x → P x) ∧ (∀ y, H < y → B y → ¬P y)

def Collide (A B : ℤ → Prop) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ H : ℤ, ∃ x y : ℤ,
    H < x ∧ H < y ∧ A x ∧ B y ∧ x ≡ y [ZMOD (m:ℤ)]

/-- Complete criterion, including the converse construction. If collisions
stop, the high residues attained by A give a separating predicate. -/
theorem criterion (A B : ℤ → Prop) : Collide A B ↔ ¬Separated A B := by
  constructor
  · rintro meet ⟨m,H,P,hm,period,left,right⟩
    obtain ⟨x,y,hx,hy,ax,by',eq⟩ := meet m hm H
    exact right y hy by' ((period x y hx hy eq).mp (left x hx ax))
  · intro no m hm H
    by_contra miss
    apply no
    let P (v : ℤ) := ∃ x : ℤ, H < x ∧ A x ∧ x ≡ v [ZMOD (m:ℤ)]
    refine ⟨m,H,P,hm,?_,fun x hx ax => ⟨x,hx,ax,Int.ModEq.refl _⟩,?_⟩
    · intro u v _ _ eq
      constructor
      · rintro ⟨x,hx,ax,h⟩
        exact ⟨x,hx,ax,h.trans eq⟩
      · rintro ⟨x,hx,ax,h⟩
        exact ⟨x,hx,ax,h.trans eq.symm⟩
    · rintro y hy by' ⟨x,hx,ax,h⟩
      exact miss ⟨x,y,hx,hy,ax,by',h⟩

end Adynatos.Periodic
