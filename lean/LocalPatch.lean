/-! Replace defective components of a family of local points.
The replacement is independent of every test. Constancy is an explicit
hypothesis, at the changed places only. -/
namespace Adynatos.LocalPatch

variable {I : Type} {X : I → Type} (P : ∀ i, X i)
  (integral : ∀ i, X i → Prop) (bad : I → Prop)

def Repair (Q : ∀ i, X i) : Prop :=
  (∀ i, integral i (Q i)) ∧ ∀ i, ¬bad i → Q i = P i

theorem patch (away : ∀ i, ¬bad i → integral i (P i))
    (near : ∀ i, bad i → ∃ q, integral i q) :
    ∃ Q, Repair P integral bad Q := by
  classical
  have each (i : I) : ∃ q, integral i q ∧ (¬bad i → q = P i) := by
    by_cases h : bad i
    · obtain ⟨q,hq⟩ := near i h
      exact ⟨q,hq,fun e => False.elim (e h)⟩
    · exact ⟨P i,away i h,fun _ => rfl⟩
  exact ⟨fun i => Classical.choose (each i),fun i => (Classical.choose_spec (each i)).1,
    fun i => (Classical.choose_spec (each i)).2⟩

theorem preserves (Q : ∀ i, X i) (ok : Repair P integral bad Q)
    {Y : Type} (read : ∀ i, X i → Y)
    (constant : ∀ i, bad i → ∀ u v, read i u = read i v) :
    (fun i => read i (Q i)) = (fun i => read i (P i)) := by
  funext i
  by_cases h : bad i
  · exact constant i h _ _
  · rw [ok.2 i h]

end Adynatos.LocalPatch
