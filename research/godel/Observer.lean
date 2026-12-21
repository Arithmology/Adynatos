import Coherent

namespace Godel

/-- Only residues enter the state. Neither a fixed query bound nor
termination on every family is required. -/
inductive Action (I S : Type) where
  | answer (value : Bool)
  | ask (m : ℕ) (positive : 0 < m) (next : (I → ℤ) → S)

variable {I S X : Type}

def residue (obs : X → I → ℤ) (v : ℕ → X) (m : ℕ) (i : I) := obs (v m) i % m

inductive Run (obs : X → I → ℤ) (step : S → Action I S) (v : ℕ → X) : S → Bool → Prop
  | stop {s b} (e : step s = .answer b) : Run obs step v s b
  | query {s b m hm next} (e : step s = .ask m hm next)
      (rest : Run obs step v (next (residue obs v m)) b) : Run obs step v s b

variable {P : ℕ → X → Prop} {obs : X → I → ℤ} {step : S → Action I S}

theorem finiteRun {v : ℕ → X} {s : S} {b : Bool} (run : Run obs step v s b) :
    ∃ M : ℕ, 0 < M ∧ ∀ w : ℕ → X,
      (∀ m : ℕ, 0 < m → m ∣ M → agrees obs m (w m) (v m)) → Run obs step w s b := by
  induction run with
  | stop h => exact ⟨1,by decide,fun _ _ => .stop h⟩
  | @query s b m hm next e _ ih =>
    obtain ⟨N,pos,cont⟩ := ih
    refine ⟨m*N,Nat.mul_pos hm pos,?_⟩
    intro w ok
    have same := ok m hm (dvd_mul_right _ _)
    have eq : residue obs w m = residue obs v m := funext fun i => (same i).eq
    refine .query e ?_
    rw [eq]
    exact cont w (fun l hl d => ok l hl (dvd_mul_of_dvd_right d m))

def Dense (P : ℕ → X → Prop) (obs : X → I → ℤ) :=
  ∀ v, Model P obs v → ∀ M : ℕ, 0 < M → ∃ w, Model P obs w ∧
    (∀ m : ℕ, 0 < m → m ∣ M → agrees obs m (w m) (v m)) ∧ ¬ Lifts obs w

def Imitable (P : ℕ → X → Prop) (obs : X → I → ℤ) :=
  ∀ (T : Type) (act : T → Action I T) (s : T) (v : ℕ → X) (b : Bool),
    Model P obs v → Run obs act v s b →
    ∃ w, Model P obs w ∧ ¬ Lifts obs w ∧ Run obs act w s b

theorem imitate (dense : Dense P obs) : Imitable P obs := by
  intro T act s v b hv run
  obtain ⟨M,hm,cont⟩ := finiteRun run
  obtain ⟨w,hw,agree,fail⟩ := dense v hv M hm
  exact ⟨w,hw,fail,cont w agree⟩

/-- No sound positive decision is possible, even for an incomplete rule. -/
theorem abstain (h : Imitable P obs) {s : S}
    (ok : ∀ v, Model P obs v → Run obs step v s true → Lifts obs v) :
    ∀ v, Model P obs v → ¬ Run obs step v s true := by
  intro v hv run
  obtain ⟨w,hw,fail,other⟩ := h S step s v true hv run
  exact fail (ok w hw other)

/-- Exact recognition means accepting precisely the liftable families.
Nontermination on negative inputs would be permitted. -/
def Recognizes (P : ℕ → X → Prop) (obs : X → I → ℤ) :=
  ∃ (T : Type) (act : T → Action I T) (s : T),
    ∀ v, Model P obs v → (Run obs act v s true ↔ Lifts obs v)

theorem rejectAll (none : ¬ Liftable P obs) : Recognizes P obs := by
  refine ⟨Unit,fun _ => .answer false,(),?_⟩
  intro v hv
  constructor
  · intro run
    cases run with
    | stop e => cases e
    | query e _ => cases e
  · intro lift
    exact (none ⟨v,hv,lift⟩).elim

theorem criterion (h : Imitable P obs) : Recognizes P obs ↔ ¬ Liftable P obs := by
  refine ⟨?_,rejectAll⟩
  rintro ⟨T,act,s,ok⟩ ⟨v,hv,lift⟩
  exact abstain h (step:=act) (s:=s) (fun w hw => (ok w hw).mp) v hv ((ok v hv).mpr lift)

end Godel
