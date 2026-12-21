import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.ModEq

namespace Godel
open Filter Ultrafilter
variable {X I : Type}

def agrees (obs : X → I → ℤ) (m : ℕ) (x y : X) : Prop :=
  ∀ i, obs x i ≡ obs y i [ZMOD (m:ℤ)]

def Model (P : ℕ → X → Prop) (obs : X → I → ℤ) (v : ℕ → X) : Prop :=
  (∀ m, 0 < m → P m (v m)) ∧
  ∀ m n : ℕ, 0 < m → 0 < n → m ∣ n → agrees obs m (v n) (v m)

/-- Each finite prefix is solved by one point. Choose residues on large
sets of prefixes, then take representatives on which each profile occurs. -/
theorem coherent [Fintype I] (P : ℕ → X → Prop) (obs : X → I → ℤ)
    (initial : ∀ j : ℕ, ∃ x, ∀ m : ℕ, 0 < m → m ≤ j → P m x) :
    ∃ v, Model P obs v := by
  classical
  choose x hx using initial
  let U := (hyperfilter ℕ).toFilter
  have large (m : ℕ) : ∀ᶠ j in U, m ≤ j :=
    (eventually_ge_atTop m).filter_mono Nat.hyperfilter_le_atTop
  have select (m : ℕ) : ∃ a : X, 0 < m → P m a ∧ ∀ᶠ j in U, agrees obs m (x j) a := by
    by_cases hm : 0 < m
    · have hp : (0:ℤ) < m := by omega
      let code : ℕ → I → Fin m := fun j i =>
        ⟨(obs (x j) i % (m:ℤ)).toNat, by
          have := Int.emod_lt_of_pos (obs (x j) i) hp
          omega⟩
      have ex : ∀ᶠ j in U, ∃ a, code j = a := Eventually.of_forall fun j => ⟨code j,rfl⟩
      obtain ⟨a,ha⟩ := Ultrafilter.eventually_exists_iff.mp ex
      obtain ⟨j,hj,ej⟩ := ((large m).and ha).exists
      refine ⟨x j,fun _ => ⟨hx j m hm hj,ha.mono ?_⟩⟩
      intro k ek i
      have e := congrArg Fin.val (congrFun (ek.trans ej.symm) i)
      change (obs (x k) i % (m:ℤ)).toNat = (obs (x j) i % (m:ℤ)).toNat at e
      have p := Int.emod_nonneg (obs (x k) i) hp.ne'
      have q := Int.emod_nonneg (obs (x j) i) hp.ne'
      change obs (x k) i % (m:ℤ) = obs (x j) i % (m:ℤ)
      omega
    · exact ⟨x 0,fun h => False.elim (hm h)⟩
  choose v hv using select
  refine ⟨v,fun m hm => (hv m hm).1,?_⟩
  intro m n hm hn dv i
  obtain ⟨j,p,q⟩ := ((hv n hn).2.and (hv m hm).2).exists
  exact ((p i).of_dvd (Int.ofNat_dvd.mpr dv)).symm.trans (q i)

/-- The only problem-specific axioms are tests on individual levels and
compatibility on reduction. Any pointwise consequence of two conclusions
is permitted. Even collecting countably many proved facts is permitted. -/
inductive Derives (P : ℕ → X → Prop) (obs : X → I → ℤ) : ((ℕ → X) → Prop) → Prop
  | read (m : ℕ) (hm : 0 < m) : Derives P obs (fun v => P m (v m))
  | reduce (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (dv : m ∣ n) :
      Derives P obs (fun v => agrees obs m (v n) (v m))
  | step {A B C} (a : Derives P obs A) (b : Derives P obs B)
      (imp : ∀ v, A v → B v → C v) : Derives P obs C
  | collect {A : ℕ → (ℕ → X) → Prop} (d : ∀ i, Derives P obs (A i)) :
      Derives P obs (fun v => ∀ i, A i v)

theorem sound {P : ℕ → X → Prop} {obs : X → I → ℤ} {A : (ℕ → X) → Prop}
    (d : Derives P obs A) {v} (h : Model P obs v) : A v := by
  induction d with
  | read m hm => exact h.1 m hm
  | reduce m n hm hn dv => exact h.2 m n hm hn dv
  | step _ _ imp a b => exact imp v a b
  | collect _ ih => exact fun i => ih i

def Refutes (P : ℕ → X → Prop) (obs : X → I → ℤ) :=
  Derives P obs (fun _ => False)

theorem blocked {P : ℕ → X → Prop} {obs : X → I → ℤ}
    (h : ∃ v, Model P obs v) : ¬ Refutes P obs := by
  obtain ⟨v,hv⟩ := h
  exact fun d => sound d hv

variable {P Q : ℕ → X → Prop} {obs : X → I → ℤ}

/-- A certificate can transfer to another test only after establishing
that the same family still satisfies it. -/
theorem reuse {v : ℕ → X} (h : Model P obs v) (ok : ∀ m, 0 < m → Q m (v m)) :
    ¬ Refutes Q obs := blocked ⟨v,ok,h.2⟩

def Lifts (obs : X → I → ℤ) (v : ℕ → X) : Prop :=
  ∃ x : X, ∀ m : ℕ, 0 < m → agrees obs m (v m) x

def Liftable (P : ℕ → X → Prop) (obs : X → I → ℤ) : Prop :=
  ∃ v, Model P obs v ∧ Lifts obs v

theorem fixed {a b : ℤ} (h : ∀ m : ℕ, 0 < m → a ≡ b [ZMOD (m:ℤ)]) : a=b := by
  by_contra bad
  let d := (b-a).natAbs
  have pos : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm bad))
  have dv : d+1 ∣ d := Int.natCast_dvd.mp (h (d+1) (by omega)).dvd
  have := Nat.le_of_dvd pos dv
  omega

/-- Different representatives are allowed. The extra hypothesis is
agreement at every modulus with one fixed, ordinary input. -/
theorem bridge (f g : X → ℤ)
    (test : ∀ x, f x = g x → ∀ m, 0 < m → P m x)
    (transfer : ∀ (m : ℕ) (u x : X), agrees obs m u x → P m u → f x ≡ g x [ZMOD (m:ℤ)]) :
    Liftable P obs ↔ ∃ x, f x = g x := by
  constructor
  · rintro ⟨v,h,x,eq⟩
    exact ⟨x,fixed fun m hm => transfer m (v m) x (eq m hm) (h.1 m hm)⟩
  · rintro ⟨x,hx⟩
    exact ⟨fun _ => x,⟨test x hx,fun _ _ _ _ _ _ => Int.ModEq.refl _⟩,
      x,fun _ _ _ => Int.ModEq.refl _⟩

end Godel
