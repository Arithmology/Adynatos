import Mathlib.Data.Int.Basic

/- A proof tree concerns an arbitrary hypothetical witness. Neither the
partition nor the local contradiction test is trusted to the search. -/
namespace Adynatos.Refutation

abbrev Path := List (ℕ × ℤ)
def Matches (v : ℕ → ℤ) (ctx : Path) := ∀ a ∈ ctx, v a.1 = a.2

structure Rules where
  choices : Path → ℕ → List ℤ
  reject : Path → ℕ → Bool

structure Sound {α : Type*} (P : α → Prop) (view : α → ℕ → ℤ) (r : Rules) : Prop where
  cover : ∀ w, P w → ∀ ctx, Matches (view w) ctx → ∀ i, view w i ∈ r.choices ctx i
  exclude : ∀ w, P w → ∀ ctx, Matches (view w) ctx → ∀ j, r.reject ctx j = true → False

inductive Tree where
  | gap
  | leaf (reason : ℕ)
  | fork (key size : ℕ) (child : ℕ → Tree)

def split (key : ℕ) (children : List Tree) : Tree :=
  .fork key children.length (fun j => children[j]?.getD .gap)

def check (r : Rules) (ctx : Path) : Tree → Bool
  | .gap => false
  | .leaf j => r.reject ctx j
  | .fork i size child =>
    let vals := r.choices ctx i
    vals.length == size && vals.zipIdx.all fun a =>
      check r ((i,a.1)::ctx) (child a.2)

theorem refute {α : Type*} {P : α → Prop} {view : α → ℕ → ℤ} {r : Rules}
    (h : Sound P view r) (tree : Tree) (valid : check r [] tree = true) :
    ∀ w, P w → False := by
  intro w hw
  have aux (t : Tree) (ctx : Path) (matchCtx : Matches (view w) ctx)
      (ok : check r ctx t = true) : False := by
    induction t generalizing ctx with
    | gap => simp [check] at ok
    | leaf j => exact h.exclude w hw ctx matchCtx j ok
    | fork i size child ih =>
      have mem := h.cover w hw ctx matchCtx i
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
      have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
      have hit : (view w i,j.val) ∈ (r.choices ctx i).zipIdx := by
        exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨j.isLt,hj⟩)
      apply ih j.val ((i,view w i)::ctx) _ (row _ hit)
      intro a ha
      rcases List.mem_cons.mp ha with rfl|old
      · rfl
      exact matchCtx a old
  exact aux tree [] (by simp [Matches]) valid

/-- A partial proof may narrow an unbounded problem. The original
claim still requires refuting every witness in the remaining region. -/
theorem remainder {α : Type*} {P R : α → Prop}
    (necessary : ∀ w, P w → R w) :
    (∀ w, P w → False) ↔ (∀ w, R w → P w → False) :=
  ⟨fun no w _ => no w,fun no w h => no w (necessary w h) h⟩

/-- A limit on finite refutations. If every finite family of observations
has a common model at arbitrary height, any finite list of filters sound
on those observations leaves a model above any bounded exclusions. -/
theorem survives {α β : Type*} (observes : ℕ → α → Prop) (height : α → ℤ)
    (query : β → ℕ) (allows : β → α → Prop)
    (escape : ∀ ms : List ℕ, (∀ m ∈ ms, 0<m) → ∀ B : ℕ,
      ∃ w, (B:ℤ) < height w ∧ ∀ m ∈ ms, observes m w)
    (gs : List β) (valid : ∀ g ∈ gs, 0 < query g ∧ ∀ w, observes (query g) w → allows g w)
    (B : ℕ) : ∃ w, (B:ℤ) < height w ∧ ∀ g ∈ gs, allows g w := by
  have pos : ∀ m ∈ gs.map query, 0<m := by
    intro m hm
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hm
    exact (valid g hg).1
  obtain ⟨w,hw,pass⟩ := escape _ pos B
  exact ⟨w,hw,fun g hg => (valid g hg).2 w (pass _ (List.mem_map_of_mem hg))⟩

end Adynatos.Refutation
