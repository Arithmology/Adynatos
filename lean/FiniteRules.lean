import Refutation

namespace Adynatos.Refutation

/-- A local constraint reads a specified list of observations. -/
structure Test where
  scope : List ℕ
  violation : List ℤ → Bool

def mono (s : List ℕ) : Test := ⟨s,fun v => v.all (· == v.headD 0)⟩
def one (s : List ℕ) : Test := ⟨s,fun v => v.sum != 1⟩
def odd (s : List ℕ) : Test := ⟨s,fun v => v.sum % 2 != 1⟩
def even (s : List ℕ) : Test := ⟨s,fun v => v.sum % 2 != 0⟩

def Satisfies (tests : List Test) (v : ℕ → ℤ) :=
  ∀ t ∈ tests, t.violation (t.scope.map v) = false

def readValues (ctx : Path) (scope : List ℕ) :=
  scope.mapM (fun i => ctx.lookup i)

def finiteRules (width : ℕ) (tests : List Test) : Rules where
  choices _ _ := (List.range width).map (fun i : ℕ => (i:ℤ))
  reject ctx j := match tests[j]? with
    | none => false
    | some t => match readValues ctx t.scope with
      | none => false
      | some vs => t.violation vs

theorem lookup {ctx : Path} {v : ℕ → ℤ} (hm : Matches v ctx)
    {i : ℕ} {a : ℤ} (h : ctx.lookup i = some a) : v i = a := by
  induction ctx with
  | nil => simp at h
  | cons p tail ih =>
    rcases p with ⟨j,b⟩
    by_cases e : i=j
    · subst j
      simp at h
      rw [←h]
      exact hm (i,b) (by simp)
    exact ih (fun u hu => hm u (List.mem_cons_of_mem _ hu)) (by simpa [List.lookup,beq_eq_false_iff_ne.mpr e] using h)

theorem read_sound {ctx : Path} {v : ℕ → ℤ} (hm : Matches v ctx)
    {scope : List ℕ} {vs : List ℤ} (h : readValues ctx scope = some vs) :
    scope.map v = vs := by
  induction scope generalizing vs with
  | nil => simpa [readValues] using h
  | cons i tail ih =>
    cases a : ctx.lookup i with
    | none => simp [readValues,List.mapM_cons,a] at h
    | some x =>
      cases b : readValues ctx tail with
      | none => simp [readValues,List.mapM_cons,a,readValues] at b h; simp [b] at h
      | some xs =>
        have r := ih b
        unfold readValues at b
        simpa [readValues,List.mapM_cons,a,b,lookup hm a,r] using h

def values {width : ℕ} (f : ℕ → Fin width) (i : ℕ) : ℤ := f i

theorem finiteSound (width : ℕ) (tests : List Test) :
    Sound (fun f : ℕ → Fin width => Satisfies tests (values f)) values (finiteRules width tests) := by
  constructor
  · intro f _ _ _ i
    exact List.mem_map.mpr ⟨(f i).val,List.mem_range.mpr (f i).isLt,rfl⟩
  intro f hf ctx hm j bad
  simp only [finiteRules] at bad
  split at bad
  · contradiction
  next t ht =>
    split at bad
    · contradiction
    next vs hv =>
      have h := hf t (List.mem_of_getElem? ht)
      rw [read_sound hm hv,bad] at h
      contradiction

theorem finite (width : ℕ) (tests : List Test) (tree : Tree)
    (ok : check (finiteRules width tests) [] tree = true) :
    ∀ f : ℕ → Fin width, ¬ Satisfies tests (values f) :=
  refute (finiteSound width tests) tree ok

end Adynatos.Refutation
