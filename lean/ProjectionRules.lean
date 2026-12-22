import ProductRules
import Mathlib.Data.Int.ModEq

namespace Adynatos.Refutation.Product

/-- Finite observations of a possibly unbounded family. Every surviving
parameter residue is kept, even when search stopped for lack of budget. -/
def residues (m : ℕ) := (List.range m).map fun i : ℕ => (i:ℤ)

def projection (f : Form) (m : ℕ) (keep : List ℤ) : Rules where
  choices _ i := if i=0 then (residues m).filter (fun t => decide (t ∉ keep)) else residues m
  reject ctx _ := match ctx.lookup 0, ctx.lookup 1, ctx.lookup 2 with
    | some t, some a, some b =>
      decide ((f.scale*a*b*(f.total t-a-b)) % (m:ℤ) ≠ f.rhs t % (m:ℤ))
    | _,_,_ => false

def Respects (f : Form) (m : ℕ) :=
  ∀ x y : ℤ, x ≡ y [ZMOD m] →
    f.total x ≡ f.total y [ZMOD m] ∧ f.rhs x ≡ f.rhs y [ZMOD m]

def observe (m : ℕ) (p : Point) (i : ℕ) :=
  (if i=0 then p.t else if i=1 then p.a else p.b) % (m:ℤ)

theorem project {f : Form} {m : ℕ} (hm : 0<m) (res : Respects f m)
    (keep : List ℤ) (tree : Tree) (ok : check (projection f m keep) [] tree = true)
    (t a b c : ℤ) (total : a+b+c=f.total t) (prod : f.scale*a*b*c ≡ f.rhs t [ZMOD m]) :
    t%(m:ℤ) ∈ keep := by
  let P := fun p : Point => p.a+p.b+p.c=f.total p.t ∧
    f.scale*p.a*p.b*p.c ≡ f.rhs p.t [ZMOD m] ∧ p.t%(m:ℤ) ∉ keep
  have inside (x : ℤ) : x%(m:ℤ) ∈ residues m := by
    have := Int.emod_nonneg x (by omega : (m:ℤ)≠0)
    have := Int.emod_lt_of_pos x (by omega : 0<(m:ℤ))
    exact List.mem_map.mpr ⟨(x%(m:ℤ)).toNat,List.mem_range.mpr (by omega),by omega⟩
  have proof : Sound P (observe m) (projection f m keep) := by
    constructor
    · intro p h _ _ i
      by_cases z : i=0
      · subst i
        exact List.mem_filter.mpr ⟨inside p.t,decide_eq_true h.2.2⟩
      simp only [projection,ite_eq_right z]
      exact inside _
    rintro p ⟨sum,eq,_⟩ ctx matchCtx _ fail
    simp only [projection] at fail
    split at fail
    next t' a' b' ht ha hb =>
      have aux (x y : ℤ) (h : x%(m:ℤ)=y) : x ≡ y [ZMOD m] := by
        rw [←h];exact (Int.mod_modEq _ _).symm
      obtain ⟨ts,te⟩ := res p.t t' (aux _ _ (lookup matchCtx ht))
      have ea := aux p.a a' (lookup matchCtx ha)
      have eb := aux p.b b' (lookup matchCtx hb)
      have ec := (ts.sub ea).sub eb
      rw [←sum,show p.a+p.b+p.c-p.a-p.b=p.c by ring] at ec
      have h := (((ea.mul_left f.scale).mul eb).mul ec)
      exact of_decide_eq_true fail (h.symm.trans (eq.trans te))
    · contradiction
  by_contra dropped
  exact refute proof tree ok ⟨t,a,b,c⟩ ⟨total,prod,dropped⟩

end Adynatos.Refutation.Product
