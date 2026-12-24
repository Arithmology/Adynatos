import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic

/- A small proof checker for disjoint sets of possible integer residues.
   Atoms range independently. Indexed terms share one assignment on both sides. -/
namespace Adynatos.Residues

/-- Project two equalities onto a common difference before residue search. -/
theorem difference {a b c d : ℤ} (h : a=b) (g : c=d) : a-c=b-d := by rw [h,g]

inductive Form (α : Type) where
  | atom (x : α)
  | var (i : Nat)
  | lit (x : ℤ)
  | add (a b : Form α)
  | sub (a b : Form α)
  | mul (a b : Form α)
  | neg (a : Form α)
  | pow (a : Form α) (n : ℕ)

def eval (t : Form ℤ) (xs : List ℤ := []) : ℤ :=
  match t with
  | .atom x | .lit x => x
  | .var i => xs[i]?.getD 0
  | .add a b => eval a xs + eval b xs
  | .sub a b => eval a xs - eval b xs
  | .mul a b => eval a xs * eval b xs
  | .neg a => -eval a xs
  | .pow a n => eval a xs ^ n

def combine (m : ℕ) (op : ℤ → ℤ → ℤ) (xs ys : List ℤ) : List ℤ :=
  (xs.flatMap fun x => ys.map fun y => op x y % m).eraseDups

def residues (m : ℕ) := (List.range m).map Int.ofNat

def values {α} (m : ℕ) (t : Form α) (xs : List ℤ := []) : List ℤ :=
  match t with
  | .atom _ => residues m
  | .var i => [xs[i]?.getD 0]
  | .lit x => [x % m]
  | .add a b => combine m (· + ·) (values m a xs) (values m b xs)
  | .sub a b => combine m (· - ·) (values m a xs) (values m b xs)
  | .mul a b => combine m (· * ·) (values m a xs) (values m b xs)
  | .neg a => ((values m a xs).map fun (x : ℤ) => -x % (m:ℤ)).eraseDups
  | .pow a n => ((values m a xs).map fun (x : ℤ) => x^n % (m:ℤ)).eraseDups

theorem memCombine {m : ℕ} {f : ℤ → ℤ → ℤ} {x y : ℤ} {xs ys : List ℤ}
    (hx : x % m ∈ xs) (hy : y % m ∈ ys)
    (h : f (x % m) (y % m) ≡ f x y [ZMOD (m:ℤ)]) :
    f x y % m ∈ combine m f xs ys :=
  List.mem_eraseDups.mpr (List.mem_flatMap.mpr
    ⟨_, hx, List.mem_map.mpr ⟨_, hy, h.eq⟩⟩)

theorem memResidues (m : ℕ) (pos : 0 < m) (x : ℤ) : x % m ∈ residues m := by
  have p : 0 < (m:ℤ) := by omega
  have nonneg := Int.emod_nonneg x p.ne'
  exact List.mem_map.mpr ⟨(x % m).toNat,
    List.mem_range.mpr ((Int.toNat_lt nonneg).mpr (Int.emod_lt_of_pos x p)),
    Int.toNat_of_nonneg nonneg⟩

theorem sound (m : ℕ) (pos : 0 < m) (t : Form ℤ) (xs : List ℤ := []) :
    eval t xs % m ∈ values m t (xs.map (· % (m:ℤ))) := by
  induction t with
  | atom x => exact memResidues m pos x
  | var i => cases h : xs[i]? <;> simp [eval, values, h]
  | lit x => exact List.mem_singleton_self _
  | add a b ha hb =>
    exact memCombine (f := (· + ·)) ha hb
      ((Int.mod_modEq _ _).add (Int.mod_modEq _ _))
  | sub a b ha hb =>
    exact memCombine (f := (· - ·)) ha hb
      ((Int.mod_modEq _ _).sub (Int.mod_modEq _ _))
  | mul a b ha hb =>
    exact memCombine (f := (· * ·)) ha hb
      ((Int.mod_modEq _ _).mul (Int.mod_modEq _ _))
  | neg a ha =>
    exact List.mem_eraseDups.mpr (List.mem_map.mpr
      ⟨_, ha, (Int.mod_modEq (eval a xs) m).neg.eq⟩)
  | pow a n ha =>
    exact List.mem_eraseDups.mpr (List.mem_map.mpr
      ⟨_, ha, ((Int.mod_modEq (eval a xs) m).pow n).eq⟩)

def apart (xs ys : List ℤ) : Bool := xs.all fun x => decide (x ∉ ys)

theorem reject (m : ℕ) (a b : Form ℤ) (pos : 0 < m)
    (cert : apart (values m a) (values m b) = true) (h : eval a = eval b) : False := by
  have ha := sound m pos a
  have notmem := of_decide_eq_true (List.all_eq_true.mp cert _ ha)
  rw [h] at notmem
  exact notmem (sound m pos b)

def allApart {α} (m : ℕ) (a b : Form α) : Nat → List ℤ → Bool
  | 0, rs => apart (values m a rs) (values m b rs)
  | n+1, rs => (residues m).all fun r => allApart m a b n (rs ++ [r])

theorem rejectShared (m : ℕ) (a b : Form ℤ) (xs : List ℤ) (pos : 0 < m)
    (cert : allApart m a b xs.length [] = true) (h : eval a xs = eval b xs) : False := by
  have specialize (ys rs : List ℤ) (ok : allApart m a b ys.length rs = true) :
      allApart m a b 0 (rs ++ ys.map (· % (m:ℤ))) = true := by
    induction ys generalizing rs with
    | nil => simpa using ok
    | cons y ys ih =>
      rw [List.length_cons, allApart] at ok
      simpa only [List.map_cons, List.append_assoc, List.singleton_append]
        using ih _ (List.all_eq_true.mp ok _ (memResidues m pos y))
  have ok := specialize xs [] cert
  rw [List.nil_append, allApart] at ok
  have notmem := of_decide_eq_true (List.all_eq_true.mp ok _ (sound m pos a xs))
  rw [h] at notmem
  exact notmem (sound m pos b xs)

end Adynatos.Residues
