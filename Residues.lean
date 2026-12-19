import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic

/- A small proof checker for disjoint sets of possible integer residues.
   Opaque subexpressions range over *all* residues, even on repeated use. -/
namespace Adynatos.Residues

inductive Form (α : Type) where
  | atom (x : α)
  | lit (x : ℤ)
  | add (a b : Form α)
  | sub (a b : Form α)
  | mul (a b : Form α)
  | neg (a : Form α)
  | pow (a : Form α) (n : ℕ)

def eval : Form ℤ → ℤ
  | .atom x | .lit x => x
  | .add a b => eval a + eval b
  | .sub a b => eval a - eval b
  | .mul a b => eval a * eval b
  | .neg a => -eval a
  | .pow a n => eval a ^ n

def combine (m : ℕ) (op : ℤ → ℤ → ℤ) (xs ys : List ℤ) : List ℤ :=
  (xs.flatMap fun x => ys.map fun y => op x y % m).eraseDups

def values {α} (m : ℕ) : Form α → List ℤ
  | .atom _ => (List.range m).map Int.ofNat
  | .lit x => [x % m]
  | .add a b => combine m (· + ·) (values m a) (values m b)
  | .sub a b => combine m (· - ·) (values m a) (values m b)
  | .mul a b => combine m (· * ·) (values m a) (values m b)
  | .neg a => ((values m a).map fun (x : ℤ) => -x % (m:ℤ)).eraseDups
  | .pow a n => ((values m a).map fun (x : ℤ) => x^n % (m:ℤ)).eraseDups

theorem memCombine {m : ℕ} {f : ℤ → ℤ → ℤ} {x y : ℤ} {xs ys : List ℤ}
    (hx : x % m ∈ xs) (hy : y % m ∈ ys)
    (h : f (x % m) (y % m) ≡ f x y [ZMOD (m:ℤ)]) :
    f x y % m ∈ combine m f xs ys :=
  List.mem_eraseDups.mpr (List.mem_flatMap.mpr
    ⟨_, hx, List.mem_map.mpr ⟨_, hy, h.eq⟩⟩)

theorem sound (m : ℕ) (pos : 0 < m) (t : Form ℤ) : eval t % m ∈ values m t := by
  induction t with
  | atom x =>
    have p : 0 < (m:ℤ) := by omega
    have nonneg := Int.emod_nonneg x p.ne'
    exact List.mem_map.mpr ⟨(x % m).toNat,
      List.mem_range.mpr ((Int.toNat_lt nonneg).mpr (Int.emod_lt_of_pos x p)),
      Int.toNat_of_nonneg nonneg⟩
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
      ⟨_, ha, (Int.mod_modEq (eval a) m).neg.eq⟩)
  | pow a n ha =>
    exact List.mem_eraseDups.mpr (List.mem_map.mpr
      ⟨_, ha, ((Int.mod_modEq (eval a) m).pow n).eq⟩)

def apart (xs ys : List ℤ) : Bool := xs.all fun x => decide (x ∉ ys)

theorem reject (m : ℕ) (a b : Form ℤ) (pos : 0 < m)
    (cert : apart (values m a) (values m b) = true) (h : eval a = eval b) : False := by
  have ha := sound m pos a
  have notmem := of_decide_eq_true (List.all_eq_true.mp cert _ ha)
  rw [h] at notmem
  exact notmem (sound m pos b)

end Adynatos.Residues
