import AdynatosResidues
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Adynatos.QuadraticDivisor
open Residues

/-- At each solution modulo m, the divisor belongs to the proposed classes. -/
def check (m : ℕ) (f d : Form ℤ) (rs : List ℤ) : ℕ → List ℤ → Bool
  | 0, xs => decide (0 ∈ values m f xs → ∀ r ∈ values m d xs, r ∈ rs)
  | n+1, xs => (residues m).all fun r => check m f d rs n (xs ++ [r])

theorem restrict (m : ℕ) (f d : Form ℤ) (rs xs : List ℤ) (pos : 0<m)
    (cert : check m f d rs xs.length [] = true) (h : eval f xs=0) :
    eval d xs % (m:ℤ) ∈ rs := by
  have specialize (ys zs : List ℤ) (ok : check m f d rs ys.length zs = true) :
      check m f d rs 0 (zs ++ ys.map (· % (m:ℤ))) = true := by
    induction ys generalizing zs with
    | nil => simpa using ok
    | cons y ys ih =>
      rw [List.length_cons,check] at ok
      simpa only [List.map_cons,List.append_assoc,List.singleton_append]
        using ih _ (List.all_eq_true.mp ok _ (memResidues m pos y))
  have ok := specialize xs [] cert
  rw [List.nil_append,check] at ok
  have mem := sound m pos f xs
  rw [h,Int.zero_emod] at mem
  exact of_decide_eq_true ok mem _ (sound m pos d xs)

/-- A square modulo an odd divisor cannot have Jacobi symbol -1.
    Removing a factor of four keeps the residue table small. -/
theorem reject {x d a b : ℤ} (div : d ∣ x^2-a) (odd : d.natAbs % 2 = 1)
    (scale : a=b ∨ a=4*b) (bad : jacobiSym b (d.natAbs % (4*b.natAbs)) = -1) : False := by
  rw [← jacobiSym.mod_right b (Nat.odd_iff.mpr odd)] at bad
  have neg : jacobiSym a d.natAbs = -1 := by
    rcases scale with h|h
    · rwa [h]
    · rw [← jacobiSym.div_four_left (a:=a) (by omega) odd, show a/4=b by omega]
      exact bad
  have same : a ≡ x^2 [ZMOD (d.natAbs:ℤ)] := Int.modEq_iff_dvd.mpr (by simpa using div)
  rw [jacobiSym.mod_left' same.eq, jacobiSym.pow_left] at neg
  have := sq_nonneg (jacobiSym x d.natAbs)
  omega

end Adynatos.QuadraticDivisor
