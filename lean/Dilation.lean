import AdynatosResidues
import Jump

namespace Adynatos.Dilation
open Residues

/-- All modular solutions put one coordinate in a single residue class. -/
def forced (f : Form ℤ) (m i : ℕ) (p b : ℤ) : ℕ → List ℤ → Bool
  | 0, rs => decide (0 ∈ values m f rs → p ∣ rs[i]?.getD 0 - b)
  | n+1, rs => (residues m).all fun r => forced f m i p b n (rs ++ [r])

theorem peel (f : Form ℤ) (xs : List ℤ) (m i : ℕ) (p b x : ℤ)
    (pos : 0<m) (div : p∣(m:ℤ)) (idx : xs[i]?=some x)
    (cert : forced f m i p b xs.length [] = true) (h : eval f xs=0) :
    ∃ y : ℤ, x=p*y+b := by
  have specialize (ys rs : List ℤ) (ok : forced f m i p b ys.length rs = true) :
      forced f m i p b 0 (rs ++ ys.map (· % (m:ℤ))) = true := by
    induction ys generalizing rs with
    | nil => simpa using ok
    | cons y ys ih =>
      rw [List.length_cons,forced] at ok
      simpa only [List.map_cons,List.append_assoc,List.singleton_append]
        using ih _ (List.all_eq_true.mp ok _ (memResidues m pos y))
  have ok := specialize xs [] cert
  rw [List.nil_append,forced,List.getElem?_map,idx] at ok
  have member := sound m pos f xs
  rw [h,Int.zero_emod] at member
  have dv : p ∣ x % (m:ℤ)-b := of_decide_eq_true ok member
  have same := (Int.ModEq.of_dvd div (Int.mod_modEq x m)).sub (Int.ModEq.refl b)
  obtain ⟨y,hy⟩ := same.dvd_iff.mp dv
  exact ⟨y,by omega⟩

end Adynatos.Dilation
