import Bridges
import LocalSeven

namespace Trials
open Adynatos.Refutation

/-- Arbitrary positive moduli, keep sets, trees and finite bounds.
The conclusion is only about the regions left by these certificates. -/
def Limit (k : ℤ) := ∀ gs : List Guard,
  (∀ g ∈ gs, 0<g.1 ∧ ∃ tree, check (Product.projection (cubes k) g.1 g.2) [] tree = true) →
  ∀ B : ℕ, ∃ t : ℤ, (B:ℤ) < t ∧ OpenCase B gs t

theorem limit {k n : ℤ} (src : ThreeCubes.Passes k n) : Limit k := by
  intro gs valid B
  let sum := fun w : ℤ × ℤ × ℤ => w.1+w.2.1+w.2.2
  let test := fun (m : ℕ) (w : ℤ × ℤ × ℤ) => w.1^3+w.2.1^3+w.2.2^3 ≡ k [ZMOD m]
  have escape : ∀ ms : List ℕ, (∀ m ∈ ms, 0<m) → ∀ H : ℕ,
      ∃ w, (H:ℤ) < sum w ∧ ∀ m ∈ ms, test m w := by
    intro ms pos H
    obtain ⟨t,a,b,ht,_,_,pass⟩ := src ms pos H
    exact ⟨(3*t+b,3*t+a,-(3*t+a+b)),by dsimp [sum]; omega,fun m hm => (pass m hm).2⟩
  have sound : ∀ g ∈ gs, 0<g.1 ∧ ∀ w, test g.1 w → Fits g (sum w) := by
    intro g hg
    obtain ⟨hm,tree,ok⟩ := valid g hg
    exact ⟨hm,fun w h => project hm g.2 tree ok _ h w.1 w.2.1 w.2.2 rfl⟩
  obtain ⟨w,hw,pass⟩ := survives test sum Prod.fst (fun g w => Fits g (sum w)) escape gs sound B
  exact ⟨sum w,hw,lt_of_lt_of_le hw (le_abs_self _),pass⟩

end Trials
