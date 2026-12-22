import ShadowRows
import Projection

/-! No additive order-three condition on these two local projections
can separate the 71 residue classes from all primitive pairs of equal norm. -/
namespace Check.Limit
open Adynatos.Pure Adynatos.Pure.NormShadow Adynatos.Pure.CharacterPrecision

def first (x : ℤ) : T ℤ := ⟨5*x,-1,0⟩
def second (y z : ℤ) := mul 10 (sc (-1) ⟨-9,0,2⟩) (proj y z)

def image (i j : ZMod 9) :=
  let y := 2+3*i
  let z := 1+3*j
  mul 10 ⟨9,0,-2⟩ ⟨4*z+5*y,2*z+2*y,z+y⟩

theorem covers (rows : List Row)
    (all : ∀ i j : ZMod 9, rows.any (matchesAt (red 5 (first 0)) (image i j)) = true)
    (x y z : ℤ) (hy : y%3=2) (hz : z%3=1) :
    rows.any (matchesAt (red 5 (first x)) (red 9 (second y z))) = true := by
  obtain ⟨i,rfl⟩ : ∃ i : ℤ, y = 2+3*i := ⟨y/3,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, z = 1+3*j := ⟨z/3,by omega⟩
  have l : red 5 (first x) = red 5 (first 0) := by
    ext <;> simp [first,red,show (5:ZMod 5)=0 by decide]
  have r : red 9 (second (2+3*i) (1+3*j)) = image i j := by
    rw [second,redMul]
    simp [image,sc,red,proj]
  rw [l,r]
  exact all i j

set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
theorem reached (x y z : ℤ) (hy : y%3=2) (hz : z%3=1) :
    Reached 2 10 15 5 9 (red 5 (first x)) (red 9 (second y z)) :=
  NormShadow.check _ ok (covers samples (by decide +kernel) x y z hy hz)

theorem allPredicates (P : T (ZMod 5) → T (ZMod 9) → Prop)
    (necessary : ∀ a b, Admissible 2 10 15 a b → P (red 5 a) (red 9 b))
    (x y z : ℤ) (hy : y%3=2) (hz : z%3=1) :
    P (red 5 (first x)) (red 9 (second y z)) :=
  preserves (reached x y z hy hz) P necessary

theorem allPowers (m n : ℕ) (f g : T ℤ → ZMod 3)
    (fl : Law 2 5 f) (fr : Reads 2 5 m f) (gl : Law 10 3 g) (gr : Reads 10 3 n g)
    (P : ZMod 3 → ZMod 3 → Prop)
    (necessary : ∀ a b, Admissible 2 10 15 a b → P (f a) (g b))
    (x y z : ℤ) (hy : y%3=2) (hz : z%3=1) :
    P (f (first x)) (g (second y z)) :=
  characters (p:=5) (q:=3) (X:=first x) (Y:=second y z)
    (reached x y z hy hz) (by decide) (by decide) (by decide) (by decide)
    fl fr gl gr P necessary

end Check.Limit
