import ImageRows

/-! Exact simultaneous image and two independent, strictly weaker images. -/
namespace Check.Limit
open Adynatos.Pure Adynatos.Pure.NormShadow

theorem memFirst (a : T ℤ) : firstTest a = true ↔ ∃ x, a = first x := by
  rw [firstTest,decide_eq_true_eq,← firstImage]
  simp only [first,T.ext_iff]

theorem memSecond (b : T ℤ) : secondTest b = true ↔ ∃ y z, b = second y z := by
  have formula (y z : ℤ) : second y z = ⟨5*y-4*z,-2*y-2*z,-y+z⟩ := by
    ext <;> simp only [second,sc,mul,proj] <;> ring
  rw [secondTest,decide_eq_true_eq,← secondImage]
  simp only [formula,T.ext_iff]

theorem exactCubic :
    (∃ x y z : ℤ, 125*x^3+355*y^3+284*z^3=2) ↔
    ∃ a b, firstTest a ∧ secondTest b ∧ N 2 a = N 10 b := by
  have gap (x y z : ℤ) : N 2 (first x) - N 10 (second y z) =
      125*x^3+355*y^3+284*z^3-2 := by
    simp only [N,first,second,sc,mul,proj]
    ring
  constructor
  · rintro ⟨x,y,z,h⟩
    exact ⟨first x,second y z,(memFirst _).mpr ⟨x,rfl⟩,(memSecond _).mpr ⟨y,z,rfl⟩,
      sub_eq_zero.mp (by rw [gap,h,sub_self])⟩
  · rintro ⟨a,b,ha,hb,h⟩
    obtain ⟨x,rfl⟩ := (memFirst _).mp ha
    obtain ⟨y,z,rfl⟩ := (memSecond _).mp hb
    exact ⟨x,y,z,sub_eq_zero.mp (by rw [← gap,h,sub_self])⟩

def apart (side : Bool) (a b : T ℤ) :=
  (firstTest a == side) && (secondTest b == !side)

set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
theorem independent (side : Bool) (x y z : ℤ) (hy : y%3=2) (hz : z%3=1) :
    ∃ a b, Admissible 2 10 15 a b ∧ apart side a b ∧
      red 5 a = red 5 (first x) ∧ red 9 b = red 9 (second y z) := by
  let rows := if side then leftTable else rightTable
  have ok : rows.all (fun w => valid 2 10 15 w && apart side w.x w.y) = true := by
    unfold rows
    cases side <;> decide +kernel
  have all : ∀ i j : ZMod 9, rows.any (matchesAt (red 5 (first 0)) (image i j)) = true := by
    unfold rows
    cases side <;> decide +kernel
  exact checkWith (apart side) rows ok (covers rows all x y z hy hz)

theorem separate (P Q : T (ZMod 5) → T (ZMod 9) → Prop)
    (left : ∀ a b, Admissible 2 10 15 a b → (∃ x, a = first x) → P (red 5 a) (red 9 b))
    (right : ∀ a b, Admissible 2 10 15 a b → (∃ y z, b = second y z) → Q (red 5 a) (red 9 b))
    (x y z : ℤ) (hy : y%3=2) (hz : z%3=1) :
    P (red 5 (first x)) (red 9 (second y z)) ∧ Q (red 5 (first x)) (red 9 (second y z)) := by
  constructor
  · obtain ⟨a,b,h,side,ea,eb⟩ := independent true x y z hy hz
    rw [← ea,← eb]
    simp only [apart,Bool.and_eq_true,beq_iff_eq] at side
    exact left a b h ((memFirst _).mp side.1)
  · obtain ⟨a,b,h,side,ea,eb⟩ := independent false x y z hy hz
    rw [← ea,← eb]
    simp only [apart,Bool.and_eq_true,beq_iff_eq] at side
    exact right a b h ((memSecond _).mp side.2)

end Check.Limit
