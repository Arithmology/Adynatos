import PairedNorm
import ClassCoverage
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-! A relation on ideal projections. We never need to choose generators
on all ideals or assume that a smaller order is integrally closed. -/
namespace Adynatos.Pure
open NumberField Ideal ClassCoverage
open scoped nonZeroDivisors

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
local notation "I₀" => (Ideal (𝓞 F))⁰

def evaluate (a : 𝓞 K) (z : T ℤ) := (z.a:𝓞 K) + z.b*a + z.c*a^2

omit [NumberField K] in
theorem evaluate_mul {d : ℤ} {a : 𝓞 K} (ha : a^3 = d) (x y : T ℤ) :
    evaluate a (mul d x y) = evaluate a x * evaluate a y := by
  simp only [evaluate,mul]
  push_cast
  linear_combination -(x.b*y.c + x.c*y.b + x.c*y.c*a)*ha

/-- Sufficient local data to annihilate a projected generator up to a unit.
Squares suffice whenever the unit quotient has exponent at most two. -/
structure OrderRule
    (a : 𝓞 K) (d h : ℤ) (f : T ℤ → ZMod 3) : Prop where
  cube : a^3 = d
  rules : Rules d h f
  norm : ∀ z, Algebra.norm ℤ (evaluate a z) = N d z
  units : ∀ x : (𝓞 K)ˣ, ∃ z, evaluate a z = (x:𝓞 K)^2

structure ProjectionRule (F : Type*) [Field F] [NumberField F] [Algebra K F]
    (a : 𝓞 K) (d h : ℤ) (f : T ℤ → ZMod 3) : Prop extends OrderRule a d h f where
  vanish : ∀ (z : T ℤ) (x : F), Algebra.norm K x = (evaluate a z:K) → f z = 0

def Generated (I : I₀) (a : 𝓞 K) (d h : ℤ) (z : T ℤ) : Prop :=
  IsCoprime (N d z) h ∧ relNorm (𝓞 K) (I : Ideal (𝓞 F)) = span {evaluate a z}

variable {a : 𝓞 K} {d h : ℤ} {f : T ℤ → ZMod 3} {z z' : T ℤ}

lemma Generated.mul {I J : I₀} (cube : a^3 = d) (u : Generated (F := F) I a d h z) (v : Generated (F := F) J a d h z') :
    Generated (F := F) (I*J) a d h (Pure.mul d z z') := by
  constructor
  · rw [mulNorm]
    exact u.1.mul_left v.1
  · change relNorm (𝓞 K) ((I:Ideal (𝓞 F)) * (J:Ideal (𝓞 F))) = _
    rw [map_mul,u.2,v.2,span_singleton_mul_span_singleton,evaluate_mul cube]

/-- Value of a character on one relative norm, on its admissible domain. -/
def Mark (a : 𝓞 K) (d h : ℤ) (f : T ℤ → ZMod 3) (x : 𝓞 F) (v : ZMod 3) :=
  ∃ z, Algebra.intNorm (𝓞 K) (𝓞 F) x = evaluate a z ∧ IsCoprime (N d z) h ∧ f z = v

lemma OrderRule.product (H : OrderRule a d h f) {x y : 𝓞 F} {v w : ZMod 3}
    (l : Mark a d h f x v) (r : Mark a d h f y w) : Mark a d h f (x*y) (v+w) := by
  obtain ⟨z,e,c,rfl⟩ := l
  obtain ⟨t,g,b,rfl⟩ := r
  have cop : IsCoprime (N d (mul d z t)) h := by rw [mulNorm]; exact c.mul_left b
  exact ⟨_, by rw [map_mul,e,g,← evaluate_mul H.cube], cop, H.rules.product _ _ cop⟩

theorem OrderRule.onSquare {I : I₀} (H : OrderRule a d h f)
    (w : Generated (F := F) I a d h z) {x : 𝓞 F} (hx : (I:Ideal (𝓞 F)) = span {x}) :
    Mark a d h f (x^2) (f z + f z) := by
  have rel := w.2
  rw [hx,relNorm_singleton] at rel
  obtain ⟨e,he⟩ := span_singleton_eq_span_singleton.mp rel.symm
  obtain ⟨v,hv⟩ := H.units e
  have nz : IsUnit (N d v) := by
    rw [← H.norm,hv]
    exact (e.isUnit.pow 2).map _
  have vc : IsCoprime (N d v) h := by
    rcases Int.isUnit_iff.mp nz with eq|eq
    · exact ⟨1,0,by simp [eq]⟩
    · exact ⟨-1,0,by simp [eq]⟩
  have zero := H.rules.unit v (by rcases Int.isUnit_iff.mp nz with r|r <;> simp [r])
  have zc : IsCoprime (N d (mul d z z)) h := by rw [mulNorm];exact w.1.mul_left w.1
  have cop : IsCoprime (N d (mul d (mul d z z) v)) h := by rw [mulNorm];exact zc.mul_left vc
  refine ⟨_,?_,cop,?_⟩
  · rw [map_pow,evaluate_mul H.cube,evaluate_mul H.cube,hv,← sq,← mul_pow,he]
  · rw [H.rules.product _ _ cop,H.rules.product _ _ zc,zero,add_zero]

theorem ProjectionRule.principal {I : I₀} (H : ProjectionRule F a d h f)
    (w : Generated (F := F) I a d h z) (hi : ClassGroup.mk0 I = 1) : f z = 0 := by
  obtain ⟨x,hx⟩ := ((ClassGroup.mk0_eq_one_iff I.property).mp hi).principal
  obtain ⟨v,hv,_,eq⟩ := H.onSquare w hx
  apply (by decide : ∀ i : ZMod 3, i+i=0 → i=0)
  rw [← eq]
  apply H.vanish v (↑(x^2):F)
  rw [← hv]
  exact (Algebra.algebraMap_intNorm (K:=K) (L:=F) (A:=𝓞 K) (x^2)).symm

variable {L : Type*} [Field L] [NumberField L] [Algebra L F]
variable {b : 𝓞 L} {e : ℤ} {g : T ℤ → ZMod 3}

def Paired (a : 𝓞 K) (b : 𝓞 L) (d e h : ℤ) (f g : T ℤ → ZMod 3)
    (I : I₀) (v : ZMod 3) : Prop :=
  ∃ x y, Generated (F := F) I a d h x ∧ Generated (F := F) I b e h y ∧ f x + g y = v

lemma generatedOne (F : Type*) [Field F] [NumberField F] [Algebra K F] (a : 𝓞 K) (d h : ℤ) :
    Generated (F := F) 1 a d h (emb 1) := by
  constructor
  · exact ⟨1,0,by simp [N,emb]⟩
  · change relNorm (𝓞 K) (1 : Ideal (𝓞 F)) = _
    rw [map_one]
    simp [evaluate, emb]

/-- Every pair with actual ideal projections inherits the bounded-class
identity. No claim that every pair of equal norms lifts to such an ideal. -/
theorem transferWith (A : OrderRule a d h f) (B : OrderRule b e h g)
    (kill : ∀ I : I₀, ∀ v, Paired (F:=F) a b d e h f g I v → ClassGroup.mk0 I = 1 → v = 0)
    {m : ℕ} (bound : minkowskiNormBound F < (m:ℝ) + 1)
    (small : Represents (K := F) (fun J => Paired (F := F) a b d e h f g J 0) m)
    {I : I₀} {x y : T ℤ} (hx : Generated (F := F) I a d h x)
    (hy : Generated (F := F) I b e h y) : f x + g y = 0 := by
  refine vanishRelation (K := F) (Paired (F := F) a b d e h f g) ?_ ?_ ?_
    bound small (I := I) ⟨x,y,hx,hy,rfl⟩
  · refine ⟨_,_,generatedOne F a d h,generatedOne F b e h,?_⟩
    have H : IsCoprime ((1:ℤ)^3) h := ⟨1,0,by simp⟩
    rw [A.rules.scalar _ H,B.rules.scalar _ H,add_zero]
  · rintro I J _ _ ⟨x,y,hx,hy,rfl⟩ ⟨z,t,hz,ht,rfl⟩
    have h1 := Generated.mul A.cube hx hz
    have h2 := Generated.mul B.cube hy ht
    exact ⟨_,_,h1,h2,by rw [A.rules.product _ _ h1.1,B.rules.product _ _ h2.1]; abel⟩
  · exact kill _ _

theorem projectionTransfer (A : ProjectionRule F a d h f) (B : ProjectionRule F b e h g)
    {m : ℕ} (bound : minkowskiNormBound F < (m:ℝ) + 1)
    (small : Represents (K := F) (fun J => Paired (F := F) a b d e h f g J 0) m)
    {I : I₀} {x y : T ℤ} (hx : Generated (F := F) I a d h x)
    (hy : Generated (F := F) I b e h y) : f x + g y = 0 := by
  apply transferWith A.toOrderRule B.toOrderRule _ bound small hx hy
  rintro I _ ⟨x,y,hx,hy,rfl⟩ hi
  rw [A.principal hx hi,B.principal hy hi,add_zero]

end Adynatos.Pure
