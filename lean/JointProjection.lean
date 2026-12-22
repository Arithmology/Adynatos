import OrderProjection
import LocalFiltration
import NormPrecision

/-! A pair of local characters can vanish in sum on a common principal
ideal even when neither vanishes separately. -/
namespace Adynatos.Pure
open NumberField Ideal LocalNorm ClassCoverage LocalFiltration
open scoped nonZeroDivisors
variable {K L F : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F] [Algebra K F] [Algebra L F]
variable {a : 𝓞 K} {b : 𝓞 L} {d e h : ℤ} {f g : T ℤ → ZMod 3}
local notation "I₀" => (Ideal (𝓞 F))⁰

def JointMark (a : 𝓞 K) (b : 𝓞 L) (d e h : ℤ) (f g : T ℤ → ZMod 3)
    (x : 𝓞 F) (v : ZMod 3) : Prop :=
  ∃ l r, Mark a d h f x l ∧ Mark b e h g x r ∧ l+r = v

lemma jointProduct (A : OrderRule a d h f) (B : OrderRule b e h g)
    (x y : 𝓞 F) (v w : ZMod 3) (l : JointMark a b d e h f g x v)
    (r : JointMark a b d e h f g y w) : JointMark a b d e h f g (x*y) (v+w) := by
  obtain ⟨_,_,u,t,rfl⟩ := l
  obtain ⟨_,_,s,z,rfl⟩ := r
  exact ⟨_,_,A.product u s,B.product t z, by abel⟩

theorem jointPrincipal (A : OrderRule a d h f) (B : OrderRule b e h g)
    (kill : ∀ (x : 𝓞 F) v, JointMark a b d e h f g x v → v = 0)
    (I : I₀) (v : ZMod 3) (pair : Paired (F:=F) a b d e h f g I v)
    (hi : ClassGroup.mk0 I = 1) : v = 0 := by
  obtain ⟨x,hx⟩ := ((ClassGroup.mk0_eq_one_iff I.property).mp hi).principal
  obtain ⟨z,t,hz,ht,rfl⟩ := pair
  apply (by decide : ∀ j : ZMod 3, j+j=0 → j=0)
  exact kill (x^2) _ ⟨_,_,A.onSquare hz hx,B.onSquare ht hx,by abel⟩

theorem jointTransfer (A : OrderRule a d h f) (B : OrderRule b e h g)
    (kill : ∀ (x : 𝓞 F) v, JointMark a b d e h f g x v → v = 0)
    {m : ℕ} (bound : minkowskiNormBound F < (m:ℝ) + 1)
    (small : Represents (K := F) (fun J => Paired (F := F) a b d e h f g J 0) m)
    {I : I₀} {x y : T ℤ} (hx : Generated (F := F) I a d h x)
    (hy : Generated (F := F) I b e h y) : f x + g y = 0 :=
  transferWith A B (jointPrincipal A B kill) bound small hx hy

theorem Mark.size {x : 𝓞 F} {v : ZMod 3} (H : OrderRule a d h f)
    (w : Mark a d h f x v) : Nat.Coprime (Algebra.norm ℤ x).natAbs h.natAbs := by
  obtain ⟨z,hz,cop,_⟩ := w
  rw [← absNorm_span_singleton,← absNorm_relNorm (𝓞 K),relNorm_singleton,hz,
    absNorm_span_singleton,H.norm]
  exact Int.isCoprime_iff_nat_coprime.mp cop

variable {s t u : K}

theorem scalarMark (B : CubicBasis K F s t u) (H : OrderRule a d h f)
    {r : ℕ} (cop : IsCoprime (r:ℤ) h) : Mark a d h f (r:𝓞 F) 0 := by
  have pow : IsCoprime (((r:ℤ)^3)^3) h := cop.pow_left.pow_left
  refine ⟨emb ((r:ℤ)^3),?_,by simpa [N,emb] using pow,H.rules.scalar _ pow⟩
  apply IsFractionRing.injective (𝓞 K) K
  rw [Algebra.algebraMap_intNorm (K:=K) (L:=F),map_natCast]
  have rank : Module.finrank K F = 3 := by
    rw [Module.finrank_eq_card_basis B.basis,Fintype.card_fin]
  rw [← map_natCast (algebraMap K F) r, Algebra.norm_algebraMap,rank]
  simp [evaluate,emb]

def Precise (a : 𝓞 K) (f : T ℤ → ZMod 3) (q : ℕ) :=
  ∀ z, (q:𝓞 K) ∣ evaluate a z - 1 → f z = 0

theorem Precise.last {q : ℕ} (P : Precise a f q)
    (B : CubicBasis K F s t u) (odd : Odd q)
    (z : 𝓞 F) (v : ZMod 3) (w : Mark a d h f (1+z*(q:𝓞 F)) v) : v = 0 := by
  obtain ⟨r,rfl⟩ := odd
  obtain ⟨l,hl,_,rfl⟩ := w
  apply P
  rw [← hl,mul_comm z]
  have e := B.precision (r:ℤ) 1 z
  push_cast at e ⊢
  simpa only [map_one] using e

/-- A finite family of norm pairs suffices, even if the two individual
characters are nonzero. The precision and the prime are independent inputs. -/
theorem cancelJoint {s' t' u' : L} {p q n : ℕ}
    (A : OrderRule a d p f) (B : OrderRule b e p g)
    (U : CubicBasis K F s t u) (V : CubicBasis L F s' t' u')
    (π : 𝓞 F) (hp : p.Prime) (odd : Odd q)
    (index : absNorm (span {π,(q:𝓞 F)}) = p)
    (hn : 0 < n) (nil : (q:𝓞 F) ∣ π^n)
    (precA : Precise a f q) (precB : Precise b g q)
    (steps : ∀ k : ℕ, 0 < k → k < n → JointMark a b d e p f g (1+π^k) 0)
    (x : 𝓞 F) (v : ZMod 3) (mk : JointMark a b d e p f g x v) : v = 0 := by
  refine annihilate hp π q (dvd_of_eq index) hn nil (JointMark a b d e p f g)
    (jointProduct A B) ?_ ?_ ?_ steps x v mk
  · rintro y hy _ ⟨_,_,u,_,_⟩
    have c := Mark.size A u
    rw [Int.natAbs_natCast] at c
    have dv : p ∣ (Algebra.norm ℤ y).natAbs := by
      rw [← index,← absNorm_span_singleton]
      exact absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem _).mpr hy)
    exact (hp.coprime_iff_not_dvd.mp c.symm) dv
  · intro j pos lt
    have cop : IsCoprime (j:ℤ) (p:ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos lt)).symm
    exact ⟨_,_,scalarMark U A cop,scalarMark V B cop,add_zero _⟩
  · rintro z _ ⟨_,_,u,w,rfl⟩
    rw [precA.last U odd z _ u,precB.last V odd z _ w,add_zero]

end Adynatos.Pure
