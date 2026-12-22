import JointProjection
import CubicIndex

namespace Adynatos.Pure
open NumberField LocalNorm Module

variable {K : Type*} [Field K] [NumberField K]
structure FullBasis (a : 𝓞 K) (d : ℤ) where
  basis : CubicBasis ℚ K 0 0 d
  root : (a:K) = basis.basis 1
  index : IndexTest 0 0 d

variable {d h : ℤ} {a : 𝓞 K} (A : FullBasis a d)
namespace FullBasis

include A
theorem cube : a^3 = d := by
  apply RingOfIntegers.ext
  simp only [map_pow,map_intCast]
  change (a:K)^3 = d
  rw [A.root,A.basis.rel]
  simp

theorem vec (x : T ℤ) :
    A.basis.vec x.a x.b x.c = (evaluate a x:K) := by
  simp [CubicBasis.vec,A.basis.one,A.basis.square,Algebra.smul_def,evaluate,A.root]

theorem norm (x : T ℤ) : Algebra.norm ℤ (evaluate a x) = N d x := by
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int,← A.vec,A.basis.norm_vec]
  simp [N,form]
  ring

theorem onto (x : 𝓞 K) : ∃ z, evaluate a z = x := by
  have int : IsIntegral ℤ (A.basis.basis 1) := by rw [← A.root];exact a.property
  obtain ⟨i,j,k,h⟩ := integralCoordinates A.basis int A.index x
  exact ⟨⟨i,j,k⟩,RingOfIntegers.ext ((A.vec _).symm.trans h)⟩

theorem inj : Function.Injective (evaluate a) := by
  intro x y he
  have e := (A.vec x).trans ((congrArg (fun z : 𝓞 K => (z:K)) he).trans (A.vec y).symm)
  have coord (i : Fin 3) := congrArg (fun z => A.basis.basis.repr z i) e
  ext
  · simpa [CubicBasis.vec,Basis.repr_self] using coord 0
  · simpa [CubicBasis.vec,Basis.repr_self] using coord 1
  · simpa [CubicBasis.vec,Basis.repr_self] using coord 2

theorem rule {f : T ℤ → ZMod 3} (rules : Rules d h f) : OrderRule a d h f :=
  ⟨A.cube,rules,A.norm,fun _ => A.onto _⟩

theorem precision {f : T ℤ → ZMod 3} {q : ℕ}
    (test : ∀ z, red q z = emb 1 → f z = 0) : Precise a f q := by
  rintro z ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := A.onto x
  have eq : z = ⟨1+q*y.a,q*y.b,q*y.c⟩ := by
    apply A.inj
    rw [sub_eq_iff_eq_add.mp hx]
    simp only [evaluate]
    push_cast
    ring
  apply test
  rw [eq]
  ext <;> simp [red,emb]

end FullBasis
end Adynatos.Pure
