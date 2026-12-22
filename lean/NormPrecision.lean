import NormBasis
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.NumberTheory.NumberField.Basic

/-! Interpolate before restricting to integral inputs. The power basis
over the fraction field need not be an integral basis. -/
namespace Adynatos.LocalNorm
open NumberField Module
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {s t u : K}

private lemma coordinates (B : CubicBasis K F s t u) (x : F) :
    ∃ a b c, B.vec a b c = x := by
  have e := B.basis.sum_repr x
  rw [Fin.sum_univ_three] at e
  exact ⟨B.basis.repr x 0,B.basis.repr x 1,B.basis.repr x 2,e⟩

private lemma combine (B : CubicBasis K F s t u) (a b c d e f q : K) :
    B.vec a b c + algebraMap K F q * B.vec d e f = B.vec (a+q*d) (b+q*e) (c+q*f) := by
  simp only [CubicBasis.vec,Algebra.smul_def,map_mul,map_add]
  ring

set_option maxHeartbeats 1500000 in
theorem CubicBasis.interpolate (B : CubicBasis K F s t u) (r : K) (x y : F) :
    let q := 2*r+1
    let M := Algebra.norm K (S:=F)
    M (x + algebraMap K F q * y) - M x =
      q * ((r+1)*M (x+y) + r*M (x-y) - q*M x + (q^2-1)*M y) := by
  obtain ⟨a,b,c,rfl⟩ := coordinates B x
  obtain ⟨d,e,f,rfl⟩ := coordinates B y
  have plus := combine B a b c d e f 1
  have minus := combine B a b c d e f (-1)
  simp only [map_one,one_mul,map_neg,neg_mul,← sub_eq_add_neg] at plus minus
  dsimp only
  rw [combine, plus, minus]
  simp only [B.norm_vec, form]
  ring

variable [NumberField K] [NumberField F]

theorem CubicBasis.precision (B : CubicBasis K F s t u) (r : ℤ)
    (x y : 𝓞 F) :
    ((2*r+1:ℤ):𝓞 K) ∣ Algebra.intNorm (𝓞 K) (𝓞 F) (x + ((2*r+1:ℤ):𝓞 F)*y)
      - Algebra.intNorm (𝓞 K) (𝓞 F) x := by
  let M := Algebra.intNorm (𝓞 K) (𝓞 F)
  let q := (2*r+1:ℤ)
  refine ⟨((r:𝓞 K)+1)*M (x+y) + r*M (x-y) - q*M x + ((q:𝓞 K)^2-1)*M y,?_⟩
  apply IsFractionRing.injective (𝓞 K) K
  dsimp only [M,q]
  simp only [map_sub,map_mul,map_pow,map_one,map_add,map_intCast,
    Algebra.algebraMap_intNorm (K:=K) (L:=F)]
  simpa only [map_add,map_mul,map_one,map_ofNat,map_intCast,Int.cast_add,Int.cast_mul,
    Int.cast_ofNat,Int.cast_one] using B.interpolate (r:K) (x:F) (y:F)

end Adynatos.LocalNorm
