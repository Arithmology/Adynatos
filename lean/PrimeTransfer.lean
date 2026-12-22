import OrderProjection
import CubicRoot

namespace Adynatos.Pure
open NumberField Ideal LocalNorm ClassCoverage
open scoped nonZeroDivisors

variable {K L F : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F] [Algebra K F] [Algebra L F]
variable {p : ℕ} [Fact p.Prime] {d m h : ℤ} {a : 𝓞 K} {b : 𝓞 L}
variable {f g : T ℤ → ZMod 3}

/-- An independent single-field obligation. There is no character condition. -/
def RootGenerators (d : ℤ) (p : ℕ) :=
  ∀ t : ZMod p, t^3 = d → ∃ w : T ℤ, N d w = p ∧ ev (red p w) t = 0

def kernelIdeal (φ : 𝓞 F →+* ZMod p) : (Ideal (𝓞 F))⁰ :=
  ⟨RingHom.ker φ,mem_nonZeroDivisors_of_ne_zero (by
    intro e
    have H := (degreeOne φ).2
    rw [e,map_zero] at H
    exact (Fact.out : p.Prime).ne_zero H.symm)⟩

theorem atRoot (A : OrderRule a d h f)
    (φ : 𝓞 F →+* ZMod p) {t : ZMod p} (ha : φ (algebraMap (𝓞 K) (𝓞 F) a) = t)
    {w : T ℤ} (nw : N d w = p) (ew : ev (red p w) t = 0) (cop : IsCoprime (p:ℤ) h) :
    Generated (F := F) (kernelIdeal φ) a d h w := by
  refine ⟨nw.symm ▸ cop, normKernelGenerator φ (evaluate a w) ?_ ?_⟩
  · rw [A.norm,nw,Int.natAbs_natCast]
  · simp only [evaluate,map_add,map_mul,map_pow,map_intCast,ha]
    simp only [ev,red] at ew
    linear_combination ew

/-- Two single-field generators give a pair of projections of one ideal.
Use a separate argument for primes dividing 3dm. -/
theorem compatibleOfGenerators (A : ProjectionRule F a d h f)
    (B : ProjectionRule F b (d*m) h g) (U : CubicBasis ℚ K 0 0 d)
    (V : CubicBasis K F 0 0 m) (ha : (a:K) = U.basis 1)
    (c : 𝓞 F) (hc : (c:F) = V.basis 1)
    (hb : algebraMap (𝓞 L) (𝓞 F) b = algebraMap (𝓞 K) (𝓞 F) a * c)
    {n : ℕ} (size : minkowskiNormBound F < (n:ℝ)+1)
    (table : Represents (K := F) (fun J => Paired (F := F) a b d (d*m) h f g J 0) n)
    (good : (3:ZMod p) ≠ 0) (nd : (d:ZMod p) ≠ 0) (nm : (m:ZMod p) ≠ 0)
    (cop : IsCoprime (p:ℤ) h)
    (first : RootGenerators d p) (second : RootGenerators (d*m) p) :
    Compatible d (d*m) f g p := by
  intro t ht
  obtain ⟨w,nw,ew⟩ := first t ht
  refine ⟨w,nw,ew,?_⟩
  intro s hs
  obtain ⟨v,nv,ev⟩ := second s hs
  obtain ⟨φ,fa,fb⟩ := commonRoot U V a ha c hc b hb ht hs good nd nm
  exact ⟨v,nv,ev,projectionTransfer A B size table (atRoot A.toOrderRule φ fa nw ew cop)
    (atRoot B.toOrderRule φ fb nv ev cop)⟩

end Adynatos.Pure
