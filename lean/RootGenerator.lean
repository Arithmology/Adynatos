import PrimeTransfer

namespace Adynatos.Pure
open NumberField Ideal LocalNorm
variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime] {d : ℤ}

/-- Every eligible element has a multiple in the given order with identical norm.
The multiplier need not be fixed in advance. -/
def Adjusts (a : 𝓞 K) (d : ℤ) (p : ℕ) :=
  ∀ x : 𝓞 K, (Algebra.norm ℤ x).natAbs = p →
    ∃ z, x ∣ evaluate a z ∧ N d z = Algebra.norm ℤ x

theorem generatorsOfPrincipal (B : CubicBasis ℚ K 0 0 (d:ℚ))
    (a : 𝓞 K) (ha : (a:K) = B.basis 1)
    (principal : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → I.IsPrincipal)
    (adjust : Adjusts a d p) (good : (3:ZMod p) ≠ 0) (nz : (d:ZMod p) ≠ 0) :
    RootGenerators d p := by
  intro t ht
  obtain ⟨f,_,fa⟩ := liftCube d B a ha (Int.castRingHom (ZMod p)) t ht good nz
  have n := (degreeOne f).2
  have nn : RingHom.ker f ≠ ⊥ := by
    intro e
    rw [e,absNorm_bot] at n
    exact (Fact.out : p.Prime).ne_zero n.symm
  obtain ⟨x,hx⟩ := (principal _ nn).principal
  rw [hx,absNorm_span_singleton] at n
  obtain ⟨z,dv,hz⟩ := adjust x n
  have mem : evaluate a z ∈ RingHom.ker f := by rw [hx,mem_span_singleton];exact dv
  have van : ev (red p z) t = 0 := by
    rw [RingHom.mem_ker] at mem
    simp only [evaluate,map_add,map_intCast,map_mul,map_pow,fa] at mem
    simp only [ev,red]
    linear_combination mem
  rw [← hz] at n
  rcases Int.natAbs_eq_iff.mp n with e|e
  · exact ⟨z,e,van⟩
  · refine ⟨sc (-1) z,by rw [normSc,e];ring,?_⟩
    simp only [ev,red,sc] at van ⊢
    push_cast
    linear_combination -van

end Adynatos.Pure
