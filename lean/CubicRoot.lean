import ResidueMap
import CubicIndex

namespace Adynatos.LocalNorm
open NumberField Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

noncomputable def CubicBasis.power {s t u : K} (B : CubicBasis K L s t u) : PowerBasis K L where
  gen := B.basis 1
  dim := 3
  basis := B.basis
  basis_eq_pow i := by fin_cases i <;> simp [B.one,B.square]

theorem purePolynomial {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra R K] [IsFractionRing R K] [Algebra R L] [IsScalarTower R K L]
    (d : R) (B : CubicBasis K L 0 0 (algebraMap R K d))
    (hint : IsIntegral R B.power.gen) :
    minpoly R B.power.gen = X^3-C d := by
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions K L hint,Algebra.algebraMap_self_apply,
    Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]
  symm
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic B.power.isIntegral_gen)
    (monic_X_pow_sub_C _ (by decide)) (minpoly.dvd K _ ?_) ?_
  · simp only [map_sub,map_pow,aeval_X,aeval_C]
    exact sub_eq_zero.mpr (by simpa [CubicBasis.power] using B.rel)
  · rw [natDegree_X_pow_sub_C,B.power.natDegree_minpoly]
    exact le_rfl

variable {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
variable [Algebra R K] [IsFractionRing R K] [Algebra.IsSeparable K L]
variable [Algebra R L] [IsScalarTower R K L] [Algebra R (𝓞 L)] [IsScalarTower R (𝓞 L) L]
variable [Module.IsTorsionFree R L]

/-- At every prime away from 3d a chosen cube root lifts over a given
residue map of the base. The base need not be unramified. -/
theorem liftCube {p : ℕ} [Fact p.Prime] (d : ℤ)
    (B : CubicBasis K L 0 0 (d:K)) (x : 𝓞 L) (hx : (x:L) = B.basis 1)
    (f : R →+* ZMod p) (r : ZMod p) (hr : r^3 = d)
    (good : (3:ZMod p) ≠ 0) (nz : (d:ZMod p) ≠ 0) :
    ∃ φ : 𝓞 L →+* ZMod p, (∀ a, φ (algebraMap R (𝓞 L) a) = f a) ∧ φ x = r := by
  refine liftRoot (fun y : 𝓞 L => y.property.tower_top) B.power x hx f r ?_ (-27*(d:R)^2) ?_ ?_
  · let D : CubicBasis K L 0 0 (algebraMap R K (d:R)) :=
      ⟨B.basis,B.one,B.square,by simpa using B.rel⟩
    have H : IsIntegral R D.power.gen := by
      change IsIntegral R (B.basis 1)
      rw [← hx]
      exact x.property.tower_top
    change eval₂ f r (minpoly R D.power.gen) = 0
    rw [purePolynomial _ D H]
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_intCast,hr,sub_self]
  · change _ = Algebra.discr K B.basis
    rw [B.discriminant]
    simp [delta,map_ofNat]
  · simp only [map_mul,map_neg,map_ofNat,map_pow,map_intCast]
    have eq : (27:ZMod p) = (3:ZMod p)^3 := by norm_num
    rw [eq]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ good)) (pow_ne_zero _ nz)

section Pair
variable {M : Type*} [Field M] [NumberField K] [Algebra M L]

/-- Lift two compatible roots into a single prime. The two generators
in the base fields are related by multiplication inside the common field. -/
theorem commonRoot {p : ℕ} [Fact p.Prime] {d m : ℤ}
    (A : CubicBasis ℚ K 0 0 d) (B : CubicBasis K L 0 0 m)
    (a : 𝓞 K) (ha : (a:K) = A.basis 1) (c : 𝓞 L) (hc : (c:L) = B.basis 1)
    (b : 𝓞 M) (hb : algebraMap (𝓞 M) (𝓞 L) b = algebraMap (𝓞 K) (𝓞 L) a * c)
    {t s : ZMod p} (ht : t^3 = d) (hs : s^3 = ((d*m:ℤ):ZMod p))
    (good : (3:ZMod p) ≠ 0) (nd : (d:ZMod p) ≠ 0) (nm : (m:ZMod p) ≠ 0) :
    ∃ φ : 𝓞 L →+* ZMod p, φ (algebraMap (𝓞 K) (𝓞 L) a) = t ∧
      φ (algebraMap (𝓞 M) (𝓞 L) b) = s := by
  obtain ⟨f,_,fa⟩ := liftCube d A a ha (Int.castRingHom (ZMod p)) t ht good nd
  have nz : t ≠ 0 := by intro h; rw [h,zero_pow (by decide : 3 ≠ 0)] at ht;exact nd ht.symm
  have hr : (s/t)^3 = m := by
    rw [div_pow,hs,ht,Int.cast_mul,mul_div_cancel_left₀ _ nd]
  obtain ⟨φ,agree,hc'⟩ := liftCube m B c hc f _ hr good nm
  refine ⟨φ,(agree a).trans fa,?_⟩
  rw [hb,map_mul,agree,fa,hc',mul_div_cancel₀ _ nz]

end Pair
end Adynatos.LocalNorm
