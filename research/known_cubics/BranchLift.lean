import LocalForms

namespace Adynatos.LocalForms

/-- A rational point off the denominator and a one-variable lift at its
prime divisors permit arbitrary precision in the other two coordinates.
All three coordinates can be prescribed to exceed a common threshold. -/
theorem branch {F : ℤ → ℤ → ℤ → ℤ} {r : ℕ} (resp : Respects F)
    (hom : Homogeneous F r) {k x y z a b : ℤ} {d : ℕ} (hd : 0 < d)
    (point : F x y z = k * (d:ℤ)^r)
    (localAt : ∀ n : ℕ, ∃ t : ℤ, F t a b ≡ k [ZMOD (d:ℤ)^n])
    (m : ℕ) (hm : 0 < m) (h : ℕ) (L : ℤ) :
    ∃ t u v : ℤ, L < t ∧ L < u ∧ L < v ∧
      u ≡ a [ZMOD (d:ℤ)^h] ∧ v ≡ b [ZMOD (d:ℤ)^h] ∧ F t u v ≡ k [ZMOD (m:ℤ)] := by
  obtain ⟨i,j,n,eq,co,_,dv⟩ := partition d m hm
  let w := d^(n+h)
  have cop : i.Coprime w := co.pow_right _
  have pos : 0 < i*w := Nat.mul_pos (by rw [eq] at hm; exact Nat.pos_of_mul_pos_right hm)
    (pow_pos hd _)
  have big : m ∣ i*w := by
    rw [eq]
    exact Nat.mul_dvd_mul_left _ (dvd_trans dv (pow_dvd_pow _ (Nat.le_add_right n h)))
  have div : (d:ℤ)^h ∣ (w:ℤ) := by
    unfold w
    rw [Nat.cast_pow]
    exact pow_dvd_pow _ (Nat.le_add_left _ _)
  obtain ⟨t₁,u₁,v₁,away⟩ := scale hom co point
  obtain ⟨t₂,near⟩ := localAt (n+h)
  rw [← Nat.cast_pow] at near
  obtain ⟨t,ht,et,ft⟩ := combine cop pos t₁ t₂ L
  obtain ⟨u,hu,eu,fu⟩ := combine cop pos u₁ a L
  obtain ⟨v,hv,ev,fv⟩ := combine cop pos v₁ b L
  refine ⟨t,u,v,ht,hu,hv,fu.of_dvd div,fv.of_dvd div,?_⟩
  apply Int.ModEq.of_dvd (Int.ofNat_dvd.mpr big)
  rw [Nat.cast_mul]
  exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using cop)).mp
    ⟨(resp et eu ev).trans away,(resp ft fu fv).trans near⟩

end Adynatos.LocalForms
