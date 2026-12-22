import Mathlib.NumberTheory.NumberField.ClassNumber

/-! A finite criterion for predicates on the full integer ring.
The uniformizing element need not generate a prime ideal. -/
namespace Adynatos.LocalFiltration
open NumberField Ideal

variable {R : Type*} [CommRing R] {π q : R} {n : ℕ}

private theorem correct (k : ℕ) (hk : 0 < k) (x a b : R)
    (hx : x = 1 + a * π^k + b*q) (m : ℕ) :
    ∃ c d : R, x * (1 + π^k)^m =
      1 + (a + m) * π^k + c * π^(k+1) + d*q := by
  induction m with
  | zero => exact ⟨0,b,by simp [hx]⟩
  | succ m ih =>
    obtain ⟨c,d,h⟩ := ih
    obtain ⟨r, hr⟩ := dvd_pow_self π hk.ne'
    refine ⟨c*(1+π^k) + (a+m)*r, d*(1+π^k), ?_⟩
    rw [pow_succ _ m, ← mul_assoc, h, Nat.cast_succ, pow_succ, hr]
    ring

/-- Successive corrections by principal units, working backwards from
the desired precision. No division in the coefficient ring is needed. -/
theorem lift (P : R → Prop) (hn : 0 < n) (nil : q ∣ π^n)
    (digits : ∀ a : R, ∃ m : ℕ, a + m ∈ span {π,q})
    (last : ∀ z, P (1 + z*q))
    (step : ∀ k : ℕ, 0 < k → k < n → ∀ x, P (x * (1 + π^k)) → P x)
    (x : R) (hx : x - 1 ∈ span {π,q}) : P x := by
  have aux (k : ℕ) (h : k ≤ n) : 0 < k → ∀ x : R, x - 1 ∈ span {π^k,q} → P x := by
    induction h using Nat.decreasingInduction with
    | self =>
      intro _ y h
      obtain ⟨a,b,e⟩ := mem_span_pair.mp h
      obtain ⟨r,hr⟩ := nil
      convert last (a*r+b) using 1
      rw [hr] at e
      linear_combination -e
    | of_succ k lt ih =>
      intro pos y h
      obtain ⟨a,b,e⟩ := mem_span_pair.mp h
      obtain ⟨m,hm⟩ := digits a
      obtain ⟨u,v,uv⟩ := mem_span_pair.mp hm
      obtain ⟨c,d,eq⟩ := correct k pos y a b (by linear_combination -e : y = 1+a*π^k+b*q) m
      have back (j : ℕ) : P (y*(1+π^k)^j) → P y := by
        induction j with
        | zero => simp
        | succ j rec =>
          rw [pow_succ, ← mul_assoc]
          exact fun t => rec (step k pos lt _ t)
      apply back m
      apply ih (by omega)
      refine mem_span_pair.mpr ⟨c+u,d+v*π^k,?_⟩
      rw [eq,← uv,pow_succ]
      ring
  exact aux 1 hn (by decide) x (by simpa using hx)

variable {F : Type*} [Field F] [NumberField F]

/-- An index dividing a prime gives access to all digits. A trivial
quotient needs only the zero case. -/
theorem cover {p : ℕ} (hp : Nat.Prime p) (π q : 𝓞 F)
    (bound : absNorm (span {π,q}) ∣ p) (hn : 0 < n) (nil : q ∣ π^n)
    (P : 𝓞 F → Prop)
    (bad : ∀ x, x ∈ span {π,q} → P x)
    (scale : ∀ d : ℕ, 0 < d → d < p → ∀ x, P (x * d) → P x)
    (last : ∀ z, P (1 + z*q))
    (step : ∀ k : ℕ, 0 < k → k < n → ∀ x, P (x * (1 + π^k)) → P x)
    (x : 𝓞 F) : P x := by
  let I := span {π,q}
  by_cases hx : x ∈ I
  · exact bad x hx
  have size : Nat.card (𝓞 F ⧸ I) = p := by
    rw [← absNorm_eq_natCard]
    exact ((Nat.dvd_prime hp).mp bound).resolve_left (fun h => hx
      (by rw [absNorm_eq_one_iff.mp (show absNorm I = 1 from h)]; trivial))
  have : Finite (𝓞 F ⧸ I) := (Nat.card_pos_iff.mp (size.symm ▸ hp.pos)).2
  let _ := Fintype.ofFinite (𝓞 F ⧸ I)
  rw [Nat.card_eq_fintype_card] at size
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let e := (ZMod.ringEquivOfPrime _ hp size).symm
  let f := e.toRingHom.comp (Ideal.Quotient.mk I)
  have ker (y : 𝓞 F) : f y = 0 ↔ y ∈ I := by
    change e _ = 0 ↔ _
    rw [← e.map_zero, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have digits (a : 𝓞 F) : ∃ m : ℕ, a + m ∈ I := by
    exact ⟨(-f a).val, (ker _).mp (by rw [map_add,map_natCast,ZMod.natCast_zmod_val,add_neg_cancel])⟩
  have fx := mt (ker x).mp hx
  have pos : 0 < ((f x)⁻¹).val := by
    exact Nat.pos_of_ne_zero (fun h => inv_ne_zero fx (by
      simpa [h] using (ZMod.natCast_zmod_val (f x)⁻¹).symm))
  apply scale _ pos (ZMod.val_lt _)
  apply lift P hn nil digits last step
  apply (ker _).mp
  rw [map_sub,map_mul,map_natCast,ZMod.natCast_zmod_val,mul_inv_cancel₀ fx,map_one,sub_self]

theorem indexBound (π : 𝓞 F) (q : ℕ) :
    absNorm (span {π,(q:𝓞 F)}) ∣
    Nat.gcd (Algebra.norm ℤ π).natAbs (q^Module.finrank ℤ (𝓞 F)) := by
  rw [← absNorm_span_singleton,← absNorm_span_natCast (S:=𝓞 F)]
  apply Nat.dvd_gcd <;> apply absNorm_dvd_absNorm_of_le <;>
    apply span_mono <;> simp

theorem indexExact {p q : ℕ} (π : 𝓞 F) (hp : p.Prime) (hq : p ∣ q)
    (div : p ∣ (Algebra.norm ℤ π).natAbs)
    (bound : Nat.gcd (Algebra.norm ℤ π).natAbs (q^Module.finrank ℤ (𝓞 F)) ∣ p) :
    absNorm (span {π,(q:𝓞 F)}) = p := by
  obtain ⟨P,hP,under,dvd⟩ := exists_isMaximal_dvd_of_dvd_absNorm' hp (span {π})
    (by rw [absNorm_span_singleton]; exact div)
  have mem : (p:𝓞 F) ∈ P := by
    have e : (p:ℤ) ∈ P.under ℤ := by rw [under]; exact mem_span_singleton_self _
    change algebraMap ℤ (𝓞 F) (p:ℤ) ∈ P at e
    simpa using e
  have le : span {π,(q:𝓞 F)} ≤ P := by
    rw [span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    refine ⟨(span_singleton_le_iff_mem P).mp (Ideal.dvd_iff_le.mp dvd),?_⟩
    obtain ⟨k,rfl⟩ := hq
    rw [Nat.cast_mul]
    exact P.mul_mem_right _ mem
  exact ((Nat.dvd_prime hp).mp ((indexBound π q).trans bound)).resolve_left
    (fun h => hP.ne_top (top_unique ((absNorm_eq_one_iff.mp h) ▸ le)))

/-- A relation may record a character only on elements prime to a conductor.
Neither totality nor uniqueness away from the listed residues is needed. -/
theorem annihilate {p : ℕ} (hp : Nat.Prime p) (π q : 𝓞 F)
    (bound : absNorm (span {π,q}) ∣ p) (hn : 0 < n) (nil : q ∣ π^n)
    {G : Type*} [AddZeroClass G] (C : 𝓞 F → G → Prop)
    (mul : ∀ x y v w, C x v → C y w → C (x*y) (v+w))
    (bad : ∀ x, x ∈ span {π,q} → ∀ v, ¬C x v)
    (scale : ∀ d : ℕ, 0 < d → d < p → C d 0)
    (last : ∀ z v, C (1 + z*q) v → v = 0)
    (step : ∀ k : ℕ, 0 < k → k < n → C (1 + π^k) 0)
    (x : 𝓞 F) : ∀ v, C x v → v = 0 := by
  refine cover hp π q bound hn nil (fun x => ∀ v, C x v → v = 0)
    (fun x h v hv => (bad x h v hv).elim) ?_ ?_ ?_ x
  · intro d pos lt y H v hv
    simpa using H _ (mul _ _ _ _ hv (scale d pos lt))
  · exact last
  · intro k pos lt y H v hv
    simpa using H _ (mul _ _ _ _ hv (step k pos lt))

end Adynatos.LocalFiltration
