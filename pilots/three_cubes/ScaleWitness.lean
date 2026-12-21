import LocalForms

namespace Adynatos.ScaleWitness
open Adynatos.LocalForms

private theorem carry {u : ℕ} {a b : ℤ} (h : u.Coprime b.natAbs)
    (same : a ≡ b [ZMOD (u:ℤ)]) : u.Coprime a.natAbs := by
  apply Nat.coprime_of_dvd'
  intro p _ pu pa
  have hb : (p:ℤ) ∣ b := by
    have d := dvd_trans (Int.natCast_dvd_natCast.mpr pu) (Int.modEq_iff_dvd.mp same)
    simpa using Int.dvd_add d (Int.natCast_dvd.mpr pa)
  exact h.gcd_eq_one ▸ Nat.dvd_gcd pu (Int.natCast_dvd.mp hb)

/-- For a function respecting congruences, two coprime values suffice.
The chosen input can be arbitrarily large. -/
theorem parameter (D : ℤ → ℤ)
    (resp : ∀ {m t s : ℤ}, t ≡ s [ZMOD m] → D t ≡ D s [ZMOD m])
    (pair : (D 0).natAbs.Coprime (D 1).natAbs)
    (M : ℕ) (hm : 0 < M) (L : ℤ) :
    ∃ t : ℤ, L < t ∧ M.Coprime (D t).natAbs := by
  obtain ⟨u,v,n,mul,ud,_,vd⟩ := partition (D 0).natAbs M hm
  have ve := Nat.Coprime.of_dvd_left vd (pair.pow_left n)
  have uv := (Nat.Coprime.of_dvd_left vd (ud.symm.pow_left n)).symm
  rw [mul] at hm ⊢
  obtain ⟨t,lt,a,b⟩ := combine uv hm 0 1 L
  exact ⟨t,lt,(carry ud (resp a)).mul_left (carry ve (resp b))⟩

private theorem step {x t b L : ℤ} (nz : x ≠ 0) (ht : 0 < t)
    (bound : L+|b| < t) : L < |x*t+b| := by
  have h := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ |x| by rw [←Int.natCast_natAbs]; omega) ht.le
  rw [one_mul] at h
  have z : |x*t| = |x| * t := by rw [←Int.natCast_natAbs, Int.natAbs_mul, Nat.cast_mul, Int.natCast_natAbs,
      Int.natCast_natAbs,abs_of_pos ht]
  rw [←z] at h
  simp only [←Int.natCast_natAbs] at h bound ⊢
  omega

/-- A cubic with nonzero leading term escapes any fixed interval. -/
theorem escape {a b c d t : ℤ} (h : a ≠ 0) (B : ℕ)
    (lt : (B:ℤ)+|b|+|c|+|d| < t) :
    B < (((a*t+b)*t+c)*t+d).natAbs := by
  have b0 := abs_nonneg b
  have c0 := abs_nonneg c
  have d0 := abs_nonneg d
  have pt : 0<t := by omega
  have p := step (b:=b) (L:=0) h pt (by omega)
  rw [←Int.natCast_natAbs] at p
  have q := step (b:=c) (L:=0) (show a*t+b ≠ 0 by omega) pt (by omega)
  rw [←Int.natCast_natAbs] at q
  have r := step (b:=d) (L:=(B:ℤ)) (show (a*t+b)*t+c ≠ 0 by omega) pt (by omega)
  rw [←Int.natCast_natAbs] at r
  omega

/-- A bounded common divisor plus the parameter lemma gives actual coprimality. -/
theorem primitive (D X : ℤ → ℤ)
    (resp : ∀ {m t s : ℤ}, t ≡ s [ZMOD m] → D t ≡ D s [ZMOD m])
    (pair : (D 0).natAbs.Coprime (D 1).natAbs)
    {C : ℤ} (nz : C ≠ 0)
    (bez : ∀ t, ∃ a b : ℤ, a*D t + b*X t = C)
    (M : ℕ) (hm : 0 < M) (L : ℤ) :
    ∃ t : ℤ, L < t ∧ M.Coprime (D t).natAbs ∧ (D t).natAbs.Coprime (X t).natAbs := by
  obtain ⟨t,lt,co⟩ := parameter D resp pair (M*C.natAbs)
    (Nat.mul_pos hm (Int.natAbs_pos.mpr nz)) L
  refine ⟨t,lt,Nat.Coprime.of_dvd_left (dvd_mul_right _ _) co,?_⟩
  apply Nat.coprime_of_dvd'
  intro p _ pd px
  obtain ⟨a,b,h⟩ := bez t
  have pc : (p:ℤ) ∣ C := h ▸ Int.dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr pd) a)
    (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr px) b)
  exact co.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_of_dvd_right (Int.natCast_dvd.mp pc) M) pd

def cubic (a b c d t : ℤ) := ((a*t+b)*t+c)*t+d

/-- The selected quotient has unbounded reduced denominator, avoiding any
fixed finite set of primes. -/
def Arbitrary (D X : ℤ → ℤ) : Prop :=
  ∀ M B : ℕ, 0 < M → ∃ t : ℤ, B < (D t).natAbs ∧ M.Coprime (D t).natAbs ∧
    (D t).natAbs.Coprime (X t).natAbs

theorem large (a b c d C : ℤ) (X : ℤ → ℤ)
    (lead : a ≠ 0) (nz : C ≠ 0)
    (pair : (cubic a b c d 0).natAbs.Coprime (cubic a b c d 1).natAbs)
    (bez : ∀ t, ∃ r s : ℤ, r*cubic a b c d t + s*X t = C) :
    Arbitrary (cubic a b c d) X := by
  intro M B hm
  let D := cubic a b c d
  have resp : ∀ {m t s : ℤ}, t ≡ s [ZMOD m] → D t ≡ D s [ZMOD m] := by
    intro m t s eq
    exact (((((eq.mul_left a).add_right b).mul eq).add_right c).mul eq).add_right d
  obtain ⟨t,lt,co,copr⟩ := primitive D X resp pair nz bez M hm ((B:ℤ)+|b|+|c|+|d|)
  have large : B < (D t).natAbs := escape lead B lt
  exact ⟨t,large,co,copr⟩

end Adynatos.ScaleWitness
