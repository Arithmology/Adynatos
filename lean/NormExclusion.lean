import NormResidue

/-! Direct certificates for cubic norm forms with an arbitrary nonzero denominator. -/
namespace Adynatos.LocalNorm
open Ideal

variable {p s t u n : ℤ}

private lemma size (p : ℤ) : absNorm (span {p}) = p.natAbs := by
  simp [absNorm_span_singleton]

theorem excludeFirst {m : ℕ} (hp : Prime p) (hu : ¬p ∣ u) (hn : ¬p ∣ n)
    (card : p.natAbs = 3*m+1) (bad : ¬p ∣ n^m-1) (a b c d : ℤ) (hd : d ≠ 0)
    (eq : form (p*s) (p*t) (p*u) a b c = d^3*n) : False := by
  apply bad
  have H := tame hp hu hd eq
  simpa only [pow_one] using power hp (by decide : 1 ≠ 0) hn (m := m)
    (fun _ nz => by rw [pow_one]; exact unitPower hp ((size p).trans card) nz) H

theorem excludeSecond (hu : ¬3 ∣ u) (hn : ¬3 ∣ n) (ht : 3 ∣ t) (hs : 3 ∣ s+u)
    (bad : ¬(3:ℤ)^2 ∣ n^2-1) (a b c d : ℤ) (hd : d ≠ 0)
    (eq : form (3*s) (3*t) (3*u) a b c = d^3*n) : False := by
  have hp : Prime (3:ℤ) := Int.prime_three
  have sz : absNorm (span {(3:ℤ)}) = 3 := size 3
  have H := wild hp hu hd eq hn (dvd_refl _) ht hs (fun a => by
    simpa [sz] using powResidue hp a)
  apply bad
  apply power hp (by decide : 2 ≠ 0) hn _ H
  intro x hx
  have h := liftPower (dvd_refl (3:ℤ)) (unitPower (m := 2) hp sz hx)
  rw [← pow_mul] at h
  exact h

end Adynatos.LocalNorm
