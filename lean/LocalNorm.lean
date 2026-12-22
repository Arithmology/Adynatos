import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.Tactic.Ring

/-! Local cancellation in a cubic norm form. The denominator need not be
coprime to the distinguished prime and the coefficients need not be primitive. -/
namespace Adynatos.LocalNorm

variable {R : Type*} [CommRing R]

/-- Norm of a + bT + cT² for T³ = sT² - tT + u. -/
def form (s t u a b c : R) : R :=
  a^3 + (s*b + (s^2-2*t)*c)*a^2 +
    (t*b^2 + (s*t-3*u)*b*c + (t^2-2*s*u)*c^2)*a +
    u*b^3 + u*s*b^2*c + u*t*b*c^2 + u^2*c^3

variable {π s t u a b c d n : R}

lemma digit (π s t u a b c : R) :
    π ∣ form (π*s) (π*t) (π*u) a b c - a^3 := by
  refine ⟨(s*b + (π*s^2-2*t)*c)*a^2 +
    (t*b^2 + (π*s*t-3*u)*b*c + π*(t^2-2*s*u)*c^2)*a +
    u*b^3 + π*u*s*b^2*c + π*u*t*b*c^2 + π*u^2*c^3, ?_⟩
  unfold form
  ring

lemma first (h : π ∣ form (π*s) (π*t) (π*u) a b c) (hp : Prime π) : π ∣ a :=
  hp.dvd_of_dvd_pow ((dvd_sub_right h).mp (digit _ _ _ _ _ _ _))

variable [IsDomain R]

/-- Eisenstein gives three distinct orders modulo the ramification index. -/
theorem cancelStep (hp : Prime π) (hu : ¬π ∣ u)
    (h : π^3 ∣ form (π*s) (π*t) (π*u) a b c) : π ∣ a ∧ π ∣ b ∧ π ∣ c := by
  have ha := first (dvd_trans (dvd_pow_self π (by decide : 3 ≠ 0)) h) hp
  obtain ⟨a, rfl⟩ := ha
  have hb : π ∣ b := by
    have h2 := dvd_trans (pow_dvd_pow π (by decide : 2 ≤ 3)) h
    have he : π^2 ∣ π * (u*b^3) := by
      apply (dvd_sub_right h2).mp
      refine ⟨π*a^3 + π*(s*b + (π*s^2-2*t)*c)*a^2 +
        (t*b^2 + (π*s*t-3*u)*b*c + π*(t^2-2*s*u)*c^2)*a +
        u*s*b^2*c + u*t*b*c^2 + u^2*c^3, ?_⟩
      unfold form
      ring
    rw [sq, mul_dvd_mul_iff_left hp.ne_zero] at he
    exact hp.dvd_of_dvd_pow ((hp.dvd_or_dvd he).resolve_left hu)
  obtain ⟨b, rfl⟩ := hb
  have hc : π^3 ∣ π^2 * (u^2*c^3) := by
    apply (dvd_sub_right h).mp
    refine ⟨a^3 + (π*s*b + (π*s^2-2*t)*c)*a^2 +
      (π*t*b^2 + (π*s*t-3*u)*b*c + (t^2-2*s*u)*c^2)*a +
      π*u*b^3 + π*u*s*b^2*c + u*t*b*c^2, ?_⟩
    unfold form
    ring
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at hc
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _,
    hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hc).resolve_left (fun H => hu (hp.dvd_of_dvd_pow H)))⟩

variable [WfDvdMonoid R]

theorem cancel (hp : Prime π) (hu : ¬π ∣ u) (hd : d ≠ 0)
    (eq : form (π*s) (π*t) (π*u) a b c = d^3*n) :
    ∃ a b c d : R, ¬π ∣ d ∧ form (π*s) (π*t) (π*u) a b c = d^3*n := by
  induction d using (wellFounded_dvdNotUnit (α := R)).induction generalizing a b c with
  | h d ih =>
    by_cases h : π ∣ d
    · obtain ⟨d, rfl⟩ := h
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩ :=
        cancelStep hp hu (eq.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_mul_right π d) 3) n :
          π^3 ∣ form (π*s) (π*t) (π*u) a b c)
      have hd' := right_ne_zero_of_mul hd
      refine ih d ⟨hd', π, hp.not_isUnit, mul_comm π d⟩ hd' (a := a) (b := b) (c := c) ?_
      apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne_zero)
      convert eq using 1 <;> first | (unfold form; ring) | ring
    · exact ⟨a, b, c, d, h, eq⟩

/-- For an Eisenstein generator the first digit of the relative norm is a cube.
On a totally ramified wild branch the next digit can also be forced to vanish. -/
def Shadow (π n : R) (k : ℕ) : Prop :=
  ∃ a d : R, ¬π ∣ d ∧ π^k ∣ d^3*n - a^3

theorem tame (hp : Prime π) (hu : ¬π ∣ u) (hd : d ≠ 0)
    (eq : form (π*s) (π*t) (π*u) a b c = d^3*n) : Shadow π n 1 := by
  obtain ⟨x, y, z, w, hw, he⟩ := cancel hp hu hd eq
  refine ⟨x, w, hw, ?_⟩
  rw [← he, pow_one]
  exact digit _ _ _ _ _ _ _

theorem wild (hp : Prime π) (hu : ¬π ∣ u) (hd : d ≠ 0)
    (eq : form (π*s) (π*t) (π*u) a b c = d^3*n)
    (hn : ¬π ∣ n) (three : π ∣ (3:R)) (ht : π ∣ t) (hs : π ∣ s+u)
    (res : ∀ x : R, π ∣ x^3-x) : Shadow π n 2 := by
  obtain ⟨a, b, c, d, h, he⟩ := cancel hp hu hd eq
  have ha : ¬π ∣ a := by
    intro bad
    have H : π ∣ d^3*n := by
      rw [← he]
      exact (dvd_sub_left (dvd_pow bad (by decide : 3 ≠ 0))).mp (digit _ _ _ _ _ _ _)
    exact (hp.dvd_or_dvd H).elim (fun k => h (hp.dvd_of_dvd_pow k)) hn
  have sq : π ∣ a^2-1 := by
    have e : π ∣ a*(a^2-1) := by convert res a using 1; ring
    exact (hp.dvd_or_dvd e).resolve_left ha
  obtain ⟨m, hm⟩ := three
  obtain ⟨l, hl⟩ := hs
  obtain ⟨k, hk⟩ := ht
  obtain ⟨i, hi⟩ := sq
  obtain ⟨j, hj⟩ := res b
  refine ⟨a, d, h, ?_⟩
  rw [← he]
  refine ⟨(l*b + (s^2-2*k)*c)*a^2 +
    (k*b^2 + (s*t-m*u)*b*c + (t^2-2*s*u)*c^2)*a +
    u*(j-i*b) + u*s*b^2*c + u*t*b*c^2 + u^2*c^3, ?_⟩
  unfold form
  linear_combination
    -π*u*b*c*a*hm + π*b*a^2*hl + π*(b^2*a-2*c*a^2)*hk -
      π*u*b*hi + π*u*hj

end Adynatos.LocalNorm
