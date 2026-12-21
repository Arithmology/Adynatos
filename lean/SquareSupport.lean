import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Adynatos

/-- A nonnegative integer is a square if it looks square at every
prime power dividing its square. No hypothesis at other primes. -/
theorem squareSupport (n : ℕ)
    (loc : ∀ p : ℕ, p.Prime → p ∣ n → ∀ e : ℕ, p^e ∣ n^2 →
      ∃ y : ℤ, y^2 ≡ (n:ℤ) [ZMOD (p:ℤ)^e]) : ∃ y : ℤ, y^2=n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases zero : n=0
    · exact ⟨0,by simp [zero]⟩
    by_cases one : n=1
    · exact ⟨1,by simp [one]⟩
    obtain ⟨p,hp,pn⟩ := Nat.exists_prime_and_dvd one
    have strip (e : ℕ) (pe : p^(2+e) ∣ n^2) : ∃ y : ℤ, (p:ℤ)^2*y^2 ≡ (n:ℤ) [ZMOD (p:ℤ)^(2+e)] := by
      obtain ⟨z,hz⟩ := loc p hp pn (2+e) pe
      have dz := (hz.of_dvd (dvd_pow_self _ (by omega : 2+e≠0))).dvd_iff.mpr (Int.ofNat_dvd.mpr pn)
      obtain ⟨y,rfl⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow dz
      exact ⟨y,by rw [←mul_pow];exact hz⟩
    obtain ⟨z,hz⟩ := strip 0 (pow_dvd_pow_of_dvd pn 2)
    have dv : p^2 ∣ n := by
      have h := hz.dvd_iff.mp (dvd_mul_right _ _)
      exact_mod_cast h
    obtain ⟨m,hm⟩ := dv
    have lt : m<n := by
      have h := hp.one_lt
      have pm : 0<m := Nat.pos_of_mul_pos_left (by omega : 0<p^2*m)
      rw [hm]
      exact lt_mul_of_one_lt_left pm (by nlinarith)
    have cast : (n:ℤ)=(p:ℤ)^2*m := by exact_mod_cast hm
    have red (q : ℕ) (hq : q.Prime) (qm : q ∣ m) (e : ℕ) (qe : q^e ∣ m^2) :
        ∃ y : ℤ, y^2 ≡ (m:ℤ) [ZMOD (q:ℤ)^e] := by
      obtain ⟨z,hz⟩ := loc q hq (by rw [hm];exact dvd_mul_of_dvd_right qm _) e
        (by rw [hm,mul_pow];exact dvd_mul_of_dvd_right qe _)
      by_cases eq : q=p
      · subst q
        obtain ⟨y,hy⟩ := strip e (by
          rw [hm,mul_pow,pow_add]
          exact mul_dvd_mul (dvd_pow_self _ (by decide : 2≠0)) qe)
        rw [cast,pow_add] at hy
        exact ⟨y,Int.ModEq.mul_left_cancel' (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) hy⟩
      have co := ((Nat.coprime_primes hq hp).mpr eq).pow_left e
      have inv : ((q^e).gcdB p)*(p:ℤ) ≡ 1 [ZMOD (q:ℤ)^e] := by
        have be := Nat.gcd_eq_gcd_ab (q^e) p
        rw [co.gcd_eq_one, Nat.cast_one, Nat.cast_pow] at be
        exact Int.modEq_iff_dvd.mpr ⟨(q^e).gcdA p,by rw [be];ring⟩
      refine ⟨(q^e).gcdB p*z,?_⟩
      rw [cast] at hz
      rw [mul_pow]
      apply (hz.mul_left _).trans
      rw [←mul_assoc,←mul_pow]
      simpa only [one_pow,one_mul] using (inv.pow 2).mul_right (m:ℤ)
    obtain ⟨y,hy⟩ := ih m lt red
    exact ⟨p*y,by rw [mul_pow,hy,cast]⟩

theorem squareOneModulus (n : ℕ) :
    (∃ y : ℤ, y^2=n) ↔ ∃ y : ℤ, y^2 ≡ (n:ℤ) [ZMOD (n:ℤ)^2] := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,by rw [hy]⟩
  rintro ⟨y,hy⟩
  exact squareSupport n fun _ _ _ _ dv => ⟨y,hy.of_dvd (by exact_mod_cast dv)⟩

/-- Recover a pair with the specified sum, including at the prime 2. -/
theorem squareSeedPair {s q w : ℤ} {V : ℕ}
    (sq : 4*q-s^2 ≡ 3*w^2 [ZMOD 4*(3*(V:ℤ))]) :
    ∃ x y : ℤ, x+y=s ∧ x^2-x*y+y^2 ≡ q [ZMOD 3*V] ∧ x^3+y^3 ≡ s*q [ZMOD 3*V] := by
  have parity (a : ℤ) : a^2 ≡ a [ZMOD 2] := by
    have e : a ≡ a%2 [ZMOD 2] := by unfold Int.ModEq; omega
    apply (e.pow 2).trans
    rcases (show a%2=0 ∨ a%2=1 by omega) with h|h <;>
      simpa only [h,zero_pow (by decide : 2≠0),one_pow] using e.symm
  have pe : (2:ℤ) ∣ w-s := by
    have h := (sq.of_dvd (dvd_mul_of_dvd_left (by decide : (2:ℤ) ∣ 4) _)).dvd
    have hs := (parity s).dvd
    have hw := (parity w).dvd
    omega
  obtain ⟨b,hb⟩ := pe
  let a := s+b
  let c := -b
  have sum : a+c=s := by unfold a c;ring
  have eq : a^2-a*c+c^2 ≡ q [ZMOD 3*V] := by
    apply Int.ModEq.mul_left_cancel' (by decide : (4:ℤ)≠0)
    have h := sq.symm.add_right (s^2)
    rw [sub_add_cancel] at h
    convert h using 1
    rw [show w=s+2*b by omega]
    unfold a c
    ring
  have seed : a^3+c^3 ≡ s*q [ZMOD 3*V] := by
    convert eq.mul_left s using 1
    rw [←sum];ring
  exact ⟨a,c,sum,eq,seed⟩

/-- Complete criterion, before any coprimality or size restrictions.
It includes zero residuals and repeated coordinates. -/
theorem binaryCubeObstruction (N : ℤ) :
    (∀ x y : ℤ, x^3+y^3≠N) ↔
    ∀ s q : ℤ, ∀ T : ℕ, N=s*q → 4*q-s^2=3*T →
      ∃ p e : ℕ, p.Prime ∧ p ∣ T ∧ p^e ∣ T^2 ∧
        ∀ w : ℤ, ¬ w^2 ≡ (T:ℤ) [ZMOD (p:ℤ)^e] := by
  constructor
  · intro no s q T fac eq
    by_contra! h
    obtain ⟨y,hy⟩ := squareSupport T fun p hp pt e pe => h p e hp pt pe
    have seed : 4*q-s^2 ≡ 3*y^2 [ZMOD 4*(3*((0:ℕ):ℤ))] := by rw [eq,hy]
    obtain ⟨a,b,_,_,ab⟩ := squareSeedPair seed
    apply no a b
    simpa [fac,Int.modEq_zero_iff] using ab
  intro block x y eq
  have t : (((x-y)^2).natAbs:ℤ)=(x-y)^2 := Int.natAbs_of_nonneg (sq_nonneg _)
  obtain ⟨_,_,_,_,_,no⟩ := block (x+y) (x^2-x*y+y^2) ((x-y)^2).natAbs
    (by rw [←eq];ring) (by rw [t];ring)
  exact no (x-y) (by rw [t])

end Adynatos
