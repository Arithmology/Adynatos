import Forced
namespace Adynatos.Forced
set_option maxHeartbeats 3200000

theorem primePowerMap {n p : ℕ} (hp : p.Prime) (big : 2<p) (cop : n.Coprime (p-1)) :
    PowerMap n p := by
  have t := Nat.totient_pos.mpr (show 0<p-1 by omega)
  have h := Nat.ModEq.pow_totient cop
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt (by omega : 1<p-1)] at h
  refine primeMap (e:=n^((p-1).totient-1)) (s:=n^(p-1).totient/(p-1)) hp ?_
  rw [←pow_succ',Nat.sub_add_cancel t,mul_comm _ (p-1)]
  simpa only [h] using (Nat.mod_add_div (n^(p-1).totient) (p-1)).symm

/-- Some prime factor is outside the identity residue whenever the product is. -/
theorem outside {n : ℕ} (a : ℕ) (pos : 0<a) (ne : ¬ a ≡ 1 [MOD n]) :
    ∃ p : ℕ, p.Prime ∧ p∣a ∧ ¬ p ≡ 1 [MOD n] := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases ha : a.Prime
    · exact ⟨a,ha,dvd_refl _,ne⟩
    have big : 2≤a := by
      by_contra! h
      exact ne (by rw [show a=1 by omega])
    obtain ⟨b,⟨c,eq⟩,hb,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt big).mp ha
    have pc : 0<c := by
      by_contra! h
      simp [show c=0 by omega] at eq
      omega
    by_cases same : b ≡ 1 [MOD n]
    · have lc : c<a := by nlinarith
      have diff : ¬ c ≡ 1 [MOD n] := fun h =>
        ne (by simpa only [eq,one_mul] using same.mul h)
      obtain ⟨p,hp,d,no⟩ := ih c lc pc diff
      exact ⟨p,hp,dvd_trans d ⟨b,eq.trans (Nat.mul_comm _ _)⟩,no⟩
    obtain ⟨p,hp,d,no⟩ := ih b lt (by omega) same
    exact ⟨p,hp,dvd_trans d ⟨c,eq⟩,no⟩

/-- All divisors of the cofactor lie in one residue class. Every divisor
    built from primes outside that class goes entirely to the linear factor. -/
def Allocation (n : ℕ) (L Q : ℤ) :=
  (∀ d : ℕ, d ∣ Q.natAbs → d ≡ 1 [MOD n]) ∧
  ∀ t : ℕ, (t:ℤ) ∣ L*Q → (∀ p : ℕ, p.Prime → p∣t → ¬ p ≡ 1 [MOD n]) →
    (t:ℤ) ∣ L

theorem allocate {n : ℕ} {u v Q : ℤ} (prime : n.Prime) (odd : Odd n)
    (cop : (u+v).natAbs.Coprime Q.natAbs) (ne : Q≠0)
    (eq : u^n+v^n=(u+v)*Q) : Allocation n (u+v) Q := by
  have supported (p : ℕ) (hp : p.Prime) (dvd : p∣Q.natAbs) : p ≡ 1 [MOD n] := by
    by_contra diff
    have map : PowerMap n p := by
      by_cases small : p=2
      · subst p
        exact primeMap (e:=1) (s:=n-1) (by decide) (by have := prime.pos; omega)
      exact primePowerMap hp (lt_of_le_of_ne hp.two_le (Ne.symm small))
        (prime.coprime_iff_not_dvd.mpr fun h =>
          diff ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr h).symm)
    have h : (-v)^n ≡ u^n [ZMOD (p:ℤ)] := by
      rw [Int.modEq_iff_dvd,odd.neg_pow,sub_neg_eq_add,eq]
      exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr dvd) _
    have dl := (map.cancel _ _ h).dvd
    rw [sub_neg_eq_add,Int.natCast_dvd] at dl
    exact hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd dl dvd)
  constructor
  · intro d div
    by_contra bad
    obtain ⟨p,hp,dv,diff⟩ := outside d (Nat.pos_of_dvd_of_pos div (Int.natAbs_pos.mpr ne)) bad
    exact diff (supported p hp (dvd_trans dv div))
  intro t div excluded
  have right : t.Coprime Q.natAbs := by
    apply Nat.coprime_of_dvd'
    intro p hp dt dq
    exact (excluded p hp dt (supported p hp dq)).elim
  rw [Int.natCast_dvd,Int.natAbs_mul] at div
  exact Int.natCast_dvd.mpr (right.dvd_of_dvd_mul_right div)

end Adynatos.Forced
