import Exhaustive

namespace Adynatos.Coverage

/-- Each prime power dividing an exact product must be assigned intact. -/
def Whole (L Q : ℤ) := L.natAbs.Coprime Q.natAbs ∧
  ∀ p e : ℕ, Nat.Prime p → (p:ℤ)^e ∣ L*Q → (p:ℤ)^e ∣ L ∨ (p:ℤ)^e ∣ Q

theorem whole {L Q : ℤ} (cop : L.natAbs.Coprime Q.natAbs) : Whole L Q := by
  refine ⟨cop,?_⟩
  intro p e hp dv
  rw [← Int.natCast_pow,Int.natCast_dvd,Int.natAbs_mul] at dv
  rw [← Int.natCast_pow,Int.natCast_dvd,Int.natCast_dvd]
  by_cases left : p∣L.natAbs
  · have right : ¬ p∣Q.natAbs := fun h =>
      hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd left h : p∣1)
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr right).pow_left e).dvd_of_dvd_mul_right dv)
  exact Or.inr (((hp.coprime_iff_not_dvd.mpr left).pow_left e).dvd_of_dvd_mul_left dv)

def NoPrimePower (n : ℤ) := ∀ p e : ℕ, Nat.Prime p → n.natAbs ≠ p^e

theorem noPrimePower {L Q n : ℤ} (h : Whole L Q) (hl : 1 < |L|) (hq : 1 < |Q|)
    (factor : L*Q ∣ n) : NoPrimePower n := by
  intro p e hp eq
  have div : (L*Q).natAbs ∣ p^e := by
    rw [← eq]
    obtain ⟨r,hr⟩ := factor
    exact ⟨r.natAbs,by rw [hr,Int.natAbs_mul]⟩
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp div
  have point : |L*Q|=(p:ℤ)^j := by rw [← Int.natCast_natAbs, hj, Int.natCast_pow]
  have dp : (p:ℤ)^j ∣ L*Q := by rw [← point, abs_dvd]
  rw [abs_mul] at point
  have less {v : ℤ} (big : 1 < |v|) (lt : |v| < |L| * |Q|) (d : (p:ℤ)^j ∣ v) : False := by
    have := Int.le_of_dvd (show 0< |v| by omega) (by simpa using d : (p:ℤ)^j ∣ |v|)
    omega
  rcases h.2 p j hp dp with dl | dq
  · exact less hl (by nlinarith) dl
  · exact less hq (by nlinarith) dq

/-- Substitute u=r*v in the cofactor Q. A pure power remainder with
    coefficient C coprime to the linear factor gives an exhaustive split. -/
theorem separate {u v r L Q C T : ℤ} {n : ℕ}
    (prim : u.natAbs.Coprime v.natAbs) (lin : L=u-r*v)
    (rem : Q=L*T+C*v^n) (cop : L.natAbs.Coprime C.natAbs) : Whole L Q := by
  apply whole
  apply Nat.coprime_of_dvd'
  intro p hp left right
  have aux : (p:ℤ) ∣ C*v^n := by
    rw [show C*v^n=Q-L*T by rw [rem]; ring]
    exact Int.dvd_sub (Int.natCast_dvd.mpr right) (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr left) T)
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_pow] at aux
  rcases hp.dvd_mul.mp aux with hc | hv
  · exact cop.gcd_eq_one ▸ Nat.dvd_gcd left hc
  have dv := hp.dvd_of_dvd_pow hv
  have du : (p:ℤ) ∣ u := by
    rw [show u=L+r*v by omega]
    exact dvd_add (Int.natCast_dvd.mpr left) (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr dv) r)
  exact prim.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp du) dv

theorem reducePair {x y : ℤ} (hx : x≠0) :
    ∃ g u v : ℤ, 0<g ∧ x=g*u ∧ y=g*v ∧ u.natAbs.Coprime v.natAbs := by
  let g : ℤ := x.gcd y
  have pos : 0<g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_left y hx
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left x y
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right x y
  refine ⟨g,u,v,pos,hu,hv,?_⟩
  have bez : u*x.gcdA y+v*x.gcdB y=1 := by
    apply Int.eq_of_mul_eq_mul_left pos.ne'
    change x=g*u at hu
    change y=g*v at hv
    have H : g=x*x.gcdA y+y*x.gcdB y := Int.gcd_eq_gcd_ab x y
    linear_combination -H - x.gcdA y*hu - x.gcdB y*hv
  apply Nat.coprime_of_dvd'
  intro p _ du dv
  have d := dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr du) (x.gcdA y))
    (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr dv) (x.gcdB y))
  rw [bez] at d
  exact_mod_cast d

/-- Test the possible common contents of a homogeneous equation. -/
theorem unitContent {k g : ℤ} {n b : ℕ} (hk : 0<k) (hi : k<((b:ℤ)+2)^n)
    (test : (List.range b).all (fun i => decide (¬ ((i:ℤ)+2)^n ∣ k))=true)
    (hg : 0<g) (div : g^n ∣ k) : g=1 := by
  have low := Int.le_of_dvd hk div
  have small : g<(b:ℤ)+2 := by
    by_contra! h
    exact (hi.trans_le (pow_le_pow_left₀ (by omega) h n)).not_ge low
  by_contra ne
  have row := List.all_eq_true.mp test (g-2).toNat (List.mem_range.mpr (by omega))
  apply of_decide_eq_true row
  rwa [show ((g-2).toNat:ℤ)+2=g by omega]

end Adynatos.Coverage
