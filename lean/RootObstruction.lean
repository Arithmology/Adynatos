import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Adynatos.RootObstruction
set_option maxHeartbeats 2400000

/-- A single input is impossible as soon as any divisor gives a negative symbol. -/
theorem test {x f r d : ℤ} (sq : x^2=f) (h : d ∣ f-r) :
    jacobiSym r d.natAbs ≠ -1 := by
  have same : r ≡ x^2 [ZMOD (d.natAbs:ℤ)] := Int.modEq_iff_dvd.mpr (by simpa [sq] using h)
  rw [jacobiSym.mod_left' same.eq,jacobiSym.pow_left]
  have := sq_nonneg (jacobiSym x d.natAbs)
  omega

/-- Lift a single obstructing residue class to arbitrary positive odd
    moduli in a full arithmetic progression. -/
theorem lift {x f r d s : ℤ} (sq : x^2=f) (h : d ∣ f-r) (pos : 0<d)
    (odd : d % 2 = 1) (res : d % (4*|r|)=s)
    (bad : jacobiSym r s.natAbs = -1) : False := by
  have two : d.natAbs % 2 = 1 := by omega
  have mod : d.natAbs % (4*r.natAbs)=s.natAbs := by
    have e : (↑(d.natAbs % (4*r.natAbs)) : ℤ)=s := by
      push_cast
      simpa only [Int.natCast_natAbs,abs_of_pos pos] using res
    exact (by rw [←e,Int.natAbs_natCast])
  apply test sq h
  rw [jacobiSym.mod_right r (Nat.odd_iff.mpr two),mod,bad]

/-- A factor with negative symbol exists even when the input is composite. -/
private theorem factor {q w : ℕ} (hw : 0<w) (neg : jacobiSym w q = -1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ w ∧ jacobiSym p q = -1 := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    obtain ⟨p,hp,pw⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by rintro rfl; simp at neg)
    obtain ⟨v,rfl⟩ := pw
    rw [Nat.cast_mul,jacobiSym.mul_left] at neg
    by_cases h : jacobiSym p q = -1
    · exact ⟨p,hp,dvd_mul_right _ _,h⟩
    have vp : 0<v := Nat.pos_of_mul_pos_left hw
    have nv : jacobiSym v q = -1 := by
      rcases jacobiSym.trichotomy p q with l|l|l
      · rw [l,zero_mul] at neg; omega
      · rwa [l,one_mul] at neg
      · contradiction
    obtain ⟨r,hr,rv,nr⟩ := ih v (by nlinarith [hp.one_lt]) vp nv
    exact ⟨r,hr,dvd_mul_of_dvd_right rv _,nr⟩

/-- Reciprocity forces a prime common to the two coordinates of a norm.
    No coprimality assumption is needed on the original solution. -/
theorem common {q : ℕ} {u v w : ℤ} (four : q%4=1)
    (sign : jacobiSym (-1) q=1) (two : jacobiSym 2 q=1)
    (bad : jacobiSym w q= -1) (div : w ∣ u^2-(q:ℤ)*v^2) :
    ∃ p : ℕ, p.Prime ∧ (p:ℤ) ∣ w ∧ (p:ℤ) ∣ u ∧ (p:ℤ) ∣ v := by
  have nz : w≠0 := by
    rintro rfl
    exact test (x:=0) (f:=0) (r:=0) (d:=q) (by ring) (by simp) (by simpa using bad)
  have hn : jacobiSym w.natAbs q = -1 := by
    rw [Int.natCast_natAbs]
    rcases abs_choice w with e|e
    · rwa [e]
    rw [e,←neg_one_mul,jacobiSym.mul_left,sign,one_mul,bad]
  obtain ⟨p,hp,pw,h⟩ := factor (Int.natAbs_pos.mpr nz) hn
  have ne : p≠2 := by rintro rfl; norm_num at h; omega
  have flip := jacobiSym.quadratic_reciprocity_one_mod_four four (hp.odd_of_ne_two ne)
  have dp := Int.natCast_dvd.mpr pw
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨p,hp,dp,jacobiSym.prime_dvd_of_eq_neg_one (flip.trans h) (dp.trans div)⟩

/-- A nonzero class of w must have negative symbol. The alternate branch
    gives a common prime directly, including when w is zero. -/
theorem shared {q : ℕ} {x z w c b : ℤ} (hq : q.Prime) (four : q%4=1)
    (sign : jacobiSym (-1) q=1) (two : jacobiSym 2 q=1)
    (root : (q:ℤ) ∣ b^2-c) (bad : jacobiSym b q= -1)
    (eq : x^4-(q:ℤ)*z^4=c*w^2) :
    ∃ p : ℕ, p.Prime ∧ (p:ℤ) ∣ x ∧ (p:ℤ) ∣ z := by
  have pq := Nat.prime_iff_prime_int.mp hq
  by_cases qw : (q:ℤ) ∣ w
  · have qx : (q:ℤ) ∣ x := by
      apply pq.dvd_of_dvd_pow (n:=4)
      rw [show x^4=(q:ℤ)*z^4+c*w^2 by linear_combination eq]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_pow qw (by decide)) _)
    obtain ⟨i,rfl⟩ := qx
    obtain ⟨j,rfl⟩ := qw
    refine ⟨q,hq,dvd_mul_right _ _,pq.dvd_of_dvd_pow (n:=4) ?_⟩
    refine ⟨(q:ℤ)^2*i^4-c*j^2,?_⟩
    apply mul_left_cancel₀ pq.ne_zero
    linear_combination -eq
  have prod : (q:ℤ) ∣ (x^2-b*w)*(x^2+b*w) := by
    obtain ⟨k,hk⟩ := root
    refine ⟨z^4-k*w^2,?_⟩
    linear_combination eq-w^2*hk
  have same : jacobiSym (x^2) q= -1*jacobiSym w q := by
    rcases pq.dvd_or_dvd prod with left|right
    · have h : b*w ≡ x^2 [ZMOD (q:ℤ)] := Int.modEq_iff_dvd.mpr left
      rw [←jacobiSym.mod_left' h.eq,jacobiSym.mul_left,bad]
    · have h : (-1)*b*w ≡ x^2 [ZMOD (q:ℤ)] := Int.modEq_iff_dvd.mpr (by simpa using right)
      rw [←jacobiSym.mod_left' h.eq,jacobiSym.mul_left,jacobiSym.mul_left,sign,bad,one_mul]
  have zero : jacobiSym w q≠0 := by
    let _ : NeZero q := ⟨hq.ne_zero⟩
    rw [ne_eq,jacobiSym.eq_zero_iff_not_coprime,Int.gcd_eq_natAbs,Int.natAbs_natCast,not_not]
    exact (hq.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr qw)).symm
  have neg : jacobiSym w q= -1 := by
    rw [jacobiSym.pow_left] at same
    have := sq_nonneg (jacobiSym x q)
    rcases jacobiSym.trichotomy w q with h|h|h <;> omega
  have div : w ∣ (x^2)^2-(q:ℤ)*(z^2)^2 := ⟨c*w,by linear_combination eq⟩
  obtain ⟨p,hp,_,hx,hz⟩ := common four sign two neg div
  have pr := Nat.prime_iff_prime_int.mp hp
  exact ⟨p,hp,pr.dvd_of_dvd_pow hx,pr.dvd_of_dvd_pow hz⟩

private theorem strip {p : ℕ} {c w : ℤ} (hp : p.Prime) (sf : Squarefree c.natAbs)
    (div : (p:ℤ)^4 ∣ c*w^2) : (p:ℤ)^2 ∣ w := by
  have pr := Nat.prime_iff_prime_int.mp hp
  have small : ¬(p:ℤ)^2 ∣ c := by
    rw [sq,←Nat.cast_mul,Int.natCast_dvd]
    exact Nat.squarefree_iff_prime_squarefree.mp sf p hp
  have step {u : ℤ} (e : (p:ℤ)^2 ∣ c*u^2) : (p:ℤ) ∣ u := by
    by_contra no
    apply small
    rw [mul_comm] at e
    exact pr.pow_dvd_of_dvd_mul_left 2 (mt pr.dvd_of_dvd_pow no) e
  obtain ⟨u,rfl⟩ := step ((pow_dvd_pow (p:ℤ) (by decide : 2≤4)).trans div)
  have next : (p:ℤ)^2 ∣ c*u^2 := by
    apply Int.dvd_of_mul_dvd_mul_left (pow_ne_zero 2 pr.ne_zero)
    rw [show (p:ℤ)^2*(p:ℤ)^2=(p:ℤ)^4 by ring,
        show (p:ℤ)^2*(c*u^2)=c*((p:ℤ)*u)^2 by ring]
    exact div
  rw [sq]
  exact mul_dvd_mul_left _ (step next)

/-- Descent on all three values of a quartic norm. The values may themselves
    be polynomials, with no primitivity or sign restriction. -/
theorem descent {q : ℕ} {c b : ℤ} (hq : q.Prime) (four : q%4=1)
    (sign : jacobiSym (-1) q=1) (two : jacobiSym 2 q=1)
    (root : (q:ℤ) ∣ b^2-c) (bad : jacobiSym b q= -1) (sf : Squarefree c.natAbs)
    (x z w : ℤ) (eq : x^4-(q:ℤ)*z^4=c*w^2) : x=0 ∧ z=0 ∧ w=0 := by
  induction hn : x.natAbs+z.natAbs+w.natAbs using Nat.strong_induction_on generalizing x z w with
  | ind n ih =>
    obtain ⟨p,hp,⟨a,rfl⟩,⟨d,rfl⟩⟩ := shared hq four sign two root bad eq
    have div : (p:ℤ)^4 ∣ c*w^2 := ⟨a^4-(q:ℤ)*d^4,by linear_combination -eq⟩
    obtain ⟨u,rfl⟩ := strip hp sf div
    have smaller : a^4-(q:ℤ)*d^4=c*u^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 4 (Nat.prime_iff_prime_int.mp hp).ne_zero)
      linear_combination eq
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hn
    by_cases zero : a.natAbs+d.natAbs+u.natAbs=0
    · simp at zero
      simp [zero]
    have lt : a.natAbs+d.natAbs+u.natAbs<n := by
      have up : p≤p^2 := by nlinarith [hp.one_lt]
      nlinarith only [hn,Nat.mul_le_mul_right u.natAbs up,
        Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero zero)]
    obtain ⟨rfl,rfl,rfl⟩ := ih _ lt a d u smaller rfl
    simp

end Adynatos.RootObstruction
