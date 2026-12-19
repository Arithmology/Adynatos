import Allocation
namespace Adynatos
set_option maxHeartbeats 2400000

theorem amgmThree {a b c : ℤ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    27*(a*b*c)≤(a+b+c)^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (a-b)) hc,
    mul_nonneg (sq_nonneg (a+b-2*c)) (show 0≤4*(a+b)+c by omega)]

/-- Turn any signed triple outside the nonnegative range into a positive
    additive factorization. The sign of the sum determines the orientation. -/
theorem signedFactors {N L a b c : ℤ} (hl : 0<L) (gap : L^3 < 27*N)
    (sum : a+b+c=L) (prod : a*b*c=N) :
    ∃ x y z : ℤ, 0<x ∧ 0<y ∧ z=x+y+L ∧ x*y*z=N := by
  have pos : 0<N := by
    have := show 0<L^3 by positivity
    omega
  have step (i j k : ℤ) (hk : 0<k) (e : i+j+k=L) (p : i*j*k=N) :
      ∃ x y z : ℤ, 0<x ∧ 0<y ∧ z=x+y+L ∧ x*y*z=N := by
    have ij : 0<i*j := pos_of_mul_pos_left (by rw [p]; exact pos) hk.le
    have hi : i<0 := by
      by_contra! h
      have hj := pos_of_mul_pos_right ij h
      have m := amgmThree h hj.le hk.le
      rw [p,e] at m
      omega
    have hj : j<0 := by
      by_contra! h
      have := mul_nonpos_of_nonpos_of_nonneg hi.le h
      omega
    exact ⟨-i,-j,k,by omega,by omega,by omega,by linear_combination p⟩
  by_cases h : 0<c
  · exact step a b c h sum prod
  by_cases g : 0<b
  · exact step a c b g (by omega) (by linear_combination prod)
  exact step b c a (by omega) (by omega) (by linear_combination prod)

theorem excludeTotal {k S M : ℤ} {p H : ℕ} (size : 0<S ∧ (2*S)^3 < 27*((p:ℤ)*M))
    (fact : S^3-k=3*((p:ℤ)*M)) (prime : Nat.Prime p)
    (test : noAssignment (2*S) p M H=true) :
    ∀ x y z : ℤ, x^3+y^3+z^3=k → x+y+z≠S := by
  intro x y z eq total
  have sum : (x+y)+(y+z)+(z+x)=2*S := by omega
  have prod : (x+y)*(y+z)*(z+x)=(p:ℤ)*M := by
    apply Int.eq_of_mul_eq_mul_left (by decide : (3:ℤ)≠0)
    rw [←total] at fact
    linear_combination fact-eq
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := signedFactors (by have := size.1; omega) size.2 sum prod
  exact noAssignment_sound test (primeAssigned ha hb (by have := size.1;omega) hc prime he)

theorem smallPrime {p : ℕ} (size : 2≤p)
    (test : every (p.sqrt+1) (fun d => decide (d<2 ∨ p%d≠0))=true) : Nat.Prime p := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨size,?_⟩
  intro d hd hu dv
  have r := atIndex test (i:=d) (by omega)
  rw [decide_eq_true_eq] at r
  exact (r.resolve_left (by omega)) (Nat.dvd_iff_mod_eq_zero.mp dv)

end Adynatos
