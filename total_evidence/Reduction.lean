import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Sqrt

/- An integral binary quadratic form and its two cubic covariants. -/
namespace Adynatos
set_option maxHeartbeats 2000000

def Q (a u w s t : ℤ) := u*s^2 + a*w*s*t + a*u^2*t^2
def F (a u w s t : ℤ) := -s^3 + 3*a*u*s*t^2 + a^2*w*t^3
def W (a u w s t : ℤ) := w*s^3 + 6*u^2*s^2*t + 3*a*w*u*s*t^2 +
    (a^2*w^2-2*a*u^3)*t^3
def R (a u w s t x y : ℤ) := 2*u*s*x+a*w*(s*y+t*x)+2*a*u^2*t*y

variable {a b u w : ℤ}

theorem covariant (h : a*w^2+b=4*u^3) (s t : ℤ) :
    a*(W a u w s t)^2+b*(F a u w s t)^2=4*(Q a u w s t)^3 := by
  rw [show b = 4*u^3 - a*w^2 by omega]
  unfold Q F W
  ring

theorem detId (h : a*w^2+b=4*u^3) (s t x y : ℤ) :
    4*Q a u w s t*Q a u w x y - (R a u w s t x y)^2 =
      a*b*(s*y-t*x)^2 := by
  rw [show b = 4*u^3 - a*w^2 by omega]
  unfold Q R
  ring

theorem posQ (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (h : a*w^2+b=4*u^3)
    {s t : ℤ} (hn : s ≠ 0 ∨ t ≠ 0) : 0 < Q a u w s t := by
  by_cases ht : t = 0
  · have hs : s ≠ 0 := hn.resolve_right (not_not.mpr ht)
    simp only [Q,ht,mul_zero,zero_pow,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
    exact mul_pos hu (sq_pos_of_ne_zero hs)
  have he : 4*u*Q a u w s t = (2*u*s+a*w*t)^2 + a*b*t^2 := by
    rw [show b = 4*u^3 - a*w^2 by omega]
    unfold Q
    ring
  have hp := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero ht)
  have hq : 0 < 4*u*Q a u w s t := by rw [he]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) hp
  exact pos_of_mul_pos_right hq (by positivity)

theorem minimum (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (h : a*w^2+b=4*u^3) :
    ∃ s t : ℤ, 0 < Q a u w s t ∧ 3*(Q a u w s t)^2 ≤ a*b ∧
      ∃ x y : ℤ, s*y-t*x=1 := by
  classical
  let pred (n : ℕ) := ∃ s t : ℤ, (s ≠ 0 ∨ t ≠ 0) ∧ Q a u w s t = ↑n
  have hex : ∃ n, pred n := by
    refine ⟨u.toNat, 1, 0, Or.inl one_ne_zero, ?_⟩
    simp [Q,Int.toNat_of_nonneg hu.le]
  obtain ⟨s,t,hn,hv⟩ := Nat.find_spec hex
  have hp := posQ ha hb hu h hn
  have least (x y : ℤ) (nz : x ≠ 0 ∨ y ≠ 0) : Q a u w s t ≤ Q a u w x y := by
    have ne := posQ ha hb hu h nz
    have hi := Nat.find_min' hex (m := (Q a u w x y).toNat)
      ⟨x,y,nz,(Int.toNat_of_nonneg ne.le).symm⟩
    omega
  have gcd1 : (↑(Int.gcd s t) : ℤ) = 1 := by
    have gp : (0 : ℤ) < Int.gcd s t := by
      have g0 : Int.gcd s t ≠ 0 := by
        intro e
        obtain ⟨r,l⟩ := Int.gcd_eq_zero_iff.mp e
        exact hn.elim (fun v => v r) (fun v => v l)
      omega
    obtain ⟨i,hi⟩ := Int.gcd_dvd_left s t
    obtain ⟨j,hj⟩ := Int.gcd_dvd_right s t
    have scale : Q a u w s t = (↑(Int.gcd s t) : ℤ)^2 * Q a u w i j := by
      rw [congrArg₂ (Q a u w) hi hj]
      unfold Q
      ring
    have nz : i ≠ 0 ∨ j ≠ 0 := by
      by_contra! h0
      rw [h0.1, h0.2] at scale
      simp [Q] at scale
      unfold Q at hp
      omega
    have bound := least i j nz
    by_contra h2
    have g2 : 2 ≤ (↑(Int.gcd s t) : ℤ) := by omega
    have hh : 1 < (↑(Int.gcd s t) : ℤ)^2 := by nlinarith
    have hlt := mul_lt_mul_of_pos_right hh (show 0 < Q a u w i j by omega)
    rw [one_mul, ← scale] at hlt
    omega
  let x := -Int.gcdB s t
  let y := Int.gcdA s t
  have det : s*y-t*x=1 := by
    dsimp [x,y]
    rw [mul_neg,sub_neg_eq_add,← Int.gcd_eq_gcd_ab,gcd1]
  refine ⟨s,t,hp,?_,x,y,det⟩
  let p := Q a u w s t
  let r := R a u w s t x y
  let j := (r+p)/(2*p)
  let X := x-j*s
  let Y := y-j*t
  have det' : s*Y-t*X=1 := by dsimp [X,Y]; linear_combination det
  have lower := least X Y (by
    by_contra! hn'
    simp [hn'.1,hn'.2] at det')
  have rr : R a u w s t X Y = r-2*p*j := by
    dsimp only [r,p,X,Y]
    unfold Q R
    ring
  have hl : -p ≤ R a u w s t X Y ∧ R a u w s t X Y ≤ p := by
    have pp : 0 < 2*p := by change 0 < 2 * Q a u w s t; omega
    have h1 := Int.emod_add_mul_ediv (r+p) (2*p)
    have h2 := Int.emod_lt_of_pos (r+p) pp
    have h3 := Int.emod_nonneg (r+p) pp.ne'
    rw [rr]
    unfold j
    omega
  have hd := detId h s t X Y
  rw [det',one_pow,mul_one] at hd
  change -Q a u w s t ≤ _ ∧ _ ≤ Q a u w s t at hl
  nlinarith only [hd, mul_nonneg hp.le (sub_nonneg.mpr lower),
    mul_nonneg (sub_nonneg.mpr hl.2) (show 0 ≤ Q a u w s t + R a u w s t X Y by omega)]

end Adynatos
