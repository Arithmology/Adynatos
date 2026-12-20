import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Adynatos.DivisorRange

/-- Look for the only possible nonnegative square root in a quadratic cofactor. -/
def rejects (a b c N d : ℕ) : Bool :=
  if N%d == 0 then
    let t := Nat.sqrt ((a*(N/d)-b*d*d)/c)
    decide (a*N ≠ d*(b*d*d+c*(t*t)))
  else true

def below (a b c m N : ℕ) : ℕ → Bool
| 0 => true
| i+1 => rejects a b c N (N%m+m*i) && below a b c m N i

theorem member {a b c m N i h : ℕ} (lt : i<h) (test : below a b c m N h=true) :
    rejects a b c N (N%m+m*i)=true := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [below,Bool.and_eq_true] at test
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|small
    · exact test.1
    exact ih small test.2

/-- The asserted bound must cover every possible divisor in the specified residue class. -/
def check (a b c m N h : ℕ) :=
  decide (0<N ∧ a*N < b*(h*m)^3) && below a b c m N h

theorem excluded {a b c m N d w h : ℕ} (pc : 0<c) (pm : 0<m)
    (test : check a b c m N h=true) (dv : d∣N) (res : d%m=N%m)
    (eq : a*N=d*(b*d*d+c*(w*w))) : False := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨pos,cap⟩,rows⟩ := test
  have small : d/m<h := by
    apply (Nat.div_lt_iff_lt_mul pm).mpr
    by_contra! big
    have le := Nat.mul_le_mul_left b (Nat.pow_le_pow_left big 3)
    rw [eq] at cap
    exact cap.not_ge (le.trans (by nlinarith [Nat.zero_le (d*(c*(w*w)))]))
  have reject := member small rows
  rw [←res,Nat.mod_add_div,rejects,Nat.mod_eq_zero_of_dvd dv] at reject
  have pd := Nat.pos_of_dvd_of_pos dv pos
  have div : a*(N/d)=b*d*d+c*(w*w) := by
    apply Nat.eq_of_mul_eq_mul_left pd
    rw [←eq,mul_left_comm,Nat.mul_div_cancel' dv]
  rw [div,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ pc,Nat.sqrt_eq] at reject
  simp [eq] at reject

end Adynatos.DivisorRange
