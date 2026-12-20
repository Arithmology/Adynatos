import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Adynatos.Forced
set_option maxHeartbeats 3200000

/-- The two directions are used separately. Only injectivity is needed
    for an exclusion. Surjectivity supplies test families. -/
structure PowerMap (n r : ℕ) : Prop where
  cancel : ∀ a b : ℤ, a^n ≡ b^n [ZMOD r] → a ≡ b [ZMOD r]
  root : ∀ k : ℕ, ∃ w : ℕ, w^n ≡ k [MOD r]

theorem primeMap {n p e s : ℕ} (hp : Nat.Prime p) (index : n*e=1+s*(p-1)) :
    PowerMap n p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have inv (x : ZMod p) : (x^n)^e=x := by
    rw [← pow_mul,index]
    by_cases h : x=0
    · rw [h,zero_pow (by omega)]
    rw [pow_add,pow_one,mul_comm s,pow_mul,ZMod.pow_card_sub_one_eq_one h,one_pow,mul_one]
  constructor
  · intro a b eq
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_pow,Int.cast_pow] at eq
    rw [← ZMod.intCast_eq_intCast_iff]
    exact (inv a).symm.trans ((congrArg (· ^ e) eq).trans (inv b))
  intro k
  refine ⟨k^e,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,← pow_mul,mul_comm e,pow_mul]
  exact inv k

theorem join {n r s : ℕ} (cop : r.Coprime s) (a : PowerMap n r) (b : PowerMap n s) :
    PowerMap n (r*s) := by
  constructor
  · intro x y eq
    rw [Nat.cast_mul] at eq
    have left := (a.cancel x y (eq.of_mul_right _)).dvd
    have right := (b.cancel x y (eq.of_mul_left _)).dvd
    exact Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr
      (cop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp left) (Int.natCast_dvd.mp right)))
  intro k
  obtain ⟨u,hu⟩ := a.root k
  obtain ⟨v,hv⟩ := b.root k
  obtain ⟨w,wu,wv⟩ := Nat.chineseRemainder cop u v
  refine ⟨w,?_⟩
  rw [← Int.natCast_modEq_iff,Int.modEq_iff_dvd,Int.natCast_dvd]
  apply cop.mul_dvd_of_dvd_of_dvd
  · exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp
      (Int.natCast_modEq_iff.mpr ((wu.pow n).trans hu)))
  · exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp
      (Int.natCast_modEq_iff.mpr ((wv.pow n).trans hv)))

def Bound (n : ℕ) (c : ℤ) := ∀ x y : ℤ, |x+y|^n ≤ c*|x^n+y^n|

/-- The caller supplies a polynomial identity and a nonnegativity proof. -/
theorem bound {m : ℕ} {c : ℤ} (hc : 0<c) (f : ℤ → ℤ → ℤ)
    (pos : ∀ x y, 0≤f x y)
    (id : ∀ x y : ℤ, c*(x^(2*m+1)+y^(2*m+1))=(x+y)*((x+y)^(2*m)+f x y)) :
    Bound (2*m+1) c := by
  intro x y
  have sq : |x+y|^(2*m)=(x+y)^(2*m) := by rw [pow_mul,sq_abs,pow_mul]
  rw [pow_succ,sq,mul_comm,← abs_of_pos hc,← abs_mul,id,abs_mul]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (pos x y)).trans (le_abs_self _))
    (abs_nonneg _)

/-- A forced divisor consumes at least this much of the available size. -/
theorem size {n r : ℕ} {x y N c : ℤ} (odd : Odd n) (map : PowerMap n r)
    (bd : Bound n c) (eq : x^n+y^n=N) (nz : N≠0) (dv : (r:ℤ) ∣ N) :
    (r:ℤ) ∣ x+y ∧ (r:ℤ)^n ≤ c*|N| := by
  have div : (r:ℤ) ∣ x+y := by
    have h : (-y)^n ≡ x^n [ZMOD r] := by
      rw [Int.modEq_iff_dvd,odd.neg_pow,sub_neg_eq_add,eq]
      exact dv
    simpa using (map.cancel _ _ h).dvd
  have pos : 0< |x+y| := abs_pos.mpr (by
    intro h
    apply nz
    rw [←eq,show x= -y by omega,odd.neg_pow,neg_add_cancel])
  refine ⟨div,?_⟩
  rw [←eq]
  exact (pow_le_pow_left₀ (by positivity) (Int.le_of_dvd pos (by simpa using div)) n).trans
    (bd x y)

end Adynatos.Forced
