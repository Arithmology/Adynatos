import Forced
namespace Adynatos.Forced
set_option maxHeartbeats 3200000

theorem trivialMap (n : ℕ) : PowerMap n 1 := by
  constructor
  · intro a b _
    simp [Int.ModEq]
  · intro k
    exact ⟨0,by simp [Nat.ModEq,Nat.mod_one]⟩

/-- At each possible divisor, check that the target falls below the first
    value or strictly between two consecutive values of the correct parity. -/
def gaps (r N c : ℤ) (f : ℤ → ℤ → ℤ) (rows : List ℕ) :=
  (List.range rows.length).all fun i =>
    let d := r*((i:ℤ)+1)
    let w := d%2+2*((rows[i]?.getD 0):ℤ)
    decide (d∣N → c*|N| < f d (d%2) ∨ (f d w < c*|N| ∧ c*|N| < f d (w+2)))

theorem sweep {n r : ℕ} {c N : ℤ} {rows : List ℕ} {f : ℤ → ℤ → ℤ}
    (odd : Odd n) (map : PowerMap n r) (bd : Bound n c) (pos : 0<r)
    (nz : N≠0) (dv : (r:ℤ) ∣ N) (cap : c*|N| < ((r:ℤ)*(rows.length+1))^n)
    (id : ∀ x y : ℤ, c*|x^n+y^n|=f |x+y| |x-y|)
    (mono : ∀ d i j : ℤ, 0 ≤ d → 0 ≤ i → i ≤ j → f d i ≤ f d j)
    (test : gaps r N c f rows=true) (x y : ℤ) (eq : x^n+y^n=N) : False := by
  have div := (size odd map bd eq nz dv).1
  have dx : x+y ∣ N := by
    have h : (-y) ≡ x [ZMOD x+y] := by simp [Int.modEq_iff_dvd]
    have d := (h.pow n).dvd
    rwa [odd.neg_pow,sub_neg_eq_add,eq] at d
  let d := |x+y|
  have pd : 0<d := abs_pos.mpr (by intro h; rw [h,zero_dvd_iff] at dx; contradiction)
  obtain ⟨a,ha⟩ := (show (r:ℤ) ∣ d by simpa [d] using div)
  have pa : 0<a := pos_of_mul_pos_right (ha ▸ pd) (by positivity)
  have hi : a≤rows.length := by
    by_contra! h
    have low := mul_le_mul_of_nonneg_left (show (rows.length:ℤ)+1≤a by omega) (show (0:ℤ)≤r by positivity)
    rw [←ha] at low
    have le := bd x y
    rw [eq] at le
    exact cap.not_ge ((pow_le_pow_left₀ (by positivity) low n).trans le)
  have row := List.all_eq_true.mp test (a-1).toNat (List.mem_range.mpr (by omega))
  let w := d%2+2*((rows[(a-1).toNat]?.getD 0):ℤ)
  have cases : c*|N| < f d (d%2) ∨ (f d w < c*|N| ∧ c*|N| < f d (w+2)) := by
    simp only [show ((a-1).toNat:ℤ)+1=a by omega,←ha] at row
    exact of_decide_eq_true row (by simpa [d] using dx)
  have par : |x-y|%2=d%2 := by
    unfold d
    rcases abs_choice (x-y) with h|h <;> rcases abs_choice (x+y) with g|g <;> omega
  have nonneg := abs_nonneg (x-y)
  have pw : 0≤w := by unfold w; omega
  have ew : w%2=d%2 := by unfold w; omega
  have value : f d |x-y|=c*|N| := by rw [←eq]; exact (id x y).symm
  rcases cases with first | ⟨lo,up⟩
  · exact first.not_ge ((mono d _ |x-y| pd.le (by omega) (by omega)).trans_eq value)
  rcases (show |x-y|≤w ∨ w+2≤|x-y| by omega) with small|large
  · exact lo.not_ge (value.symm.trans_le (mono d _ w pd.le nonneg small))
  · exact up.not_ge ((mono d _ |x-y| pd.le (by omega) large).trans_eq value)

end Adynatos.Forced
