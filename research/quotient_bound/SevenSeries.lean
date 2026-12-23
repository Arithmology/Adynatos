import SevenEstimate
namespace Seven
set_option maxHeartbeats 2000000
noncomputable section

/-- At odd order n = 2j + 3, multiply the normalized error bound in
`remainder` by the upper endpoint of the entire corresponding height interval. -/
def weighted (a b : ℝ) (j : ℕ) : ℝ :=
  450*(36*a^3)^(j+2) * (2 * 32^(2*j+3) * b^(12*j+21) / a^(6*j+12))

/-- The worst-case errors over *all* successive height intervals are
summable. The bound is uniform even at the boundary a = 69 b^4. -/
theorem analytic {a b : ℝ} (hb : 1 ≤ b) (ab : 69*b^4 ≤ a) :
    Summable (weighted a b) ∧ (∑' j, weighted a b j) ≤ 3/7 := by
  have bp : 0 < b := by linarith
  have ap : 0 < a := lt_of_lt_of_le (by positivity) ab
  have first : 900 * 36^2 * 32^3 * b^21 / a^6 ≤ 3/8 := by
    have low := pow_le_pow_left₀ (by positivity : 0 ≤ 69*b^4) ab 6
    rw [mul_pow,← pow_mul] at low
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [low, pow_le_pow_right₀ hb (show 21 ≤ 4*6 by decide),show 0 ≤ b^21 by positivity]
  have rate : 36 * 32^2 * b^12 / a^3 ≤ 1/8 := by
    have low := pow_le_pow_left₀ (by positivity : 0 ≤ 69*b^4) ab 3
    rw [mul_pow,← pow_mul,show 4*3=(12:ℕ) by decide] at low
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [low,show 0 ≤ b^12 by positivity]
  have major : ∀ j : ℕ, weighted a b j ≤ (3/8)*(1/8)^j := by
    intro j
    calc
      _ = 900 * 36^2 * 32^3 * b^21 / a^6 * (36 * 32^2 * b^12 / a^3)^j := by
        unfold weighted
        rw [pow_add,pow_add (32:ℝ),pow_add b,pow_add a,pow_mul (32:ℝ),pow_mul b,pow_mul a,
            div_pow,mul_pow (36 * 32^2 : ℝ),mul_pow (36:ℝ) (32^2),mul_pow (36:ℝ) (a^3)]
        field_simp
        ring
      _ ≤ _ := by gcongr
  have s := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num)).mul_left (3/8)
  have sw := Summable.of_nonneg_of_le (by intro j; unfold weighted; positivity) major s.summable
  refine ⟨sw, (sw.tsum_le_tsum major s.summable).trans ?_⟩
  rw [s.tsum_eq]
  norm_num
