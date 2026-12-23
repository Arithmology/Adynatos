import SevenEstimate
namespace Seven
set_option maxHeartbeats 2000000
noncomputable section

/-- After the initial range the approximation intervals overlap, starting at
order three. The geometric ratio works for a ≥ 69 b^4. -/
theorem cover {a b W : ℝ} (hb : 1 ≤ b) (ab : 69*b^4 ≤ a) (hw : 16200*a^3 ≤ W) :
    ∃ n : ℕ, Odd n ∧
      1334 / W^2 * (2 * 36^n * a^(3*(n-1))) < 1/2 ∧
      W * (2 * 32^n * b^(6*n+3) / a^(3*n+3)) < 1/2 := by
  have bp : 0 < b := by linarith
  have ha : 69 ≤ a := by nlinarith [show 1 ≤ b^4 from one_le_pow₀ hb]
  have ap : 0 < a := by linarith
  have a3 : 69^3*b^12 ≤ a^3 := by
    simpa [mul_pow,← pow_mul] using pow_le_pow_left₀ (by positivity : 0 ≤ 69*b^4) ab 3
  have gt : 1 < 36*a^3 := by nlinarith [show 1 ≤ a^3 from one_le_pow₀ (by linarith : 1 ≤ a)]
  have wp : 0 < W := lt_of_lt_of_le (by positivity) hw
  obtain ⟨m,ml,mu⟩ := exists_nat_pow_near (x:=W/450) (y:=36*a^3) (by linarith) gt
  have mp : 1 ≤ m := by
    by_contra! h
    rw [show m=0 by omega,pow_one] at mu
    linarith
  refine ⟨2*m+1,⟨m,rfl⟩,?_,?_⟩
  · have pow : (450*(36*a^3)^m)^2 ≤ W^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [Nat.add_sub_cancel,pow_succ (36:ℝ),pow_mul a, mul_comm 2 m, pow_mul,pow_mul]
    simp only [mul_pow] at pow
    rw [div_mul_eq_mul_div,div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [pow,sq_pos_of_pos wp]
  · have cst : 4 * (32:ℝ)^(2*m+1) * 450 * 36^(m+1) ≤ (69^3:ℝ)^(m+1) := by
      clear ml mu
      induction m,mp using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [show 2*(m+1)+1=(2*m+1)+2 by omega,pow_add,pow_succ 36 (m+1),pow_succ (69^3:ℝ) (m+1)]
        nlinarith only [ih,show 0 ≤ (69^3:ℝ)^(m+1) by positivity]
    have big : 4 * (32:ℝ)^(2*m+1) * 450 * 36^(m+1) * b^(6*(2*m+1)+3) ≤ (a^3)^(m+1) := by
      calc
        _ ≤ (69^3:ℝ)^(m+1) * b^(12*(m+1)) := by gcongr;omega
        _ = (69^3*b^12)^(m+1) := by rw [pow_mul,mul_pow]
        _ ≤ _ := by gcongr
    have top : W < 450 * (36*a^3)^(m+1) := by linarith
    have lt := mul_lt_mul_of_pos_right top (show 0 < 4 * (32:ℝ)^(2*m+1) * b^(6*(2*m+1)+3) by positivity)
    have last := mul_le_mul_of_nonneg_right big (show 0 ≤ (a^3)^(m+1) by positivity)
    rw [mul_pow] at lt
    rw [show 3*(2*m+1)+3=3*(m+1)+3*(m+1) by omega,pow_add a,pow_mul a]
    rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [lt,last]

lemma slope_close {a b s w r : ℝ} (hw : 1 ≤ |w|)
    (cubic : r^3+3*a^2*r=4*b^3)
    (small : |s^3+3*a^2*s*w^2-4*b^3*w^3| ≤ 4000) :
    |a^2*s-a^2*r*w| ≤ 1334/|w|^2 := by
  have hp : 0 < |w| := by linarith
  have e : s^3+3*a^2*s*w^2-4*b^3*w^3 =
      (s-r*w)*(s^2+s*(r*w)+(r*w)^2+3*a^2*w^2) := by
    linear_combination w^3*cubic
  have p : 0 ≤ s^2+s*(r*w)+(r*w)^2 := by
    nlinarith [sq_nonneg (s+r*w),sq_nonneg s,sq_nonneg (r*w)]
  have q : 0 ≤ s^2+s*(r*w)+(r*w)^2+3*a^2*w^2 := by positivity
  rw [e,abs_mul,abs_of_nonneg q] at small
  rw [show a^2*s-a^2*r*w=a^2*(s-r*w) by ring,abs_mul,abs_of_nonneg (sq_nonneg a),le_div_iff₀ (by positivity),sq_abs]
  linarith only [small,mul_nonneg (abs_nonneg (s-r*w)) p]

theorem initial {a b s w r : ℝ} (hb : 1 ≤ b) (ab : 69*b^4 ≤ a) (hs : 1 ≤ |s|) (hw : 1 ≤ |w|)
    (rp : 0 ≤ r) (cubic : r^3+3*a^2*r=4*b^3) (rg : r ≤ 4*b^3/(3*a^2))
    (near : |a^2*s-a^2*r*w| ≤ 1334/|w|^2)
    (nz : 1 ≤ |3*a^2*s-4*b^3*w|) : 16200*a^3 ≤ |w| := by
  have bp : 0 < b := by linarith
  have wp : 0 < |w| := by linarith
  have ap : 0 < a := lt_of_lt_of_le (by positivity) ab
  have hu : 1000 ≤ |w| := by
    by_contra! h
    have H := abs_add_le (a^2*s-a^2*r*w) (a^2*r*w)
    rw [sub_add_cancel,abs_mul,abs_of_nonneg (sq_nonneg a),abs_mul (a^2*r),abs_of_nonneg (by positivity : 0 ≤ a^2*r)] at H
    have e : 1334 / |w|^2 ≤ 1334 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (|w|-1)]
    have ar : a^2*r ≤ 4/3*b^3 := by linarith [show 0 ≤ r^3 by positivity]
    have h3 : b^3 ≤ b^8 := pow_le_pow_right₀ hb (by decide)
    nlinarith only [H,near,e,ar,h3,show 1 ≤ b^3 from one_le_pow₀ hb,
      pow_le_pow_left₀ (by positivity : 0 ≤ 69*b^4) ab 2,
      mul_le_mul_of_nonneg_left h.le (show 0 ≤ a^2*r by positivity),
      mul_le_mul_of_nonneg_left hs (sq_nonneg a)]
  by_contra! h
  have e : 1334/|w|^2 ≤ 1/10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
  have rem : r^3 * |w| ≤ 1/2 := by
    calc
      _ ≤ (4*b^3/(3*a^2))^3 * (16200*a^3) := by gcongr
      _ ≤ 1/2 := by
        have h9 : b^9 ≤ b^12 := pow_le_pow_right₀ hb (by decide)
        field_simp
        nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 69*b^4) ab 3,show 0 ≤ b^9 by positivity]
  have H := abs_sub (3*(a^2*s-a^2*r*w)) (r^3*w)
  rw [show 3*(a^2*s-a^2*r*w)-r^3*w=3*a^2*s-4*b^3*w by linear_combination -w*cubic,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),abs_mul (r^3),abs_of_nonneg (by positivity : 0 ≤ r^3)] at H
  linarith only [nz,H,rem,near,e]

theorem strict_upper {a b s w u v : ℝ} (hb : 1 ≤ b) (ab : 69*b^4 ≤ a)
    (hs : 1 ≤ |s|) (hw : 1 ≤ |w|) (h : Roots a b u v)
    (small : |s^3+3*a^2*s*w^2-4*b^3*w^3| ≤ 4000)
    (nz : 1 ≤ |3*a^2*s-4*b^3*w|) :
    ∃ n : ℕ, Odd n ∧
      |(a^2*s-u^3*w)*form n (v^3) (u^3) + (a^2*s+v^3*w)*form n (u^3) (v^3)| < u^3+v^3 := by
  have bp : 0 < b := by linarith
  have ap : 0 < a := lt_of_lt_of_le (by positivity) ab
  have vp := h.pos
  have up := vp.trans_le h.le
  have tp : 0 < u^3+v^3 := by positivity
  have cubic : (u-v)^3+3*a^2*(u-v)=4*b^3 := by rw [← h.prod,← h.diff];ring
  have near := slope_close hw cubic small
  have init := initial hb ab hs hw (sub_nonneg.mpr h.le) cubic h.gap near nz
  obtain ⟨n,hn,lo',hi'⟩ := cover hb ab init
  have np : 1 ≤ n := by obtain ⟨m,hm⟩ := hn; omega
  have sz := form_size ap h n np
  have err := remainder ap bp h n
  let f := form n (v^3) (u^3)
  let g := form n (u^3) (v^3)
  have e : (a^2*s-u^3*w)*f+(a^2*s+v^3*w)*g =
      (a^2*s-a^2*(u-v)*w)*(f+g) - w*((u^2-u*v+v^2)*(u*f-v*g)) := by
    rw [← h.prod];ring
  refine ⟨n,hn,?_⟩
  rw [e]
  apply lt_of_le_of_lt (abs_sub _ _)
  rw [abs_mul,abs_mul w]
  have x := mul_le_mul near sz (abs_nonneg _) (by positivity)
  have y := mul_le_mul_of_nonneg_left err (abs_nonneg w)
  apply lt_of_le_of_lt (add_le_add x y)
  linarith only [mul_lt_mul_of_pos_left lo' tp,mul_lt_mul_of_pos_left hi' tp]
