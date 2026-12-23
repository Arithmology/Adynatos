import SevenIntegral
namespace Seven
open Finset
set_option maxHeartbeats 2000000
noncomputable section
structure Roots (a b u v : ℝ) : Prop where
  pos : 0 < v
  le : v ≤ u
  prod : u*v = a^2
  diff : u^3-v^3 = 4*b^3
  gap : u-v ≤ 4*b^3/(3*a^2)
  small : u ≤ 33/32*a

variable {a b u v : ℝ}
theorem get_roots (ha : 0 < a) (hb : 0 < b) (ab : 69*b ≤ a) :
    ∃ u v, Roots a b u v := by
  let t := Real.sqrt (a^6+4*b^6)
  have st : t^2 = a^6+4*b^6 := Real.sq_sqrt (by positivity)
  have tp : 0 ≤ t := Real.sqrt_nonneg _
  have tl : 2*b^3 < t := by nlinarith [show 0<a^6 by positivity]
  let u := (t+2*b^3)^((3:ℝ)⁻¹)
  let v := (t-2*b^3)^((3:ℝ)⁻¹)
  have su : u^3 = t+2*b^3 := by
    simpa [u] using Real.rpow_inv_natCast_pow (x:=t+2*b^3) (by positivity) (show (3:ℕ) ≠ 0 by decide)
  have sv : v^3 = t-2*b^3 := by
    simpa [v] using Real.rpow_inv_natCast_pow (sub_nonneg.mpr tl.le) (show (3:ℕ) ≠ 0 by decide)
  have vp : 0 < v := Real.rpow_pos_of_pos (sub_pos.mpr tl) _
  have up : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have le : v ≤ u := by
    apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) up.le
    rw [sv,su]; linarith [show 0 ≤ b^3 by positivity]
  have prod : u*v = a^2 := by
    apply (pow_left_inj₀ (by positivity) (by positivity) (show (3:ℕ) ≠ 0 by decide)).mp
    rw [mul_pow,su,sv];linear_combination st
  have diff : u^3-v^3=4*b^3 := by linarith
  have gap : u-v ≤ 4*b^3/(3*a^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← prod,← diff]
    nlinarith [show 0 ≤ (u-v)^3 from by have := sub_nonneg.mpr le; positivity]
  refine ⟨u,v,vp,le,prod,diff,gap,?_⟩
  have va : v ≤ a := by nlinarith [mul_le_mul_of_nonneg_right le vp.le]
  have small : 4*b^3/(3*a^2) ≤ a/32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 69*b) ab 3,show 0 ≤ b^3 by positivity]
  linarith

theorem form_bound (n : ℕ) {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (xt : x ≤ t) (yt : y ≤ t) :
    0 ≤ form n x y ∧ form n x y ≤ 32^n * t^n := by
  have ht := hx.trans xt
  unfold form
  refine ⟨sum_nonneg (fun _ _ => by positivity),?_⟩
  calc
    _ ≤ ∑ i ∈ range (n+1), (wt n i:ℝ)*t^n := by
      refine sum_le_sum fun i hi => ?_
      have e : i ≤ n := by simpa using hi
      rw [mul_assoc]
      have h : x^i*y^(n-i) ≤ t^n := by
        calc
          _ ≤ t^i*t^(n-i) := by gcongr
          _ = _ := by rw [← pow_add,Nat.add_sub_of_le e]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      rw [← sum_mul,← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast wt_sum n) (by positivity)

theorem form_size (ha : 0 < a) (h : Roots a b u v) (n : ℕ) (hn : 1 ≤ n) :
    |form n (v^3) (u^3) + form n (u^3) (v^3)| ≤
      (u^3+v^3) * (2*36^n*a^(3*(n-1))) := by
  have vp := h.pos
  have up := vp.trans_le h.le
  have lt := pow_le_pow_left₀ vp.le h.le 3
  obtain ⟨p,q⟩ := form_bound n (by positivity) (by positivity) lt le_rfl
  obtain ⟨r,s⟩ := form_bound n (by positivity) (by positivity) le_rfl lt
  have tu : 32*u^3 ≤ 36*a^3 := by
    nlinarith [pow_le_pow_left₀ up.le h.small 3,show 0≤a^3 by positivity]
  rw [abs_of_nonneg (add_nonneg p r)]
  calc
    _ ≤ 2*(32^n*(u^3)^n) := by linarith
    _ = u^3 * (2 * 32 * (32*u^3)^(n-1)) := by
      rw [← mul_pow,show (32*u^3)^n = (32*u^3)^(n-1)*(32*u^3) by rw [← pow_succ,Nat.sub_add_cancel hn]]
      ring
    _ ≤ (u^3+v^3)*(2*36*(36*a^3)^(n-1)) := by gcongr <;> norm_num; positivity
    _ = _ := by
      rw [mul_pow, pow_mul a,show (36:ℝ)^n = 36^(n-1)*36 by rw [← pow_succ,Nat.sub_add_cancel hn]];ring

theorem remainder (ha : 0 < a) (hb : 0 < b) (h : Roots a b u v) (n : ℕ) :
    |(u^2-u*v+v^2)*(u*form n (v^3) (u^3) - v*form n (u^3) (v^3))| ≤
      (u^3+v^3) * (2 * 32^n * b^(6*n+3) / a^(3*n+3)) := by
  have vp := h.pos
  have up := vp.trans_le h.le
  have gp := sub_nonneg.mpr h.le
  have au : a ≤ u := by nlinarith [h.prod,mul_le_mul_of_nonneg_right h.le up.le]
  obtain ⟨il,ih⟩ := interp_bound u v vp h.le (3*n+1) (2*n+1) (nodes n) (node_sub n) (nodecard n)
  rw [show 3*n+1-(2*n+1)=n by omega] at ih
  have sc : (scale n:ℝ) ≤ 14^n * (↑(2*n+1).factorial : ℝ) := by exact_mod_cast scale_bound n
  have e : (0:ℝ) < ↑(2*n+1).factorial := by positivity
  have qp : 0 ≤ u^2-u*v+v^2 := by nlinarith [sq_nonneg (u-v)]
  have ql : u^2-u*v+v^2 ≤ u^2 := by nlinarith [mul_le_mul_of_nonneg_right h.le vp.le]
  rw [error_identity,abs_of_nonneg (by positivity)]
  calc
    _ ≤ u^2 * ((14^n * (↑(2*n+1).factorial : ℝ)) * (u^n * (u-v)^(2*n+1) / (↑(2*n+1).factorial : ℝ))) := by gcongr
    _ = u^2 * ((14*u*(u-v)^2)^n * (u-v)) := by
      rw [pow_succ (u-v),pow_mul,mul_pow,mul_pow]; field_simp
    _ ≤ u^2 * ((14*(33/32*a)*(4*b^3/(3*a^2))^2)^n * (4*b^3/(3*a^2))) := by
      have := h.small;have := h.gap;gcongr
    _ ≤ u^2 * ((32*b^6/a^3)^n * (2*b^3/a^2)) := by
      have q1 : 14*(33/32*a)*(4*b^3/(3*a^2))^2 ≤ 32*b^6/a^3 := by
        field_simp;norm_num
      have q2 : 4*b^3/(3*a^2) ≤ 2*b^3/a^2 := by field_simp;norm_num
      gcongr
    _ = (u^2*a) * (2 * 32^n * b^(6*n+3) / a^(3*n+3)) := by
      rw [div_pow,mul_pow,pow_add,pow_add,pow_mul b,pow_mul a]
      field_simp
    _ ≤ _ := by
      have ll : u^2*a ≤ u^3+v^3 := by nlinarith [mul_le_mul_of_nonneg_left au (sq_nonneg u),show 0 ≤ v^3 by positivity]
      gcongr
