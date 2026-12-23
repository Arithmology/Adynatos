import SevenCover
namespace Seven
set_option maxHeartbeats 2000000

lemma one_abs {x : ℤ} (h : x ≠ 0) : (1:ℝ) ≤ |(x:ℝ)| := by
  exact_mod_cast Int.one_le_abs h

/-- A cubic inequality with a local obstruction to an exact approximant. -/
theorem exclusion (a b s w : ℤ) (hb : 1 ≤ b) (hs : s ≠ 0)
    (am : (a:ZMod 3)=0) (bm : (b:ZMod 3)≠0) (wm : (w:ZMod 3)≠0)
    (small : |s^3+3*a^2*s*w^2-4*b^3*w^3| ≤ 4000) : a < 69*b^4 := by
  by_contra! h
  have br : (1:ℝ) ≤ b := by exact_mod_cast hb
  have bp : (0:ℝ) < b := by linarith
  have ar : 69*(b:ℝ)^4 ≤ a := by exact_mod_cast h
  have ap : 0 < (a:ℝ) := lt_of_lt_of_le (by positivity) ar
  have ab : 69*(b:ℝ) ≤ a := by
    have e : (b:ℝ) ≤ (b:ℝ)^4 := by simpa using pow_le_pow_right₀ br (show 1 ≤ 4 by decide)
    linarith
  obtain ⟨u,v,k⟩ := get_roots ap bp ab
  have wp : w ≠ 0 := by intro hw; simp [hw] at wm
  have fm : (4:ZMod 3) ≠ 0 := by decide
  have tm : (3:ZMod 3) = 0 := by decide
  have nz : 3*a^2*s-4*b^3*w ≠ 0 := by
    intro he
    have eq := congrArg (fun t : ℤ => (t:ZMod 3)) he
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_zero,tm,zero_mul,zero_sub,neg_eq_zero] at eq
    exact mul_ne_zero (mul_ne_zero fm (pow_ne_zero _ bm)) wm eq
  have nz' := one_abs nz
  push_cast at nz'
  obtain ⟨n,hn,upper⟩ := strict_upper br ar (one_abs hs) (one_abs wp) k (by exact_mod_cast small) nz'
  have qu : Quad (u^3) (v^3) (4*b^3) (a^6) := by
    constructor
    · push_cast;exact k.diff
    · rw [← mul_pow,k.prod,← pow_mul];push_cast;rfl
    · rw [Int.cast_pow,am];norm_num
  have base : ((↑(4*b^3:ℤ)):ZMod 3) ≠ 0 := by push_cast; exact mul_ne_zero fm (pow_ne_zero _ bm)
  have hc : ((↑(a^2*s:ℤ)):ZMod 3) = 0 := by simp [am]
  have low := integral_gap qu base n hn (a^2*s) w hc wm (by have := k.pos;have := k.pos.trans_le k.le;positivity)
  push_cast at low
  exact upper.not_ge low

lemma cube_mod (x : ℤ) : x^3 % 9 = (x%3)^3 % 9 := by
  let r := x%3
  let t := x/3
  have e : x = r + 3*t := by unfold r t;omega
  have eq : x^3 = r^3 + 9 * (r^2*t + 3*r*t^2+3*t^3) := by
    calc
      _ = (r+3*t)^3 := congrArg (·^3) e
      _ = _ := by ring
  change x^3 % 9 = r^3 % 9
  rw [eq];simp

lemma residues {x y z : ℤ} (h : (x^3+y^3+z^3)%9=3 ∨ (x^3+y^3+z^3)%9=6) :
    ¬ (3:ℤ) ∣ z ∧ (3:ℤ) ∣ x-y ∧ -(x+y) ≠ 0 := by
  have eq : (x^3+y^3+z^3)%9 = (((x%3)^3%9+(y%3)^3%9)%9+(z%3)^3%9)%9 := by
    rw [Int.add_emod,Int.add_emod (x^3),cube_mod,cube_mod y,cube_mod z]
  rw [eq] at h
  have tab : ∀ i j k : Fin 3,
      ((((i.val:ℤ)^3%9+(j.val:ℤ)^3%9)%9+(k.val:ℤ)^3%9)%9=3 ∨
      (((i.val:ℤ)^3%9+(j.val:ℤ)^3%9)%9+(k.val:ℤ)^3%9)%9=6) →
      i.val=j.val ∧ j.val=k.val ∧ k.val≠0 := by decide +kernel
  have t := tab ⟨(x%3).toNat,by omega⟩ ⟨(y%3).toNat,by omega⟩ ⟨(z%3).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (3:ℤ)≠0))] at t
  specialize t h
  omega

/-- The nonnegative reduced difference quotient is strictly below 69 b^4.
The cross product avoids any convention for division by zero. -/
theorem numerator_lt (x y z k : ℤ) (a b : ℕ)
    (sum : x^3+y^3+z^3=k) (size : |k| ≤ 1000) (res : k%9=3 ∨ k%9=6)
    (pos : 0 < b) (red : a.Coprime b)
    (ratio : a*z.natAbs=b*(x-y).natAbs) : a < 69*b^4 := by
  obtain ⟨nz,dx,hs⟩ := residues (x:=x) (y:=y) (z:=z) (by rwa [sum])
  have bz : b ∣ z.natAbs := red.symm.dvd_of_dvd_mul_left (by rw [ratio];simp)
  have bz' : (b:ℤ) ∣ z := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr bz)
  obtain ⟨w,zw⟩ := bz'
  have bm : ((b:ℤ):ZMod 3) ≠ 0 := by
    intro he
    have d : (3:ℤ) ∣ (b:ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp he
    exact nz (zw.symm ▸ dvd_mul_of_dvd_left d w)
  have wm : (w:ZMod 3) ≠ 0 := by
    intro he
    have d : (3:ℤ) ∣ w := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp he
    apply nz;rw [zw];exact dvd_mul_of_dvd_right d _
  have gap : (x-y).natAbs = a*w.natAbs := by
    apply Nat.mul_left_cancel pos
    rw [← ratio,zw,Int.natAbs_mul,Int.natAbs_natCast];ring
  have sq : (x-y)^2=(a:ℤ)^2*w^2 := by
    rw [← Int.natAbs_sq (x-y),gap,Nat.cast_mul,mul_pow,Int.natAbs_sq w]
  have am : ((a:ℤ):ZMod 3)=0 := by
    have d : ((x-y:ℤ):ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr dx
    have e := congrArg (fun t : ℤ => (t:ZMod 3)) sq
    simp only [Int.cast_pow,d,Int.cast_mul,zero_pow (by decide : (2:ℕ)≠0)] at e
    by_contra hn
    exact mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ wm) e.symm
  have id : (-(x+y))^3+3*(a:ℤ)^2*(-(x+y))*w^2-4*(b:ℤ)^3*w^3 = -4*k := by
    rw [← sum,zw]
    linear_combination 3*(x+y)*sq
  have sm : |(-(x+y))^3+3*(a:ℤ)^2*(-(x+y))*w^2-4*(b:ℤ)^3*w^3| ≤ 4000 := by
    rw [id,abs_mul];norm_num;omega
  exact_mod_cast exclusion a b (-(x+y)) w (by omega) hs am bm wm sm

theorem bound_eight (x y z k : ℤ) (a b : ℕ)
    (sum : x^3+y^3+z^3=k) (size : |k| ≤ 1000) (res : k%9=3 ∨ k%9=6)
    (pos : 0 < b) (red : a.Coprime b)
    (ratio : a*z.natAbs=b*(x-y).natAbs) : a^2 < 4761*b^8 := by
  have h := numerator_lt x y z k a b sum size res pos red ratio
  have q : a^2 < (69*b^4)^2 := by gcongr
  rw [mul_pow,← pow_mul] at q
  exact q

theorem bound_eleven (x y z k : ℤ) (a b : ℕ)
    (sum : x^3+y^3+z^3=k) (size : |k| ≤ 1000) (res : k%9=3 ∨ k%9=6)
    (pos : 0 < b) (red : a.Coprime b)
    (ratio : a*z.natAbs=b*(x-y).natAbs) : a^2 < 4761*b^11 := by
  apply lt_of_lt_of_le (bound_eight x y z k a b sum size res pos red ratio)
  gcongr; omega
