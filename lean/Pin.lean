import Allocation
import Gap
namespace Adynatos
set_option maxHeartbeats 3200000

/-- Two divisibility constraints on a factor close to an integer multiple of s.
    The second binds the other factor x through the additive equation. -/
theorem linkedDivisors {s R M z A K h x y q e : ℤ}
    (prod : s^3-K=A*(R*M)) (he : R=q*s+e)
    (eq : M=h*x*y) (sh : y=h*R+x+z*s ∨ h*R=x+y+z*s) :
    R ∣ e^3+K*q^3 ∧ ∃ t : ℤ, (t=h*e ∨ t= -(h*e)) ∧ s ∣ K+A*x*t*(t+x) := by
  constructor
  · have hm : e ≡ -(q*s) [ZMOD R] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-1,by linear_combination he⟩
    have hc : K ≡ s^3 [ZMOD R] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨A*M,by linear_combination prod⟩
    have md := (hm.pow 3).add (hc.mul (Int.ModEq.refl (q^3)))
    rw [show (-(q*s))^3+s^3*q^3=0 by ring] at md
    exact Int.modEq_zero_iff_dvd.mp md
  · have hm : R ≡ e [ZMOD s] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-q,by linear_combination -he⟩
    have md : K ≡ -(A*(R*M)) [ZMOD s] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-s^2,by linear_combination prod⟩
    have solve (t : ℤ) (hy : h*R*y ≡ t*(t+x) [ZMOD s]) : s ∣ K+A*x*t*(t+x) := by
      have g := md.add (((Int.ModEq.refl (A*x)).mul hy).symm)
      rw [eq,show -(A*(R*(h*x*y)))+A*x*(h*R*y)=0 by ring,
        show K+A*x*(t*(t+x))=K+A*x*t*(t+x) by ring] at g
      exact Int.modEq_zero_iff_dvd.mp g
    rcases sh with sh|sh
    · refine ⟨h*e,Or.inl rfl,solve _ ?_⟩
      apply ((Int.ModEq.refl h).mul hm).mul
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-(h*q+z),?_⟩
      rw [sh,he]
      ring
    · refine ⟨-(h*e),Or.inr rfl,solve _ ?_⟩
      rw [show -(h*e)*(-(h*e)+x)=h*e*(h*e-x) by ring]
      apply ((Int.ModEq.refl h).mul hm).mul
      apply Int.modEq_iff_dvd.mpr
      refine ⟨z-h*q,?_⟩
      rw [he] at sh
      linear_combination sh

theorem divisorSize {s v : ℤ} (_hs : 0<s) (dv : s ∣ v) (nz : v≠0) : s≤|v| := by
  rcases lt_or_gt_of_ne nz with h|h
  · rw [abs_of_neg h]
    exact Int.le_of_dvd (by omega) (Int.dvd_neg.mpr dv)
  · rw [abs_of_pos h]
    exact Int.le_of_dvd h dv

theorem nonzeroIntercept {K q e R s : ℤ} (hr : 0<R) (he : R=q*s+e)
    (nc : ∀ t : ℤ, t^3≠K) : e^3+K*q^3≠0 := by
  intro zero
  by_cases qz : q=0
  · rw [qz] at he zero
    simp at he zero
    omega
  have div : q ∣ e := by
    apply monicRoot (c:=0) (e:= -K) qz
    linear_combination zero
  obtain ⟨j,hj⟩ := div
  rw [hj] at zero
  apply nc (-j)
  apply Int.eq_of_mul_eq_mul_left (pow_ne_zero 3 qz)
  linear_combination -zero

def NoZeroSum (A K : ℤ) : Prop := ∀ x t : ℤ, K+A*x*t*(t+x)≠0

private theorem abs_mul (a b : ℤ) : |a*b| = |a| * |b| := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg (mul_nonneg ha hb), abs_of_nonneg ha, abs_of_nonneg hb]
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hb), abs_of_nonneg ha, abs_of_nonpos hb];ring
  · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hb), abs_of_nonpos ha, abs_of_nonneg hb];ring
  · rw [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos ha hb), abs_of_nonpos ha, abs_of_nonpos hb];ring

theorem pinBound {s R M z A K q e B : ℤ}
    (hs : 0<s) (ha : 0<A) (hl : 0≤z*s) (big : z*s<R)
    (prod : s^3-K=A*(R*M)) (he : R=q*s+e)
    (nc : ∀ t : ℤ, t^3≠K) (nz : NoZeroSum A K)
    (bound : 2*M ≤ B*(R-z*s)) (asgn : Assigned (z*s) R M) :
    R≤|e^3+K*q^3| ∧ s≤|K|+A*B^2*|e| *(|e|+1) := by
  obtain ⟨h,x,y,hp,hx,xy,eq,sh⟩ := asgn
  have hr : 0<R := by omega
  obtain ⟨d1,t,ts,d2⟩ := linkedDivisors prod he eq sh
  refine ⟨divisorSize hr d1 (nonzeroIntercept hr he nc),?_⟩
  have size := (assignmentSize hp hx xy hl hr eq sh).1
  have hB := le_of_mul_le_mul_right (le_trans size bound) (show 0<R-z*s by omega)
  have xt : |t|=h*|e| := by
    rcases ts with ts|ts
    · rw [ts,abs_mul,abs_of_pos hp]
    · rw [ts,abs_neg,abs_mul,abs_of_pos hp]
  have pos : 0<h*x := by positivity
  have xx : x≤B := by nlinarith
  have hh : h≤B := by nlinarith
  have h1 : |t+x|≤B*(|e|+1) := by
    have h2 := abs_add_le t x
    rw [xt,abs_of_pos hx] at h2
    nlinarith only [h2,xx,mul_le_mul_of_nonneg_right hh (abs_nonneg e)]
  have first : |A*x*t| ≤ A*B*|e| := by
    rw [abs_mul,abs_of_pos (by positivity : 0<A*x),xt]
    nlinarith only [mul_le_mul_of_nonneg_right hB (show 0≤A*|e| by positivity)]
  have lim := mul_le_mul first h1 (abs_nonneg _) (by
    have : 0<B := by omega
    positivity)
  have hsum := abs_add_le K (A*x*t*(t+x))
  rw [abs_mul (A*x*t)] at hsum
  have h3 := divisorSize hs d2 (nz x t)
  nlinarith only [hsum,h3,lim]

end Adynatos
