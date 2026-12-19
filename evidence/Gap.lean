import Rules

namespace Adynatos
set_option maxHeartbeats 1500000

theorem absSquared (x : ℤ) : |x|^2=x^2 := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; ring

/-- Two distinct squares with a shared divisibility constraint must separate.
    The second square can lie on either side of the first. -/
theorem squareGap {n x g : ℤ} (hn : 0 < n) (_hg : 0 < g) (hs : 4*g ≤ n^2)
    (div : g ∣ (n - |x|)^2) (ne : n^2 ≠ x^2) :
    9*g*n^2 ≤ 4*(n^2-x^2)^2 := by
  have hx := abs_nonneg x
  have xx := absSquared x
  rw [← xx] at ne ⊢
  have hpos : 0 < (n-|x|)^2 := by
    apply sq_pos_of_ne_zero
    intro he
    exact ne (congrArg (· ^ 2) (sub_eq_zero.mp he))
  have gap := Int.le_of_dvd hpos div
  by_cases h : n ≤ 2*|x|
  · have hl : 9*n^2 ≤ 4*(n+|x|)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5*n+2*|x| by omega)]
    nlinarith only [mul_le_mul_of_nonneg_right hl hpos.le,
      mul_le_mul_of_nonneg_right gap (sq_nonneg n)]
  · have hl : 3*n^2 ≤ 4*(n^2-|x|^2) := by
      nlinarith only [mul_nonneg (show 0 ≤ n-2*|x| by omega) (show 0 ≤ n+2*|x| by omega)]
    have hb := mul_self_le_mul_self (show 0 ≤ 3*n^2 by positivity) hl
    nlinarith only [hb,mul_le_mul_of_nonneg_right hs (sq_nonneg n)]

/-- Square separation when both the centre and the candidate square are multiples of g. -/
theorem commonGap {n x g : ℤ} (hn : 0 < n) (hg : 0 < g) (hs : 4*g ≤ n^2)
    (dn : g ∣ n) (dx : g ∣ x^2) (ne : n^2 ≠ x^2) :
    9*g*n^2 ≤ 4*(n^2-x^2)^2 := by
  apply squareGap hn hg hs _ ne
  rw [show (n-|x|)^2=n*(n-2*|x|)+x^2 by linear_combination absSquared x]
  obtain ⟨k,hk⟩ := dn
  obtain ⟨l,hl⟩ := dx
  refine ⟨k*(n-2*|x|)+l,?_⟩
  rw [hk,hl];ring

/-- A rational root of a monic depressed cubic is integral. -/
theorem monicRoot {a r c e : ℤ} (ha : a ≠ 0)
    (h : r^3=c*r*a^2+e*a^3) : a ∣ r := by
  let g : ℤ := Int.gcd r a
  obtain ⟨i,hi⟩ : g ∣ r := Int.gcd_dvd_left r a
  obtain ⟨j,hj⟩ : g ∣ a := Int.gcd_dvd_right r a
  have hg : g ≠ 0 := by intro he; simp [he,ha] at hj
  let p := Int.gcdA r a
  let q := Int.gcdB r a
  have bez : i*p+j*q=1 := by
    apply Int.eq_of_mul_eq_mul_left hg
    have hz : g=r*p+a*q := Int.gcd_eq_gcd_ab r a
    rw [hi,hj] at hz
    linear_combination -hz
  have he : i^3=c*i*j^2+e*j^3 := by
    apply Int.eq_of_mul_eq_mul_left (pow_ne_zero 3 hg)
    rw [hi,hj] at h
    linear_combination h
  have hj1 : j ∣ 1 := by
    refine ⟨(c*i*j+e*j^2)*p^3+q*((i*p)^2+i*p+1),?_⟩
    linear_combination p^3*he - ((i*p)^2+i*p+1)*bez
  rw [hi,hj]
  exact mul_dvd_mul (dvd_refl _) (dvd_trans hj1 (one_dvd _))

/-- A finite initial interval together with a symbolic square gap covers an infinite ray. -/
theorem ray {B : List ℤ} {lo H : ℕ}
    (init : every (H-lo) (fun i => nonsq 1 (evalPoly B ((i:ℤ)+lo))) = true)
    (tail : ∀ t : ℤ, (H:ℤ) ≤ t → ∃ n g : ℤ,
      0<n ∧ 0<g ∧ 4*g ≤ n^2 ∧ g ∣ n ∧ g ∣ evalPoly B t ∧
      n^2 ≠ evalPoly B t ∧ 4*(n^2-evalPoly B t)^2 < 9*g*n^2) :
    PolyExcluded [1] B lo := by
  intro t y ht hy
  simp only [evalPoly,mul_zero,add_zero,one_mul] at hy
  by_cases hs : (H:ℤ) ≤ t
  · obtain ⟨n,g,hn,hg,hc,dn,db,ne,gap⟩ := tail t hs
    rw [←hy] at db ne gap
    exact (not_lt.mpr (commonGap hn hg hc dn db ne)) gap
  · have hh := atIndex init (i:=(t-lo).toNat) (by omega)
    rw [Int.toNat_of_nonneg (by omega : 0≤t-lo),sub_add_cancel] at hh
    exact nonsq_sound hh y (by simpa using hy)

end Adynatos
