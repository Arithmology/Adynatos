import Spread

namespace Adynatos
set_option maxHeartbeats 3200000

/-- A nonzero remainder modulo a *variable* square controls its size.
    Neither the quotient nor the expression for N is prescribed here. -/
theorem squareRemainder {N t M F q B : ℤ} (dt : t∣F) (dn : t^2∣N)
    (nz : M*N-F^2*q ≠ 0) (size : |M*N-F^2*q| ≤ B) : t^2 ≤ B := by
  have dv := Int.dvd_sub (dvd_mul_of_dvd_right dn M)
    (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd dt 2) q)
  apply le_trans _ size
  apply Int.le_of_dvd (abs_pos.mpr nz)
  rcases le_total 0 (M*N-F^2*q) with h|h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; exact Int.dvd_neg.mpr dv

/-- Check a sparse remainder. Only the small exceptional x need a separate
    nonvanishing proof. The scale s has no upper bound, even in those cases. -/
theorem sparseGap {s x N t F q M d e f H k K lo n : ℤ}
    (dt : t∣F) (dn : t^2∣N) (eq : M*N-F^2*q=d*s*x^2+e*x^3-f*K)
    (hs : lo≤s) (hx : 0<x) (xs : x≤s) (hk : |K|≤k)
    (hd : 0<d) (he : 0≤e) (hf : 0<f) (hl : 0<lo) (hn : 0<n)
    (high : f*k<d*lo*n^2) (budget : f*k≤(H-d-e)*lo)
    (low : x<n → d*s*x^2+e*x^3≠f*K) : t^2≤H*s*x^2 := by
  have limits := abs_le.mp hk
  have upper := mul_le_mul_of_nonneg_left limits.2 hf.le
  have lower := mul_le_mul_of_nonneg_left limits.1 hf.le
  have sp : 0<s := by omega
  have base : 0≤d*s*x^2+e*x^3 := by positivity
  apply squareRemainder (M:=M) (q:=q) dt dn
  · rw [eq,sub_ne_zero]
    rcases lt_or_ge x n with lt|ge
    · exact low lt
    have big := mul_le_mul (mul_le_mul_of_nonneg_left hs hd.le)
      (pow_le_pow_left₀ hn.le ge 2) (sq_nonneg n) (by positivity)
    linarith only [high,upper,big,show 0≤e*x^3 by positivity]
  · rw [eq,abs_le]
    have fk : 0≤f*k := mul_nonneg hf.le ((abs_nonneg _).trans hk)
    have nn : 0≤H-d-e := nonneg_of_mul_nonneg_left (fk.trans budget) hl
    have sx : lo≤s*x^2 := by
      have := mul_le_mul_of_nonneg_left (show 1≤x^2 by nlinarith) (show 0≤s by omega)
      omega
    have b := budget.trans (mul_le_mul_of_nonneg_left sx nn)
    have big := mul_le_mul_of_nonneg_left xs (show 0≤e*x^2 by positivity)
    constructor <;> linarith only [b,upper,lower,big,base]

/-- A certificate for the size of the third factor from the other two. -/
theorem sumSquare {x y z T B J R u v : ℤ} (hz : 0≤z) (h : z≤x+y)
    (hx : x^2≤B*T) (hy : y^2≤J*T) (ht : 0≤T) (hu : 0<u) (hv : 0<v)
    (cost : (u+v)*(u*B+v*J)≤u*v*R) : z^2≤R*T := by
  apply le_of_mul_le_mul_left _ (mul_pos hu hv)
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz h 2) (mul_pos hu hv).le
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hx hu.le)
    (mul_le_mul_of_nonneg_left hy hv.le)) (add_pos hu hv).le
  linarith only [h1,h2,sq_nonneg (u*x-v*y),mul_le_mul_of_nonneg_right cost ht]

/-- A height restriction on *every* complementary factor m, independent of the
    prime, exponent and order of the three factors. -/
theorem height {L G s a b c m D Z H P R C u v : ℤ} {p n : ℕ}
    (sh : Shape L G a b c) (prime : Nat.Prime p) (fac : a*b*c=m*(p:ℤ)^n)
    (hs : 0<s) (hm : 0<m) (hg : 0<G) (hd : 0<D) (hz : 0<Z)
    (lo : s≤L) (hi : L+s≤Z*s) (growth : s^3≤D*(a*b*c)) (prior : s≤P*m^2)
    (gap : ∀ x t : ℤ, 0<x → x≤s → t∣L+x → t^2∣a*b*c → t^2≤H*s*x^2)
    (hu : 0<u) (hv : 0<v) (cost : (u+v)*(u*(G^2*H)+v*(Z^2*P))≤u*v*R)
    (small : G^3≤C) (large : (D*G*Z)^2*R≤C) : s^3≤C*m^4 := by
  by_cases sm : s≤G*m
  · have t := pow_le_pow_left₀ hs.le sm 3
    have w := mul_le_mul_of_nonneg_right small (show 0≤m^3 by positivity)
    have cp : 0<C := lt_of_lt_of_le (by positivity) small
    nlinarith only [t,w,mul_nonneg (show 0≤C*m^3 by positivity) (show 0≤m-1 by omega)]
  let Q := fun N : ℤ => s^3≤D*N →
    (∀ x t : ℤ, 0<x → x≤s → t∣L+x → t^2∣N → t^2≤H*s*x^2) → s^3≤C*m^4
  suffices q : Q (a*b*c) from q growth gap
  apply onPrimePower sh prime fac Q
  intro a b c r t v' shape hr ht hv' rt tv da db dc prod low rem
  obtain ⟨ha,hb,hc,order,content⟩ := shape
  have tc := dvd_trans tv dc
  have rg := content r hr da (dvd_trans rt db) (dvd_trans rt tc)
  have ab : a*b≤G*m*t := by
    apply le_of_mul_le_mul_right _ hv'
    have h := mul_le_mul_of_nonneg_left (Int.le_of_dvd hc dc) (mul_pos ha hb).le
    have w := mul_le_mul_of_nonneg_right rg (show 0≤m*t*v' by positivity)
    linarith only [prod,h,w]
  have ax : a≤s := by
    have h := mul_le_mul_of_nonneg_left (Int.le_of_dvd hb db) ha.le
    have aux : a≤G*m := le_of_mul_le_mul_right (h.trans ab) ht
    omega
  have dt : t∣L+a := by
    rcases order with e|e|e
    · omega
    · rw [show L+a=b-c by omega]; exact Int.dvd_sub db tc
    · rw [show L+a=c-b by omega]; exact Int.dvd_sub tc db
  have dn : t^2∣a*b*c := by
    rw [sq,mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul db tc) _
  have gap' := rem a t ha ax dt dn
  have bb : b^2≤G^2*H*(s*m^2) := by
    apply le_of_mul_le_mul_right _ (show 0<a^2 by positivity)
    linarith only [pow_le_pow_left₀ (mul_pos ha hb).le ab 2,
      mul_le_mul_of_nonneg_left gap' (show 0≤(G*m)^2 by positivity)]
  have l2 : (Z*s)^2≤Z^2*P*(s*m^2) := by
    linarith only [mul_le_mul_of_nonneg_left prior (show 0≤Z^2*s by positivity)]
  have cc := sumSquare hc.le (show c≤b+Z*s by omega) bb l2 (by positivity) hu hv cost
  have ts : t≤Z*s := by have := Int.le_of_dvd (show 0<L+a by omega) dt; omega
  have sc : s^2≤D*G*Z*m*c := by
    apply le_of_mul_le_mul_right _ hs
    have w := ab.trans (mul_le_mul_of_nonneg_left ts (mul_pos hg hm).le)
    linarith only [low,mul_le_mul_of_nonneg_right w (mul_pos hd hc).le]
  apply le_of_mul_le_mul_right _ hs
  linarith only [pow_le_pow_left₀ (sq_nonneg s) sc 2,
    mul_le_mul_of_nonneg_left cc (show 0≤(D*G*Z*m)^2 by positivity),
    mul_le_mul_of_nonneg_right large (show 0≤s*m^4 by positivity)]

end Adynatos
