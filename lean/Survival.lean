import Spread

namespace Adynatos
set_option maxHeartbeats 3000000

/-- Two large coprime factors leave a large cofactor after removing any prime power. -/
theorem cofactor {W B M : ℤ} {p e : ℕ} (hw : 0<W) (hb : W≤B)
    (cop : W.natAbs.Coprime B.natAbs) (hp : Nat.Prime p)
    (fac : W*B=M*(p:ℤ)^e) : W≤M := by
  have dv : p^e ∣ W.natAbs*B.natAbs := by
    rw [←Int.natAbs_mul,←Int.natCast_dvd,Int.natCast_pow,fac]
    exact Int.dvd_mul_left _ _
  have ep : 0<(p:ℤ)^e := by have := hp.pos; positivity
  apply le_of_mul_le_mul_right _ ep
  rw [←fac]
  by_cases pw : p∣W.natAbs
  · have nb : ¬p∣B.natAbs := fun pb =>
      hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd pw pb : p∣1)
    have dw := ((hp.coprime_iff_not_dvd.mpr nb).pow_left e).dvd_of_dvd_mul_right dv
    have le := Int.le_of_dvd hw (Int.natCast_dvd.mpr dw)
    rw [Int.natCast_pow] at le
    exact mul_le_mul_of_nonneg_left (le.trans hb) hw.le
  · have db := ((hp.coprime_iff_not_dvd.mpr pw).pow_left e).dvd_of_dvd_mul_left dv
    have le := Int.le_of_dvd (hw.trans_le hb) (Int.natCast_dvd.mpr db)
    rw [Int.natCast_pow] at le
    exact mul_le_mul_of_nonneg_left le hw.le

/-- A shift preserving any given progression. The multiplier of w ensures
    that the two factors of the shifted cubic value are coprime. -/
theorem shiftedCubic {w k R A : ℤ} (hr : 0<R) (hw : 0<w)
    (size : w≤w^3-k) (big : (A*(R+1))^4≤w)
    (multiple : 1+27*R^3*k^2 ∣ w) :
    let s := w+R*(w^3-k)
    ∀ (p e : ℕ) (m : ℤ), Nat.Prime p → 0<m → s^3-k=A*m*(p:ℤ)^e → s^3≤m^4 := by
  let W := w^3-k
  let s := w+R*W
  let B := 1+R*(s^2+s*w+w^2)
  have wp : 0<W := hw.trans_le size
  have sw : w≤s := le_add_of_nonneg_right (mul_pos hr wp).le
  have sp := hw.trans_le sw
  have WB : W≤B := by
    have le : W≤s := by
      have := mul_le_mul_of_nonneg_right (show 1≤R by omega) wp.le
      unfold s
      omega
    have high : s≤s^2+s*w+w^2 := by nlinarith
    have := mul_le_mul_of_nonneg_right (show 1≤R by omega) (sp.le.trans high)
    unfold B
    omega
  have cop : W.natAbs.Coprime B.natAbs := by
    apply Nat.coprime_of_dvd'
    intro p _ pw pb
    have dv : (p:ℤ) ∣ 1+3*R*w^2 := by
      have aux := Int.dvd_sub (Int.natCast_dvd.mpr pb)
        (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr pw) (R^2*(s+2*w)))
      convert aux using 1
      unfold B s
      ring
    have dd : (p:ℤ) ∣ 1+27*R^3*k^2 := by
      have aux := Int.dvd_sub (dvd_mul_of_dvd_left dv ((3*R*w^2)^2-3*R*w^2+1))
        (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr pw) (27*R^3*(w^3+k)))
      convert aux using 1
      unfold W
      ring
    have one := Int.dvd_sub dv (dvd_mul_of_dvd_left (dvd_trans dd multiple) (3*R*w))
    rw [show 1+3*R*w^2-w*(3*R*w)=1 by ring] at one
    exact_mod_cast one
  dsimp only
  intro p e m prime hm fac
  change s^3-k=A*m*(p:ℤ)^e at fac
  have prod : W*B=A*m*(p:ℤ)^e := by rw [←fac]; unfold B s W; ring
  have bound := cofactor wp WB cop prime prod
  have sm : s≤A*(R+1)*m := by
    change w≤W at size
    unfold s
    linarith only [size,bound,mul_le_mul_of_nonneg_left bound hr.le]
  change s^3≤m^4
  apply le_of_mul_le_mul_right _ sp
  linarith only [pow_le_pow_left₀ sp.le sm 4,
    mul_le_mul_of_nonneg_right (big.trans sw) (show 0≤m^4 by positivity)]

end Adynatos
