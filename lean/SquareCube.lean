import Zero
import Orbit
import Chunks

namespace Adynatos
set_option maxHeartbeats 2000000
theorem sound {a b L M V : ℕ} {r : ℕ} {mods units : List ℕ}
    (bounds : 0 < a ∧ 0 < b ∧ a*b < 3*(L+1)^2 ∧ 4*L^3 < b*(M+1)^2 ∧ (3:ℤ) ∣ a)
    (zc : checkZero a b L V = true)
    (cover : covers a b r units = true)
    (sv : Span a b L M r mods 0 a) :
    ∀ u w : ℤ, (a:ℤ)*w^2+b ≠ 4*u^3 := by
  intro u w h
  obtain ⟨ha,hb,hL,hM,ha3⟩ := bounds
  have haz : 0 < (a:ℤ) := by omega
  have hbz : 0 < (b:ℤ) := by omega
  have hu : 0 < u := by
    by_contra! neg
    have := mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg u)
    nlinarith only [this,h,hbz,mul_nonneg haz.le (sq_nonneg w)]
  obtain ⟨s,t,hp,hl,x,y,hd⟩ := minimum haz hbz hu h
  let p := (Q a u w s t).toNat
  have ep : Q a u w s t = p := (Int.toNat_of_nonneg hp.le).symm
  have pos : 0 < p := by omega
  have pl : p ≤ L := by
    rw [ep] at hl
    have lt : 3*p^2 ≤ a*b := by exact_mod_cast hl
    by_contra! ng
    have := Nat.mul_self_le_mul_self (show L+1 ≤ p by omega)
    nlinarith
  by_cases z : F a u w s t = 0
  · exact zero_sound haz h hd (by omega) z zc
  let f := (F a u w s t).natAbs
  let v := (W a u w s t).natAbs
  have fp : 0 < f := Int.natAbs_pos.mpr z
  have he : a*v^2+b*f^2=4*p^3 := by
    have hv : (a:ℤ)*(v:ℤ)^2+b*(f:ℤ)^2=4*(p:ℤ)^3 := by
      unfold f v
      rw [Int.natAbs_sq,Int.natAbs_sq,← ep]
      exact covariant h s t
    exact_mod_cast hv
  have fm : f ≤ M := by
    by_contra! hn
    have e1 := Nat.mul_le_mul_left b (Nat.pow_le_pow_left (show M+1 ≤ f by omega) 2)
    have e2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left pl 3)
    omega
  have fe : F a u w s t = (f:ℤ) ∨ F a u w s t = -(f:ℤ) := by
    unfold f
    omega
  obtain ⟨i,hi,e1,e2⟩ := orbit haz ha3 h ep fe cover
  obtain ⟨m,_,lok⟩ := sv i p f v (Nat.zero_le _) hi pos fp pl fm e1 e2 he
  exact local_sound h hd ep fe lok

end Adynatos
