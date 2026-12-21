import Joint

namespace Adynatos.Offset
open Forced LocalForms
set_option maxHeartbeats 2600000

def survives (k : ℤ) (M r : ℕ) :=
  ∀ B : ℕ, ∃ z s : ℤ, B<z ∧ s<0 ∧ 0<s*(k-z^3) ∧
    (r:ℤ) ∣ s ∧ s ∣ k-z^3 ∧ |s|^3≤4*|k-z^3| ∧
    ∃ v, Godel.Model (test (k-z^3)) obs v ∧
      ∀ m : ℕ, 0<m → (v m).1+(v m).2 ≡ s [ZMOD M]

def Remaining (k : ℤ) (M d : ℕ) :=
  (∀ B : ℕ, ∃ r : ℕ, B<r ∧ PowerMap 3 r ∧ r ≡ 1 [MOD 3*M*d]) ∧
  ∀ r : ℕ, 0<r → PowerMap 3 r → r ≡ 1 [MOD 3*M*d] → survives k M r

/-- A seed with a unit second coordinate can be moved to arbitrarily
large z while keeping both exact divisibilities and the registered sum.
The modulus r is chosen before z. -/
theorem remaining {k M d : ℕ} (x y u w : ℤ) (pm : 0<M) (pd : 0<d)
    (div : (63:ℤ) ∣ M) (three : ¬3 ∣ y) (seven : ¬7 ∣ y)
    (iv : y^2*w ≡ 1 [ZMOD M]) (seed : x^3+y^3 ≡ (k:ℤ)-u^3 [ZMOD 3*M])
    (sum : x+y= -(d:ℤ)) (dv : (d:ℤ) ∣ (k:ℤ)-u^3) :
    Remaining k M d := by
  refine ⟨fun B => freshOne (by decide) (by decide) _ B (by positivity),?_⟩
  intro r pr map one B
  let L := 3*M*d
  have co : r.Coprime L := by
    change r%L=1%L at one
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,one]
    simp
  obtain ⟨t,ht⟩ := map.root k
  obtain ⟨z,hz,zt,zu⟩ := combine co (by unfold L; positivity) t u ((B:ℤ)+k+d*r)
  have dz : (r:ℤ) ∣ (k:ℤ)-z^3 := by
    have e := Int.natCast_modEq_iff.mpr ht
    rw [Nat.cast_pow] at e
    exact ((zt.pow 3).trans e).dvd
  have shift := (Int.ModEq.refl (k:ℤ)).sub (zu.pow 3)
  have ld : d ∣ L := dvd_mul_left _ _
  have small : (3:ℤ)*M ∣ (L:ℤ) := by
    exact_mod_cast (show 3*M ∣ L from dvd_mul_right _ _)
  have new := seed.trans (shift.of_dvd small).symm
  have hd : (d:ℤ) ∣ (k:ℤ)-z^3 := (shift.of_dvd (Int.ofNat_dvd.mpr ld)).dvd_iff.mpr dv
  have dr := (Nat.Coprime.of_dvd_right ld co).symm
  have all := Int.natCast_dvd.mpr (dr.mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp hd) (Int.natCast_dvd.mp dz))
  let s : ℤ := -(d:ℤ)*r
  have neg : s<0 := by unfold s; exact mul_neg_of_neg_of_pos (by omega) (by omega)
  have sz : |s|+(k:ℤ)<z := by rw [abs_of_neg neg]; unfold s; nlinarith
  have h : |s|^3+(k:ℤ)<z^3 := by
    have a := pow_le_pow_left₀ (abs_nonneg s) (show |s|≤z-k-1 by omega) 3
    have b : (0:ℤ)≤z-k-1 := by have := abs_nonneg s;omega
    have t : z=(z-k-1)+((k:ℤ)+1) := by ring
    apply lt_of_le_of_lt (add_le_add_left a (k:ℤ))
    conv_rhs => rw [t]
    nlinarith [mul_nonneg (sq_nonneg (z-k-1)) (by positivity : 0≤(k:ℤ)),
      mul_nonneg b (sq_nonneg (k:ℤ)),mul_nonneg b (by positivity : 0≤(k:ℤ)),
      pow_nonneg (by positivity : 0≤(k:ℤ)) 3]
  have n : (k:ℤ)-z^3<0 := by
    have : 0≤|s|^3 := by positivity
    omega
  have bd : |s|^3≤4*|(k:ℤ)-z^3| := by rw [abs_of_neg n];omega
  have pdx : (0:ℤ)<d*r := by positivity
  refine ⟨z,s,by omega,neg,mul_pos_of_neg_of_neg neg n, dvd_mul_left _ _,?_,bd,?_⟩
  · simpa only [s,neg_mul,neg_dvd,Nat.cast_mul] using all
  have good : BinaryLocal.Good ((k:ℤ)-z^3) := by
    rw [add_comm] at new
    exact ⟨⟨y,x,new.of_dvd (dvd_trans (by decide : (9:ℤ) ∣ 63)
      (dvd_mul_of_dvd_right div 3)),three⟩,⟨y,x,new.of_dvd
      (dvd_trans (by decide : (7:ℤ) ∣ 63) (dvd_mul_of_dvd_right div 3)),seven⟩⟩
  obtain ⟨v,hv⟩ := joint pm (dvd_trans (by decide : (3:ℤ) ∣ 63) div) iv new good
  refine ⟨v,⟨fun m p => (hv.1 m p).1,hv.2⟩,?_⟩
  intro m p
  have red : (r:ℤ) ≡ 1 [ZMOD M] := by
    have e : M ∣ 3*M*d := dvd_mul_of_dvd_left (dvd_mul_left _ _) d
    exact_mod_cast Int.natCast_modEq_iff.mpr (one.of_dvd e)
  apply ((hv.1 m p).2.1.add (hv.1 m p).2.2).trans
  rw [sum]
  simpa only [s,mul_one] using (red.mul_left (-(d:ℤ))).symm

end Adynatos.Offset
