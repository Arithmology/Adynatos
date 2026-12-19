import Survival
import CubesTrial

namespace ThreeCubes
set_option maxHeartbeats 3000000

/-- Here the cofactor test is applied to the required value of the product
    at the chosen total. The product equality itself is only tested modulo ms. -/
def Survives (k n : ℤ) := ∀ ms : List ℕ, (∀ m ∈ ms, 0<m) → ∀ L : ℕ,
    ∃ t a b : ℤ, (L:ℤ)<t ∧ (L:ℤ)<a ∧ (L:ℤ)<b ∧
      (∀ m ∈ ms, a*b*(a+b+6*t) ≡ 9*t^3-n [ZMOD (m:ℤ)] ∧
        (3*t+b)^3+(3*t+a)^3+(-(3*t+a+b))^3 ≡ k [ZMOD (m:ℤ)]) ∧
      (∀ (p e : ℕ) (m : ℤ), Nat.Prime p → 0<m → 9*t^3-n=m*(p:ℤ)^e → (3*t)^3≤m^4)

theorem survives {k n : ℤ} (hk : k=3*n) (passes : Passes k n) : Survives k n := by
  intro ms positive L
  let r : ℤ := ms.prod
  let R := 3*r
  have hr : 0<r := by unfold r; exact_mod_cast Adynatos.LocalForms.productPos ms positive
  have hR : 0<R := by unfold R; positivity
  let D := 1+27*R^3*k^2
  have hd : 1≤D := le_add_of_nonneg_right (by positivity)
  obtain ⟨t,a,b,ht,ha,hb,sol⟩ :=
    passes ms positive (L+k.natAbs+2+((3*(R+1))^4).natAbs)
  let w := 3*D*t
  have tp : 0<t := by omega
  have tw : t≤w := by unfold w; nlinarith
  have wp : 0<w := tp.trans_le tw
  have size : w≤w^3-k := by
    have hh := mul_le_mul_of_nonneg_left (show 2≤w^2 by nlinarith) wp.le
    nlinarith only [hh,show k≤w by omega]
  let W := w^3-k
  let T := D*t+r*W
  have big : (3*(R+1))^4≤w := by omega
  have test := Adynatos.shiftedCubic (A:=3) hR wp size big
    (by exact ⟨3*t,by unfold w D; ring⟩)
  have wt : w+R*(w^3-k)=3*T := by unfold T W w R; ring
  have lt : (L:ℤ)<T := by
    have pos := mul_pos hR (wp.trans_le size)
    unfold w at wt
    have dt := mul_le_mul_of_nonneg_right hd tp.le
    unfold w at pos
    linarith only [pos,wt,dt,show (L:ℤ)<t by omega]
  refine ⟨T,a,b,lt,by omega,by omega,?_,?_⟩
  · intro m mem
    have dv : (m:ℤ) ∣ r := Int.ofNat_dvd.mpr (List.dvd_prod mem)
    have shift : T ≡ t [ZMOD (m:ℤ)] := by
      apply Int.ModEq.of_dvd dv
      exact Int.modEq_iff_dvd.mpr ⟨-27*27*r^2*k^2*t-W, by unfold T D R; ring⟩
    have eq := (sol m mem).1
    have move := ((shift.mul_left 6).add_left (a+b)).mul_left (a*b)
    have out := (move.trans eq).trans (((shift.pow 3).mul_left 9).sub_right n).symm
    refine ⟨out,?_⟩
    rw [identity,hk]
    apply Int.ModEq.mul_left
    unfold form
    have sub := (Int.ModEq.refl (9*T^3)).sub out
    rwa [sub_sub_cancel] at sub
  · intro p e m prime hm fac
    rw [←wt]
    apply test p e m prime hm
    rw [wt]
    linear_combination 3*fac-hk

end ThreeCubes
