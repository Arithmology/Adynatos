import Balance
import Joint
namespace SignedCubes
open Adynatos
set_option maxHeartbeats 3000000

def Base (n t a b : ℤ) := Balanced [0,6] [-n,0,0,9] t a b
def Slice (k n j a b : ℤ) := Balanced [0,0,8*k] [-n,0,0,0,0,0,64*n*k^2] j a b

theorem cube3 (s : ℤ) : s^3 ≡ s [ZMOD 3] := by
  have h : every 3 (fun i => decide ((i:ℤ)^3%3=(i:ℤ)%3))=true := by decide +kernel
  have test := atIndex h (i:=(s%3).toNat) (by omega)
  rw [decide_eq_true_eq, Int.toNat_of_nonneg (by omega : 0≤s%3)] at test
  have m := Int.mod_modEq s 3
  exact ((m.pow 3).symm.trans (show (s%3)^3 ≡ s%3 [ZMOD 3] from test)).trans m

theorem forward {k n x y z : ℤ} (hk : k=3*n) (eq : x^3+y^3+z^3=k) :
    ∃ t : ℤ, x+y+z=3*t ∧ Base n t (-(y+z)) (-(x+z)) := by
  have dv : (3:ℤ) ∣ (x+y+z)^3 := by
    refine ⟨n+(x+y)*(y+z)*(z+x),?_⟩
    linear_combination eq+hk
  obtain ⟨t,ht⟩ := (cube3 _).dvd_iff.mp dv
  refine ⟨t,ht,?_⟩
  have bc : -(y+z)+ -(x+z)+t*6=x+y := by omega
  unfold Base Balanced
  simp only [evalPoly,mul_zero,add_zero,zero_add]
  rw [bc]
  apply Int.eq_of_mul_eq_mul_left (by decide : (3:ℤ)≠0)
  linear_combination -eq-hk+((x+y+z)^2+(x+y+z)*(3*t)+(3*t)^2)*ht

theorem reverse {k n t a b : ℤ} (hk : k=3*n) (h : Base n t a b) :
    (3*t+b)^3+(3*t+a)^3+(-(3*t+a+b))^3=k := by
  unfold Base Balanced at h
  simp only [evalPoly] at h
  linear_combination -3*h-hk

theorem sliceIff {k n j : ℤ} (hk : k=3*n) :
    (∃ x y z : ℤ, x^3+y^3+z^3=k ∧ x+y+z=k*(2*j)^2) ↔
    ∃ a b : ℤ, Slice k n j a b := by
  constructor
  · rintro ⟨x,y,z,eq,ss⟩
    obtain ⟨t,ht,base⟩ := forward hk eq
    refine ⟨-(y+z),-(x+z),?_⟩
    have te : t=4*n*j^2 := by
      apply Int.eq_of_mul_eq_mul_left (by decide : (3:ℤ)≠0)
      linear_combination ss-ht+4*j^2*hk
    unfold Slice Balanced
    unfold Base Balanced at base
    rw [te] at base
    rw [hk]
    simp only [evalPoly] at base ⊢
    linear_combination base
  · rintro ⟨a,b,h⟩
    let t := 4*n*j^2
    have base : Base n t a b := by
      unfold Slice Balanced at h
      rw [hk] at h
      unfold Base Balanced t
      simp only [evalPoly] at h ⊢
      linear_combination h
    exact ⟨3*t+b,3*t+a,-(3*t+a+b),reverse hk base,by unfold t; rw [hk];ring⟩

def JointResult (k n : ℤ) : Prop :=
  (HasSolution k ↔ ∃ t a b : ℤ, Base n t a b) ∧
  (∀ j : ℤ, (∃ x y z : ℤ, x^3+y^3+z^3=k ∧ x+y+z=k*(2*j)^2) ↔
    ∃ a b : ℤ, Slice k n j a b) ∧
  (∀ K s a b c, (K=k ∨ K= -k) → Split K s a b c → Restriction k K s a b c) ∧
  MustSplit k

theorem joint {k n : ℤ} (hk : k=3*n) (plan : Pilot k) (test : contentTest k=true)
    (win : window k 204=true) (ok : finiteAttachments k=true) : JointResult k n := by
  have res := certified plan test win
  refine ⟨⟨?_,?_⟩,fun _ => sliceIff hk,fun _ _ _ _ _ => restrict plan res,
    mustSplit plan res (by omega) ok⟩
  · rintro ⟨x,y,z,eq⟩
    obtain ⟨t,_,e⟩ := forward hk eq
    exact ⟨t,-(y+z),-(x+z),e⟩
  · rintro ⟨t,a,b,base⟩
    exact ⟨_,_,_,reverse hk base⟩

end SignedCubes
