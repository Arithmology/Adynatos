import LocalPatch
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace Check.Patch
open Adynatos.LocalPatch Polynomial
set_option maxHeartbeats 2600000
local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def Chart (K : Type) [Field K] (a : K) :=
  {v : K × K × K // a*v.1^3+355*v.2.1^3+284*v.2.2^3 = 2}

/-- On the generic fibre, normalizing the second projective coordinate
to minus one leaves a factor of five in the first coordinate alone. -/
noncomputable def scale (K : Type) [Field K] [CharZero K] :
    Chart K 125 ≃ Chart K 1 where
  toFun x := ⟨(5*x.val.1,x.val.2),by
    change 1*(5*x.val.1)^3+355*x.val.2.1^3+284*x.val.2.2^3 = 2
    linear_combination x.property⟩
  invFun x := ⟨(x.val.1/5,x.val.2),by
    change 125*(x.val.1/5)^3+355*x.val.2.1^3+284*x.val.2.2^3 = 2
    rw [div_pow]
    linear_combination (norm := (field_simp;ring)) x.property⟩
  left_inv x := by
    apply Subtype.ext
    change (5*x.val.1/5,x.val.2) = x.val
    rw [mul_div_cancel_left₀ _ (by norm_num : (5:K) ≠ 0)]
  right_inv x := by
    apply Subtype.ext
    change (5*(x.val.1/5),x.val.2) = x.val
    rw [mul_div_cancel₀ _ (by norm_num : (5:K) ≠ 0)]

abbrev Point (p : Nat.Primes) := Chart ℚ_[p.val] 125

theorem rational : 125*(1/3:ℚ)^3+355*(-(1/3:ℚ))^3+284*(1/3:ℚ)^3 = 2 := by norm_num

def integral (p : Nat.Primes) (x : Point p) : Prop :=
  ‖x.val.1‖ ≤ 1 ∧ ‖x.val.2.1‖ ≤ 1 ∧ ‖x.val.2.2‖ ≤ 1

noncomputable def base (p : Nat.Primes) : Point p :=
  ⟨(1/3,-(1/3),1/3),by norm_num⟩

def bad (p : Nat.Primes) := p.val = 3

theorem away (p : Nat.Primes) (hp : ¬bad p) : integral p (base p) := by
  have n : ‖(3:ℚ_[p.val])‖ = 1 := by
    have co : p.val.Coprime 3 := p.property.coprime_iff_not_dvd.mpr (by
      intro div
      exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp div).elim p.property.ne_one hp)
    simpa using (Padic.norm_natCast_eq_one_iff.mpr co)
  simp [integral,base,n]

theorem cube : ∃ t : ℤ_[3], t^3 = 73 := by
  let f : ℤ[X] := 3*X^3+3*X^2+X-8
  have hf : f.aeval (-1 : ℤ_[3]) = ((-9:ℤ):ℤ_[3]) := by
    simp [f,map_ofNat]
    ring
  have hd : f.derivative.aeval (-1 : ℤ_[3]) = ((4:ℤ):ℤ_[3]) := by
    simp [f,Polynomial.derivative_mul,map_ofNat]
    ring
  have norm : ‖f.aeval (-1 : ℤ_[3])‖ < ‖f.derivative.aeval (-1 : ℤ_[3])‖^2 := by
    have unit : ‖((4:ℤ):ℤ_[3])‖ = 1 :=
      PadicInt.norm_intCast_eq_one_iff.mpr ⟨1,-1,by norm_num⟩
    rw [hf,hd,unit,one_pow]
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr (by decide)
  obtain ⟨t,ht,_⟩ := hensels_lemma norm
  refine ⟨1+3*t,?_⟩
  simp [f,map_ofNat] at ht
  linear_combination 9*ht

theorem near (p : Nat.Primes) (h : bad p) : ∃ q, integral p q := by
  obtain ⟨p,hp⟩ := p
  change p = 3 at h
  subst p
  obtain ⟨u,hu⟩ := cube
  have e : (u:ℚ_[3])^3 = 73 := by
    rw [← PadicInt.coe_pow,hu]
    simpa using (PadicInt.coe_natCast (p:=3) 73)
  have n : ‖(5:ℚ_[3])‖ = 1 := by
    simpa using (Padic.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 3 5))
  have small : ‖u‖ ≤ 1 := PadicInt.norm_le_one u
  refine ⟨⟨((u:ℚ_[3])/5,-1,1),?_⟩,?_⟩
  · change 125*((u:ℚ_[3])/5)^3+355*(-1:ℚ_[3])^3+284*1^3=2
    rw [div_pow,e]
    norm_num
  · simp [integral,norm_div,n,small]

theorem repair : ∃ Q, Repair base integral bad Q :=
  patch base integral bad away near

theorem sameValues :
    ∃ Q : ∀ p, Point p, (∀ p, integral p (Q p)) ∧ ∀ (Y : Type) (read : ∀ p, Point p → Y),
      (∀ p, bad p → ∀ u v, read p u = read p v) →
      (fun p => read p (Q p)) = (fun p => read p (base p)) := by
  obtain ⟨Q,h⟩ := repair
  exact ⟨Q,h.1,fun _ f c => preserves base integral bad Q h f c⟩
end Check.Patch
