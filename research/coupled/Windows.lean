import Coupled
import FactorBand

namespace Windows
open Adynatos.Coupled Adynatos.Refutation.Product
set_option maxHeartbeats 2500000

def Inside (k h u : ℤ) := ∃ n t : ℤ, 0<n ∧ 0≤t ∧ h=3*u*n^2+t ∧
  (t+u)^2≤u*n ∧ |k|≤u*n^2

/-- This premise is discharged by the discovered translation and square centre. -/
def Expansion (k : ℤ) := ∀ u t n : ℤ,
  Joint (3*u) (2*(3*u*n^2+t)+u) ((3*u*n^2+t)^3-k) →
  ∃ z : ℤ, 3*u*z=t^3-k ∧ ∃ w : ℤ,
    w^2=(6*u*n^3+3*(t+u)*n)^2+3*(t+u)^2*n^2+(2*t+u)^2+4*z

theorem excluded {k h u : ℤ} (exp : Expansion k) (hu : 0<u) (inside : Inside k h u)
    (joint : Joint (3*u) (2*h+u) (h^3-k)) : False := by
  obtain ⟨n,t,hn,ht,rfl,small,bound⟩ := inside
  obtain ⟨z,eq,w,sq⟩ := exp u t n joint
  have hn1 : 1≤n := hn
  have hu1 : 1≤u := hu
  have h1 : 1≤(t+u)^2 := one_le_pow₀ (by omega)
  have h2 : (2*t+u)^2≤4*(u*n) := by
    nlinarith only [small,mul_nonneg ht hu.le,sq_nonneg u]
  have h3 : t^3≤(u*n)^2 := by
    have le : t≤u*n := by nlinarith [mul_nonneg ht hu.le]
    have ss : t^2≤u*n := by nlinarith [mul_nonneg ht hu.le]
    rw [pow_succ t 2,pow_two (u*n)]
    exact mul_le_mul ss le ht (by positivity)
  have upper : 3*z≤u*n^2+n^2 := by
    apply le_of_mul_le_mul_left _ hu
    nlinarith only [eq,h3,neg_le_abs k,bound]
  have lower : -(n^2)≤3*z := by
    apply le_of_mul_le_mul_left _ hu
    nlinarith only [eq,le_abs_self k,bound,show 0≤t^3 by positivity]
  have nn : n≤n^2 := by nlinarith
  have nu : n^2≤u*n^2 := le_mul_of_one_le_left (by positivity) hu1
  have nv : u*n^2≤u*n^3 := by
    rw [pow_succ n 2,←mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hn1
  refine gap (p:=6*u*n^3+3*(t+u)*n) (w:=w) (by positivity) ?_ ?_
  · nlinarith only [sq,lower,sq_nonneg (2*t+u),mul_le_mul_of_nonneg_right h1 (sq_nonneg n),
      show 0<n^2 by positivity]
  nlinarith only [sq,upper,h2,nu,nv,mul_le_mul_of_nonneg_left nn hu.le,
    mul_le_mul_of_nonneg_right small (sq_nonneg n),show 0≤(t+u)*n by positivity,
    show 0≤u*n^3 by positivity]

def Remaining (k B : ℤ) := ∃ h u Q w : ℤ, B<h ∧ 0<u ∧ 32*u<12*h ∧
  3*u*Q=h^3-k ∧ u*(2*h+2*u)≤Q ∧ w^2=(2*h+u)^2+4*Q ∧
  2*h+3*u≤w ∧ 11*h<16*(w-(2*h+u)) ∧ ¬ Inside k h u

theorem restrict {k B h : ℤ} (exp : Expansion k) (hb : B<h)
    (band : Band 3 (2*h) (h^3-k) (11*h) (12*h) 32) : Remaining k B := by
  obtain ⟨u,v,hu,uv,hi,lo,eq,low,_⟩ := band
  have e : 3*u*(v*(v+(2*h+u)))=h^3-k := by rw [←eq];ring
  have sq : (2*h+u+2*v)^2=(2*h+u)^2+4*(v*(v+(2*h+u))) := by ring
  refine ⟨h,u,v*(v+(2*h+u)),2*h+u+2*v,hb,hu,hi,e,?_,sq,by omega,by omega,
    fun inside => excluded exp hu inside ⟨_,_,e,sq⟩⟩
  apply le_of_mul_le_mul_left _ (show 0<3*u by omega)
  rw [e]
  convert low using 1
  ring

end Windows
