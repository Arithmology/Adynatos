import Height
import Product

namespace SignedCubes
open Adynatos
set_option maxHeartbeats 3200000

def GlobalBound (k C : ℤ) := ∀ x y z : ℤ, x^3+y^3+z^3=k →
  ∀ (p e : ℕ) (m : ℤ), Nat.Prime p → 0<m →
    |(x+y)*(y+z)*(z+x)|=m*(p:ℤ)^e → |x+y+z|^3≤C*m^4

theorem globalBound {k C H u v R : ℤ} (plan : Pilot k) (test : contentTest k=true)
    (win : window k 204=true)
    (gap : ∀ s N K x t : ℤ, 205≤s → s^3-K=3*N → (K=k ∨ K= -k) →
      0<x → x≤s → t∣2*s+x → t^2∣N → t^2≤H*s*x^2)
    (hu : 0<u) (hv : 0<v) (cost : (u+v)*(u*(2^2*H)+v*(3^2*51))≤u*v*R)
    (small : 2^3≤C) (large : (4*2*3)^2*R≤C) : GlobalBound k C := by
  apply onSplit plan (fun s N => ∀ (p e : ℕ) (m : ℤ), Nat.Prime p → 0<m →
    N=m*(p:ℤ)^e → s^3≤C*m^4)
  intro K s a b c sg h p e m prime hm fac
  obtain ⟨hs,prior⟩ := distribute plan test win sg h
  have eq := h.2.2.2.2
  have low : s^3≤4*(a*b*c) := by
    have := cubeMono (show 205≤s by omega)
    have hk := plan.1
    norm_num at this
    omega
  exact height (shape plan test sg h) prime fac h.1 hm (by decide) (by decide) (by decide)
    (by omega) (by omega) low (prior p e m prime hm fac).1.le
    (fun x t => gap s _ K x t hs eq sg) hu hv cost small large

end SignedCubes
