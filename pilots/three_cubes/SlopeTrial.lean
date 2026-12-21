import Product
import RootSpacing

namespace SignedCubes.SlopeTrial
open Adynatos.RootSpacing
set_option maxHeartbeats 3200000

/-- The factor b and the coordinates may be negated together to make t nonnegative. -/
def Hit (m n K j t : ℤ) :=
  ∃ s a b : ℤ, b≠0 ∧ s^3-K=3*a*b*(a+b+2*s) ∧ t=n*s-m*b ∧ t^3-n^3*K=j*b

def residual (m n K j t y : ℤ) :=
  let R := t^3-n^3*K
  3*y^2+3*n*((n+2*m)*R+2*j*t)*y-
    n*(m^3*R^2+3*m^2*j*t*R+3*m*j^2*t^2+j^3)

theorem reduce {m n K j t : ℤ} (hit : Hit m n K j t) :
    ∃ y : ℤ, residual m n K j t y=0 := by
  obtain ⟨s,a,b,hb,eq,rfl,div⟩ := hit
  refine ⟨n^2*j*a,?_⟩
  unfold residual
  dsimp only
  rw [div]
  apply mul_left_cancel₀ hb
  linear_combination n*j^2*div-n^4*j^2*eq

theorem project {s a b K : ℤ} (m n : ℤ) (hb : b≠0) (eq : s^3-K=3*a*b*(a+b+2*s)) :
    ∃ j, Hit m n K j (n*s-m*b) := by
  refine ⟨3*n^3*a*(a+b+2*s)-m*(3*(n*s)^2-3*m*b*n*s+(m*b)^2),s,a,b,hb,eq,rfl,?_⟩
  linear_combination n^3*eq

def Covered (k : ℤ) :=
  ∀ K s a b c m n : ℤ, (K=k ∨ K= -k) → Split K s a b c →
    ∃ L j, (L=k ∨ L= -k) ∧ Hit m n L j |n*s-m*b|

theorem covered (k : ℤ) : Covered k := by
  rintro K s a b c m n sg ⟨_,_,hb,rfl,eq⟩
  rcases le_total 0 (n*s-m*b) with pos|neg
  · rw [abs_of_nonneg pos]
    obtain ⟨j,h⟩ := project (s:=s) (a:=a) (K:=K) m n hb.ne' (by linear_combination eq)
    exact ⟨K,j,sg,h⟩
  · rw [abs_of_nonpos neg,show -(n*s-m*b)=n*(-s)-m*(-b) by ring]
    obtain ⟨j,h⟩ := project (s:=-s) (a:=-a) (K:=-K) m n (neg_ne_zero.mpr hb.ne')
      (by linear_combination -eq)
    exact ⟨-K,j,by omega,h⟩

theorem complete {k : ℤ} (plan : Pilot k) :
    HasSolution k ↔ ∃ K s a b c, (K=k ∨ K= -k) ∧ Split K s a b c := by
  constructor
  · intro h
    obtain ⟨K,x,y,u,sg,hc⟩ := normalize plan h
    exact ⟨K,x+y-u,u-x,u-y,x+y,sg,splitCone hc⟩
  · rintro ⟨K,s,a,b,c,sg,sp⟩
    exact unsplit sg sp

end SignedCubes.SlopeTrial
