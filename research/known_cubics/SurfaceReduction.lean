import SurfaceTransfer

namespace Check.Surface
open Adynatos.Pure
set_option maxHeartbeats 2600000
set_option maxRecDepth 35000

def X (h : ℤ) : T ℤ := ⟨-4-3*h,4+7*h,-1-3*h⟩
def Y (z k : ℤ) : T ℤ := ⟨z+k,-k,k⟩

private theorem parameters (x y z : ℤ) (eq : 5*x^3+9*y^3+10*z^3=12) :
    ∃ h j k : ℤ, y = 2+5*h ∧ h = 1+2*j ∧ x = z+3*k := by
  have reduced (p : ℕ) :
      5*(x:ZMod p)^3+9*(y:ZMod p)^3+10*(z:ZMod p)^3=12 := by
    simpa using congrArg (Int.castRingHom (ZMod p)) eq
  have m : (y:ZMod 5) = 2 :=
    (by decide +kernel : ∀ a b c : ZMod 5, 5*a^3+9*b^3+10*c^3=12 → b=2) _ _ _ (reduced 5)
  have parity : (4:ZMod 8)*(y-1) = 0 :=
    (by decide +kernel : ∀ a b c : ZMod 8, 5*a^3+9*b^3+10*c^3=12 → 4*(b-1)=0)
      _ _ _ (reduced 8)
  have three : (3:ZMod 9)*(x-z) = 0 :=
    (by decide +kernel : ∀ a b c : ZMod 9, 5*a^3+9*b^3+10*c^3=12 → 3*(a-c)=0)
      _ _ _ (reduced 9)
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (y-2) 5).mp (by push_cast;rw [m,sub_self])
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*(y-1)) 8).mp (by push_cast;exact parity)
  have f := (ZMod.intCast_zmod_eq_zero_iff_dvd (3*(x-z)) 9).mp (by push_cast;exact three)
  exact ⟨(y-2)/5,((y-2)/5-1)/2,(x-z)/3,by omega⟩

/-- An explicit integral combination of the three adjugate coordinates
is one, so primitivity is simultaneous at all primes. -/
theorem primitive (j : ℤ) : Simple 6 (X (1+2*j)) := by
  intro p hp h
  obtain ⟨v,hv⟩ := extract h
  let m := 80*j^2+121*j+46
  have id : ∀ u : T ℤ, u = adj 6 (X (1+2*j)) →
      u.c-m*(-7*u.a+3*u.b+18*u.c) = 1 := by
    rintro _ rfl
    simp only [m,X,adj]
    ring
  have dz : (p:ℤ) ∣ 1 := by
    refine ⟨v.c-m*(-7*v.a+3*v.b+18*v.c),?_⟩
    rw [← id (sc p v) hv.symm]
    simp only [sc]
    ring
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one dz)

theorem obstruction (h z k : ℤ) (eq : N 6 (X h) = N 2 (Y z k)) :
    six (X h) + two (Y z k) ≠ 0 := by
  let m := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
  have check : ∀ h z k : ZMod 9,
      N 6 ⟨-4-3*h,4+7*h,-1-3*h⟩ = N 2 ⟨z+k,-k,k⟩ →
      m ((-4-3*h)*((4+7*h)-(-1-3*h))-(4+7*h)^2) +
      readTwo (z+k-(-k)+k) (-k-2*k) k ≠ 0 := by decide +kernel
  have small := congrArg (Int.castRingHom (ZMod 9)) eq
  have H := check h z k (by simpa only [X,Y,Int.coe_castRingHom,redN,red,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_one] using small)
  simpa only [X,Y,six,two,map_sub,map_add,map_ofNat,map_mul,map_neg,map_one,map_pow,
    map_intCast,Int.cast_add,Int.cast_sub,Int.cast_ofNat,Int.cast_neg,Int.cast_one,
    Int.cast_mul] using H

theorem impossible (x y z : ℤ) (eq : 5*x^3+9*y^3+10*z^3=12) : False := by
  obtain ⟨h,j,k,rfl,hj,rfl⟩ := parameters x y z eq
  have same : N 6 (X h) = N 2 (Y z k) := by
    apply mul_left_cancel₀ (by decide : (15:ℤ) ≠ 0)
    simp only [N,X,Y]
    linear_combination -eq
  have cop : IsCoprime (N 6 (X h)) 3 := by
    refine ⟨-1,-25*h^3-30*h^2-12*h-1,?_⟩
    simp only [N,X]
    ring
  have nz : N 6 (X h) ≠ 0 := by
    intro e
    obtain ⟨a,b,c⟩ := cop
    rw [e,mul_zero] at c
    omega
  exact obstruction h z k same (cancellation nz cop (hj.symm ▸ primitive j) same)

end Check.Surface
