import PairedNorm
import PureRule

/-! The two characters used by the prime-parameter experiment.
The first factors through the quadratic component at 5. The second
measures the first derivative at the triple root modulo 3. -/

namespace Adynatos.Pure
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

def plane (x y : ZMod 5) : ZMod 3 :=
  if y = 0 ∨ x+y = 0 then 0 else if x = 0 ∨ x = y then 1 else 2

def left (x : T ℤ) := plane (x.a+x.c) (x.b+2*x.c)
def right (x : T ℤ) : ZMod 3 := (x.a+x.b+x.c)*(x.b-x.c : ZMod 3)

theorem leftProd (x y : T ℤ) (cop : IsCoprime (N 2 (mul 2 x y)) 15) :
    left (mul 2 x y) = left x + left y := by
  let A (z : T ℤ) : ZMod 5 := z.a+z.c
  let B (z : T ℤ) : ZMod 5 := z.b+2*z.c
  have formula : ∀ a b c : ZMod 5, a+c=0 → b+2*c=0 →
      a^3+2*b^3+2^2*c^3-3*2*a*b*c=0 := by decide +kernel
  have five : (5:ZMod 5) = 0 := by decide
  have ok (z : T ℤ) (dv : N 2 z ∣ N 2 (mul 2 x y)) : A z ≠ 0 ∨ B z ≠ 0 := by
    by_contra! h
    have u : ((N 2 z : ℤ) : ZMod 5) = 0 := by
      unfold N;push_cast;exact formula _ _ _ h.1 h.2
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp u
    have c := cop.of_isCoprime_of_dvd_left (dvd_trans d dv)
    obtain ⟨a,b,c⟩ := c
    norm_num at c
    omega
  have lemma5 : ∀ a b c d : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → (c ≠ 0 ∨ d ≠ 0) →
      plane (a*c+b*d) (a*d+b*c+2*b*d) = plane a b + plane c d := by decide +kernel
  have a : A (mul 2 x y) = A x*A y+B x*B y := by
    simp only [A,B,mul];push_cast
    linear_combination five * (-x.c*y.c)
  have b : B (mul 2 x y) = A x*B y+B x*A y+2*B x*B y := by
    simp only [A,B,mul];push_cast
    linear_combination five * (-x.b*y.c-x.c*y.b-2*x.c*y.c)
  change plane (A _) (B _) = _
  rw [a,b]
  exact lemma5 _ _ _ _ (ok x (by rw [mulNorm]; exact dvd_mul_right _ _))
    (ok y (by rw [mulNorm];exact dvd_mul_left _ _))

theorem rightProd (x y : T ℤ) (cop : IsCoprime (N 10 (mul 10 x y)) 15) :
    right (mul 10 x y) = right x + right y := by
  let A (z : T ℤ) : ZMod 3 := z.a+z.b+z.c
  let B (z : T ℤ) : ZMod 3 := z.b-z.c
  have ok (z : T ℤ) (dv : N 10 z ∣ N 10 (mul 10 x y)) : A z ≠ 0 := by
    intro h
    have u : ((N 10 z : ℤ) : ZMod 3) = 0 := by
      have form : ∀ a b c : ZMod 3, a+b+c = 0 → a^3+10*b^3+10^2*c^3-3*10*a*b*c = 0 := by decide
      unfold N;push_cast
      exact form _ _ _ h
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp u
    obtain ⟨a,b,c⟩ := cop.of_isCoprime_of_dvd_left (dvd_trans d dv)
    norm_num at c
    omega
  have a : A (mul 10 x y) = A x * A y := by
    simp only [A,mul];push_cast;rw [show (10:ZMod 3)=1 by decide];ring
  have b : B (mul 10 x y) = A x * B y + B x * A y := by
    simp only [A,B,mul];push_cast;rw [show (10:ZMod 3)=1 by decide]
    have three : (3:ZMod 3) = 0 := by decide
    linear_combination three * (x.c*y.c-x.b*y.b)
  have form : ∀ a b c d : ZMod 3, a ≠ 0 → c ≠ 0 →
      a*c*(a*d+b*c) = a*b+c*d := by decide
  change A (mul 10 x y) * B (mul 10 x y) = _
  rw [a,b]
  exact form _ _ _ _ (ok x (by rw [mulNorm];exact dvd_mul_right _ _))
    (ok y (by rw [mulNorm];exact dvd_mul_left _ _))
end Adynatos.Pure

namespace Adynatos.Pure
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

theorem leftRules : Rules 2 15 left := by
  refine ⟨leftProd,fun a _ => by simp [left,plane,emb],unitFromPositive leftProd ?_⟩
  intro x hx
  by_contra nz
  exact excludeOrbit (step:=1) (d:=2) (m:=1) (u:=⟨5,4,3⟩)
    (P:=fun y => N 2 y = 1 ∧ left y ≠ 0)
    (r:=12) (s:=2) (k:=9) (l:=3) (a:=2) (b:=2) (c:=2)
    (by decide) (by decide) (by decide) (stableCharacter leftProd (by decide) (by decide))
    (stableCharacter leftProd (by decide) (by decide)) (fun _ _ => one_dvd _) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) x hx ⟨hx,nz⟩

theorem rightRules : Rules 10 15 right := by
  refine ⟨rightProd,fun a _ => by simp [right,emb],unitFromPositive rightProd ?_⟩
  intro x hx
  by_contra nz
  exact excludeOrbit (step:=1) (d:=10) (m:=1) (u:=⟨181,84,39⟩)
    (P:=fun y => N 10 y = 1 ∧ right y ≠ 0)
    (r:=21) (s:=3) (k:=88) (l:=9) (a:=9) (b:=4) (c:=2)
    (by decide) (by decide) (by decide) (stableCharacter rightProd (by decide) (by decide))
    (stableCharacter rightProd (by decide) (by decide)) (fun _ _ => one_dvd _) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) x hx ⟨hx,nz⟩
end Adynatos.Pure
