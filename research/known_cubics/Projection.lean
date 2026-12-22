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

variable {d : ℤ} {f : T ℤ → ZMod 3}
private theorem stableCharacter (prod : ∀ a b, IsCoprime (N d (mul d a b)) 15 →
    f (mul d a b) = f a + f b) {u : T ℤ} (un : N d u = 1) (zero : f u = 0) :
    Stable d u (fun x => N d x = 1 ∧ f x ≠ 0) := by
  rintro x ⟨hx,nz⟩
  have n : N d (mul d x u) = 1 := by rw [mulNorm,hx,un,one_mul]
  refine ⟨n,?_⟩
  rw [prod x u (by rw [n]; exact isCoprime_one_left),zero,add_zero]
  exact nz

private theorem unitFromPositive (prod : ∀ a b, IsCoprime (N d (mul d a b)) 15 →
    f (mul d a b) = f a + f b) (test : ∀ a, N d a = 1 → f a = 0)
    (x : T ℤ) (hx : (N d x).natAbs = 1) : f x = 0 := by
  have sq : N d (mul d x x) = 1 := by
    rw [mulNorm]
    rcases (show N d x = 1 ∨ N d x = -1 by omega) with e|e <;> rw [e] <;> decide
  have z := test _ sq
  rw [prod _ _ (by rw [sq]; exact isCoprime_one_left)] at z
  exact (show ∀ a : ZMod 3, a+a=0 → a=0 by decide) _ z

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

namespace Adynatos.Pure
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

def proj (y z : ℤ) : T ℤ := ⟨4*z+5*y,2*z+2*y,z+y⟩

private lemma residues (q x y z : ℤ) (hq : q%9 = 8)
    (eq : 125*x^3 + 5*q*y^3 + 4*q*z^3 = 2) :
    x%3 = 2 ∧ y%3 = 2 ∧ z%3 = 1 := by
  have check : ∀ a b c : Fin 9, (125*(a.val:ℤ)^3 + 5*8*(b.val:ℤ)^3 +
        4*8*(c.val:ℤ)^3)%9 = 2 → a.val%3=2 ∧ b.val%3=2 ∧ c.val%3=1 := by decide +kernel
  let r (a : ℤ) : Fin 9 := ⟨(a%9).toNat,by omega⟩
  have e : (125*((r x).val:ℤ)^3 + 5*8*((r y).val:ℤ)^3 +
        4*8*((r z).val:ℤ)^3)%9 = 2 := by
    have reduce (u : ℤ) : ((r u).val:ℤ) = u%9 := by dsimp [r];omega
    rw [reduce,reduce,reduce]
    have m (a : ℤ) : a%9 ≡ a [ZMOD 9] := Int.emod_emod _ _
    have c := m q
    rw [hq] at c
    have H := ((((m x).pow 3).mul_left 125).add ((c.mul_left 5).mul ((m y).pow 3))).add
      ((c.mul_left 4).mul ((m z).pow 3))
    rw [eq] at H
    exact H
  have h := check _ _ _ e
  dsimp [r] at h
  omega

theorem projection {q x y z : ℤ} {u : T ℤ} (hq : q%9 = 8) (nu : N 10 u = q)
    (eq : 125*x^3 + 5*q*y^3 + 4*q*z^3 = 2) :
    let a : T ℤ := ⟨5*x,-1,0⟩
    let b := mul 10 (sc (-1) u) (proj y z)
    Simple 2 a ∧ N 2 a = N 10 b ∧ N 2 a ≠ 0 ∧ IsCoprime (N 2 a) 15 ∧
      left a = 1 ∧ right b = right u := by
  obtain ⟨hx,hy,hz⟩ := residues q x y z hq eq
  let a : T ℤ := ⟨5*x,-1,0⟩
  let b := mul 10 (sc (-1) u) (proj y z)
  have simple : Simple 2 a := by
    intro p hp h
    have : Fact p.Prime := ⟨hp⟩
    have c := congrArg T.c h
    simp [red,adj,a,emb] at c
  have norm : N 2 a = 125*x^3-2 := by simp [a,N];ring
  have same : N 2 a = N 10 b := by
    unfold b
    rw [norm,mulNorm,normSc,nu]
    simp only [N,proj]
    linear_combination eq
  have xt : ∃ t, x = 3*t+2 := ⟨x/3,by omega⟩
  obtain ⟨t,xt⟩ := xt
  have bez : 2*N 2 a + (-450*t^3-900*t^2-600*t-133)*15 = 1 := by
    rw [norm,xt]; ring
  have cop : IsCoprime (N 2 a) 15 := ⟨_,_,bez⟩
  have nz : N 2 a ≠ 0 := by intro z;rw [z] at bez;omega
  have l : left a = 1 := by
    simp only [left,a];push_cast;rw [show (5:ZMod 5)=0 by decide,zero_mul];decide
  have r : right (proj y z) = 0 := by
    have e : ((y:ZMod 3)+z)=0 := by
      rw [← Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨(y+z)/3,by omega⟩
    simp only [right,proj];push_cast
    rw [show (2:ZMod 3)*z+2*y=(y:ZMod 3)+z by linear_combination e,add_comm (z:ZMod 3) y,sub_self,mul_zero]
  have v : right (sc (-1) u) = right u := by simp [sc,right];ring
  refine ⟨simple,same,nz,cop,l,?_⟩
  rw [rightProd _ _ (same ▸ cop),v,r,add_zero]

theorem obstruction {q x y z : ℤ} {u : T ℤ} (hq : q%9 = 8) (nu : N 10 u = q)
    (conflict : 1 + right u ≠ 0)
    (eq : 125*x^3 + 5*q*y^3 + 4*q*z^3 = 2) :
    ∃ p : ℕ, p.Prime ∧ (p:ℤ) ∣ 125*x^3-2 ∧ ¬ Compatible 2 10 left right p := by
  obtain ⟨simple,same,nz,cop,l,r⟩ := projection hq nu eq
  by_contra! h
  have all := transfer leftRules rightRules nz cop simple same (by
    intro p hp dv
    apply h p hp
    rwa [show 125*x^3-2 = N 2 ⟨5*x,-1,0⟩ by simp [N];ring])
  rw [l,r] at all
  exact conflict all
end Adynatos.Pure

namespace Adynatos.Pure
theorem largePrime {n : ℕ} {a b : Rows}
    (certified : pairedTable 2 10 left right 15 n a b) {q x y z : ℤ} {u : T ℤ} (hq : q%9 = 8) (nu : N 10 u = q)
    (conflict : 1 + right u ≠ 0)
    (eq : 125*x^3 + 5*q*y^3 + 4*q*z^3 = 2) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p:ℤ) ∣ 125*x^3-2 ∧ ¬ Compatible 2 10 left right p := by
  obtain ⟨p,hp,dv,bad⟩ := obstruction hq nu conflict eq
  refine ⟨p,hp,?_,dv,bad⟩
  by_contra! h
  apply bad (verifyPairs _ _ certified hp _ h)
  intro ex
  have cop : IsCoprime (125*x^3-2) (15:ℤ) := by
    have H := (projection hq nu eq).2.2.2.1
    rwa [show 125*x^3-2 = N 2 ⟨5*x,-1,0⟩ by simp [N];ring]
  have dp : (p:ℤ) ∣ 15 := by exact_mod_cast ex
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (cop.isUnit_of_dvd' dv dp)

end Adynatos.Pure
