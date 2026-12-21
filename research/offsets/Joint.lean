import Offset
import LocalForms

namespace Adynatos.Offset
open Forced LocalForms
set_option maxHeartbeats 2600000

/-- Preserve both specified residues. Starting the equation one factor
of three ahead absorbs the derivative of the cube. -/
theorem liftBlock {a x y V u : ℤ} (three : 3 ∣ V)
    (inv : y^2*u ≡ 1 [ZMOD V]) (seed : x^3+y^3 ≡ a [ZMOD 3*V]) (n : ℕ) :
    ∃ b : ℤ, b ≡ y [ZMOD V] ∧ x^3+b^3 ≡ a [ZMOD 3*V^(n+1)] := by
  induction n with
  | zero => exact ⟨y,Int.ModEq.refl _,by simpa using seed⟩
  | succ n ih =>
    obtain ⟨b,hb,h⟩ := ih
    let r := V^(n+1)
    have dvd : V ∣ r := dvd_pow_self V (by omega)
    obtain ⟨w,hw⟩ := dvd_trans three dvd
    obtain ⟨q,hq⟩ := h.dvd
    let e := u*q
    have corr : b^2*e ≡ q [ZMOD V] := by
      simpa only [e,mul_assoc,one_mul] using (((hb.pow 2).mul_right u).trans inv).mul_right q
    refine ⟨b+r*e,?_,?_⟩
    · exact Int.ModEq.trans (Int.modEq_iff_dvd.mpr (by
        rw [show b-(b+r*e)= -(r*e) by ring]
        exact dvd_neg.mpr (dvd_mul_of_dvd_left dvd _))) hb
    rw [Int.modEq_iff_dvd,pow_succ _ (n+1),←mul_assoc]
    change 3*r*V ∣ _
    have d : V ∣ (q-b^2*e)-r*(b*e^2+w*e^3) :=
      dvd_sub corr.dvd (dvd_mul_of_dvd_left dvd _)
    obtain ⟨k,hk⟩ := d
    refine ⟨k,?_⟩
    change a-(x^3+b^3)=3*r*q at hq
    linear_combination hq - r^2*e^3*hw + 3*r*hk

def pinned (a x y : ℤ) (V m : ℕ) (v : Pair) :=
  test a m v ∧ v.1 ≡ x [ZMOD V] ∧ v.2 ≡ y [ZMOD V]

theorem joint {a x y u : ℤ} {V : ℕ} (pos : 0<V) (three : (3:ℤ) ∣ V)
    (inv : y^2*u ≡ 1 [ZMOD V]) (seed : x^3+y^3 ≡ a [ZMOD 3*V])
    (good : BinaryLocal.Good a) : ∃ v, Godel.Model (pinned a x y V) obs v := by
  apply Godel.coherent
  intro j
  obtain ⟨m,l,n,split,co,_,dv⟩ := partition V j.factorial j.factorial_pos
  obtain ⟨s,t,loc⟩ := BinaryLocal.allModuli good m (Nat.pos_of_mul_pos_right
    (by rw [←split];exact j.factorial_pos : 0<m*l))
  obtain ⟨b,by',eq⟩ := liftBlock three inv seed n
  let W := V^(n+1)
  have vw : V ∣ W := dvd_pow_self V (by omega)
  have cw := co.pow_right (n+1)
  have pos' : 0<m*W := Nat.mul_pos (Nat.pos_of_mul_pos_right
    (by rw [←split];exact j.factorial_pos : 0<m*l)) (pow_pos pos _)
  obtain ⟨c,_,cs,cx⟩ := combine cw pos' s x 0
  obtain ⟨d,_,dt,db⟩ := combine cw pos' t b 0
  have far : x^3+b^3 ≡ a [ZMOD W] := by
    unfold W; rw [Nat.cast_pow]; exact eq.of_mul_left _
  have both : c^3+d^3 ≡ a [ZMOD (m:ℤ)*W] :=
    (Int.modEq_and_modEq_iff_modEq_mul (by simpa [W] using cw)).mp
      ⟨((cs.pow 3).add (dt.pow 3)).trans loc,((cx.pow 3).add (db.pow 3)).trans far⟩
  refine ⟨(c,d),?_⟩
  intro i hi le
  have div : i ∣ m*W := by
    apply dvd_trans (Nat.dvd_factorial hi le)
    rw [split]
    exact mul_dvd_mul_left m (dvd_trans dv (pow_dvd_pow V (by omega)))
  refine ⟨both.of_dvd ?_,cx.of_dvd (Int.ofNat_dvd.mpr vw),
    (db.of_dvd (Int.ofNat_dvd.mpr vw)).trans by'⟩
  exact_mod_cast div

/-- A large forced divisor can leave precisely one signed sum in range.
The residual still passes the original height test. -/
theorem forceSum {x y a s : ℤ} {r : ℕ} (map : PowerMap 3 r)
    (dvd : (r:ℤ) ∣ a) (sign : 0<s*a) (sr : |s|=r)
    (hi : 4*|a|<8*(r:ℤ)^3) (eq : x^3+y^3=a) : x+y=s := by
  have nz : a≠0 := by intro h;rw [h,mul_zero] at sign;omega
  have bd : Bound 3 4 := bound (m:=1) (by decide) (fun u v => 3*(u-v)^2)
    (by intros;positivity) (by intros;ring)
  obtain ⟨m,hm⟩ := (size (show Odd 3 by decide) map bd eq nz dvd).1
  have small := bd x y
  rw [eq] at small
  have h : |x+y|<2*r := by
    by_contra! h
    have le := pow_le_pow_left₀ (by positivity : 0≤2*(r:ℤ)) h 3
    rw [mul_pow] at le
    norm_num at le
    omega
  have rs : 0<(r:ℤ) := by have := abs_nonneg (x+y);omega
  rw [hm,abs_mul,abs_of_pos rs] at h
  have u : |m|<2 := by
    by_contra! bad
    nlinarith
  have f : a=(x+y)*(x^2-x*y+y^2) := by linear_combination -eq
  have same : 0<s*(x+y) := by
    rw [f,←mul_assoc] at sign
    by_contra! le
    exact sign.not_ge (mul_nonpos_of_nonpos_of_nonneg le (by nlinarith [sq_nonneg (x-y)]))
  have g : |x+y|=|s| := by
    have mn : m≠0 := by intro e;rw [hm,e,mul_zero,mul_zero] at same;omega
    rw [hm,abs_mul,sr,abs_of_pos rs,show |m|=1 by have := abs_pos.mpr mn;omega,mul_one]
  rcases abs_eq_abs.mp g with good|bad
  · exact good
  rw [bad] at same
  nlinarith [sq_nonneg s]


/-- Arithmetic hypotheses for evaluating the three symbols in the
special case x = 0, y = -z modulo D. The reciprocity law is external. -/
def SymbolInputs (k x y z D ε : ℤ) :=
  k=3*D ∧ 0<D ∧ (ε=1 ∨ ε= -1) ∧ k%9=(3*ε)%9 ∧
  x%3=ε%3 ∧ y%3=ε%3 ∧ z%3=ε%3 ∧
  x%D=0 ∧ (y+z)%D=0 ∧ y.natAbs.Coprime D.natAbs ∧
  (D^2-1)%3=0 ∧
  (ε*((y-x)/3)-(D^2-1)/3)%3=0 ∧
  (ε*((z-x)/3)-(D^2-1)/3)%3=0 ∧ (z-y)%9=0

def Example (k D ε x y z s : ℤ) (r q V : ℕ) :=
  SymbolInputs k x y z D ε ∧ V=27*k ∧ x+y=s ∧ |s|=r ∧
  x^3+y^3+z^3 ≡ k [ZMOD 81*k] ∧ (r:ℤ) ∣ k-z^3 ∧
  (r:ℤ)^3≤4*|k-z^3| ∧ 4*|k-z^3|<8*(r:ℤ)^3 ∧
  s ≡ k-z^3 [ZMOD 6] ∧ rejects q k z s ∧ (∃ v, Godel.Model (pinned (k-z^3) x y V) obs v) ∧
  (∀ a b : ℤ, a^3+b^3+z^3≠k)

theorem exampleOf {k D ε x y z s : ℤ} {r q V : ℕ} (u : ℤ) (map : PowerMap 3 r)
    (symbols : SymbolInputs k x y z D ε) (vk : (V:ℤ)=27*k)
    (sum : x+y=s) (sr : |s|=r) (e : x^3+y^3+z^3 ≡ k [ZMOD 81*k])
    (dv : (r:ℤ) ∣ k-z^3) (lo : (r:ℤ)^3≤4*|k-z^3|)
    (hi : 4*|k-z^3|<8*(r:ℤ)^3) (sg : 0<s*(k-z^3))
    (parity : s ≡ k-z^3 [ZMOD 6]) (rej : rejects q k z s) (qp : 0<q) (inv : y^2*u ≡ 1 [ZMOD V])
    (good : BinaryLocal.Good (k-z^3)) : Example k D ε x y z s r q V := by
  refine ⟨symbols,vk,sum,sr,e,dv,lo,hi,parity,rej,?_,?_⟩
  · have kp : 0<k := by have := symbols.1;have := symbols.2.1;omega
    refine joint (by omega) (by omega) inv ?_ good
    rw [vk,show (3:ℤ)*(27*k)=81*k by ring]
    have h := e.sub_right (z^3)
    rw [show x^3+y^3+z^3-z^3=x^3+y^3 by ring] at h
    exact h
  intro a b eq
  have sm := forceSum map dv sg sr hi (show a^3+b^3=k-z^3 by omega)
  exact rejects_sound (x:=a) (y:=b) qp rej (Int.ModEq.refl _) (Int.ModEq.refl _) (by rw [sm]) eq

end Adynatos.Offset
