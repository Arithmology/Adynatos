import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Adynatos.BinaryLocal
open Finset Polynomial
set_option maxHeartbeats 2600000
variable {p s : ℕ} [Fact p.Prime]

private theorem isCube (ps : p=3*s+1) {a : ZMod p} (h : a^s=1) :
    ∃ b : ZMod p, b^3=a := by
  have dv : (X^3-C a) ∣ (X^p-X : (ZMod p)[X]) := by
    have d := sub_dvd_pow_sub_pow (X^3) (C a) s
    rw [←pow_mul,←map_pow,h,map_one] at d
    rw [show (X^p-X : (ZMod p)[X])=(X^(3*s)-1)*X by
      conv_lhs => lhs; arg 2; rw [ps]
      rw [pow_succ]; ring]
    exact dvd_mul_of_dvd_left d _
  have nz : (X^p-X : (ZMod p)[X]) ≠ 0 := by
    intro e
    have t := congrArg natDegree (sub_eq_zero.mp e)
    simp only [natDegree_X_pow,natDegree_X] at t
    exact (Fact.out : p.Prime).ne_one t
  have split := (splits_X_pow_char_sub_X (ZMod p) p).of_dvd nz dv
  obtain ⟨x,hx⟩ := split.exists_eval_eq_zero (by
    intro e
    have t := congrArg (fun v : WithBot ℕ => v.unbotD 0) e
    change (X^3-C a).natDegree = 0 at t
    simp at t)
  exact ⟨x,by simpa [sub_eq_zero] using hx⟩

private theorem moment (ps : p=3*s+1) (a : ZMod p) {i n : ℕ}
    (hi : 0 < i) (le : i≤s) (hn : n=s ∨ n=2*s) :
    ∑ t : ZMod p, t^(3*(s-i))*(t^3+a)^n =
    -(a^(n-i)*(n.choose i : ZMod p)) - a^(n-(s+i))*(n.choose (s+i) : ZMod p) := by
  classical
  let f (j : ℕ) := (∑ t : ZMod p, t^(3*(s-i+j))) * (a^(n-j)*(n.choose j : ZMod p))
  have exp : (∑ t : ZMod p, t^(3*(s-i))*(t^3+a)^n) = ∑ j ∈ range (n+1), f j := by
    simp_rw [add_pow,Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    unfold f
    rw [sum_mul]
    apply sum_congr rfl
    intro t _
    rw [Nat.mul_add,pow_add,pow_mul t 3 j]
    ring
  have term (j : ℕ) (hj : j≤n) :
      f j = (if j=i then -(a^(n-i)*(n.choose i : ZMod p)) else 0) +
            (if j=s+i then -(a^(n-(s+i))*(n.choose (s+i) : ZMod p)) else 0) := by
    unfold f
    by_cases zero : 3*(s-i+j)=0
    · rw [FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card];omega)]
      simp [show j≠i by omega,show j≠s+i by omega]
    rw [FiniteField.sum_pow_of_ne_zero _ _ zero,ZMod.card,show p-1=3*s by omega]
    have iff : 3*s ∣ 3*(s-i+j) ↔ j=i ∨ j=s+i := by
      constructor
      · rintro ⟨m,hm⟩
        have m3 : m<3 := by
          by_contra! h
          have := Nat.mul_le_mul_left (3*s) h
          omega
        rcases (show m=0 ∨ m=1 ∨ m=2 by omega) with rfl|rfl|rfl <;> omega
      · rintro (rfl|rfl)
        · exact ⟨1,by omega⟩
        · exact ⟨2,by omega⟩
    simp only [iff]
    by_cases h : j=i
    · simp [h,show s≠0 by omega]
    by_cases g : j=s+i
    · simp [g,show s≠0 by omega]
    simp [h,g]
  rw [exp,Finset.sum_congr rfl (fun j hj => term j (by simpa using hj)),sum_add_distrib]
  rcases hn with rfl|rfl
  · simp [Nat.choose_eq_zero_of_lt (show n<n+i by omega),le]
  · simp [show s+i≤2*s by omega,show i≤2*s by omega,sub_eq_add_neg]

/-- A non-cube coset cannot contain a translate of all cubes when p>7.
Two moments of the translated cubic character force p to divide 21. -/
theorem large (ps : p=3*s+1) (big : 7<p) (a : ZMod p) :
    ∃ x y : ZMod p, x^3+y^3=a ∧ x≠0 := by
  by_cases ha : a=0
  · exact ⟨1,-1,by rw [ha]; ring, one_ne_zero⟩
  by_contra neg
  have none (t : ZMod p) : (t^3+a)^s ≠ 1 := by
    intro e
    obtain ⟨b,hb⟩ := isCube ps e
    have sol : b^3+(-t)^3=a := by rw [hb]; ring
    by_cases h : b=0
    · have h' : -t≠0 := by intro ht; rw [h,ht] at sol; apply ha; rw [←sol]; ring
      exact neg ⟨-t,b,by rw [add_comm]; exact sol,h'⟩
    exact neg ⟨b,-t,sol,h⟩
  have char (t : ZMod p) : (t^3+a)^s+(t^3+a)^(2*s)+1=0 := by
    have nz : t^3+a ≠ 0 := by
      intro h
      have u : (-t)^3+0^3=a := by linear_combination -h
      exact neg ⟨-t,0,u,fun ht => ha (by rw [←u,ht]; ring)⟩
    have h := ZMod.pow_card_sub_one_eq_one nz
    rw [show p-1=s*3 by omega,pow_mul] at h
    rw [mul_comm 2,pow_mul]
    apply (mul_eq_zero.mp (show ((t^3+a)^s-1)*((t^3+a)^s+((t^3+a)^s)^2+1)=0 by
      linear_combination h)).resolve_left (sub_ne_zero.mpr (none t))
  have relation (i : ℕ) (lo : 0 < i) (hi : i≤s) :
      a^(s-i)*(s.choose i : ZMod p) + a^(2*s-i)*((2*s).choose i : ZMod p) +
      a^(s-i)*((2*s).choose (s+i) : ZMod p) = 0 := by
    have h : ∑ t : ZMod p, t^(3*(s-i))*((t^3+a)^s+(t^3+a)^(2*s)+1)=0 := by
      simp [char]
    simp_rw [mul_add,mul_one,sum_add_distrib] at h
    rw [moment ps a lo hi (.inl rfl),moment ps a lo hi (.inr rfl),
        FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega),
        Nat.choose_eq_zero_of_lt (by omega : s<s+i),show 2*s-(s+i)=s-i by omega] at h
    push_cast at h
    linear_combination -h
  have full := relation s (by omega) le_rfl
  rw [show 2*s-s=s by omega,show s+s=2*s by omega] at full
  simp only [Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,one_mul] at full
  have one := relation 1 (by decide) (by omega)
  rw [show 2*s-1=s-1+s by omega,pow_add,Nat.choose_one_right,Nat.choose_one_right] at one
  push_cast at one
  have base : (s:ZMod p)+a^s*(2*s)+((2*s).choose (s+1) : ZMod p)=0 := by
    apply (mul_eq_zero.mp (show a^(s-1)*((s:ZMod p)+a^s*(2*s)+((2*s).choose (s+1) : ZMod p))=0 by
      linear_combination one)).resolve_left (pow_ne_zero _ ha)
  have bin := congrArg (fun u : ℕ => (u:ZMod p)) (Nat.choose_succ_right_eq (2*s) s)
  rw [show 2*s-s=s by omega] at bin
  push_cast at bin
  have nz : (s:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have rel : ((s:ZMod p)+1)*(a^s+2*(a^s)^2)-2=0 := by
    apply (mul_eq_zero.mp (show (s:ZMod p)*((s+1)*(a^s+2*(a^s)^2)-2)=0 by
      linear_combination (s+1)*a^s*base - a^s*bin - s*full)).resolve_left nz
  have field : 3*(s:ZMod p)+1=0 := by
    have e := congrArg (fun n : ℕ => (n:ZMod p)) ps
    simpa [ZMod.natCast_self] using e.symm
  have aa : a^s+(a^s)^2+1=0 := by
    simpa [show 2*s=s*2 by omega,pow_mul] using char 0
  have two : (2:ZMod p)≠0 := by
    have t : ((2:ℕ):ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using t
  have v : a^s+5=0 := by
    apply (mul_eq_zero.mp (show (2:ZMod p)*(a^s+5)=0 by
      linear_combination -3*rel + (a^s+2*(a^s)^2)*field + 4*aa)).resolve_left two
  have last : (21:ZMod p)=0 := by linear_combination aa - (a^s-4)*v
  have dd : p ∣ 3*7 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num; exact last)
  rcases (Fact.out : p.Prime).dvd_mul.mp dd with h|h <;>
    have := Nat.le_of_dvd (by decide) h <;> omega

/-- Lift one unit coordinate. When p=3 begin with precision 9 and
advance the root one power behind the congruence. -/
private theorem lift {x y a c f : ℤ} (cp : c ∣ (p:ℤ)) (cf : c*f=3)
    (u : ((f*x^2 : ℤ) : ZMod p) ≠ 0) (h : x^3+y^3 ≡ a [ZMOD c*p]) (n : ℕ) :
    ∃ b : ℤ, b^3+y^3 ≡ a [ZMOD c*(p:ℤ)^(n+1)] ∧ b ≡ x [ZMOD p] := by
  induction n with
  | zero => exact ⟨x,by simpa using h,Int.ModEq.refl _⟩
  | succ n ih =>
    obtain ⟨b,hb,eb⟩ := ih
    obtain ⟨q,hq⟩ := hb.dvd
    have ub : ((f*b^2 : ℤ) : ZMod p) ≠ 0 := by
      rwa [← (ZMod.intCast_eq_intCast_iff _ _ p).mpr ((eb.pow 2).mul_left f)] at u
    let d : ℤ := ((q : ZMod p)/((f*b^2 : ℤ) : ZMod p)).val
    have div : (p:ℤ) ∣ q-f*b^2*d := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul]
      unfold d
      rw [Int.cast_natCast,ZMod.natCast_zmod_val,mul_div_cancel₀ _ ub,sub_self]
    obtain ⟨e,he⟩ := div
    let r := (p:ℤ)^(n+1)
    have r0 : r=(p:ℤ)*p^n := pow_succ' _ _
    have rc : c ∣ r := dvd_trans cp ⟨_,r0⟩
    obtain ⟨v,hv⟩ := rc
    refine ⟨b+r*d,?_,Int.ModEq.trans ?_ eb⟩
    · rw [Int.modEq_iff_dvd,pow_succ _ (n+1),←mul_assoc]
      change c*r*p ∣ _
      change a-(b^3+y^3)=c*r*q at hq
      refine ⟨e - (p:ℤ)^n*d^2*(f*b+v*d),?_⟩
      linear_combination hq + c*r*he + b^2*r*d*cf + b*r^2*d^2*cf -
        r^2*d^3*hv - c*r*d^2*(f*b+v*d)*r0
    · exact Int.modEq_iff_dvd.mpr ⟨-((p:ℤ)^n*d),by rw [r0];ring⟩

def Has (a : ℤ) (m : ℕ) := ∃ x y : ℤ, x^3+y^3 ≡ a [ZMOD m]

def Good (a : ℤ) :=
  (∃ x y : ℤ, x^3+y^3 ≡ a [ZMOD 9] ∧ ¬ 3 ∣ x) ∧
  (∃ x y : ℤ, x^3+y^3 ≡ a [ZMOD 7] ∧ ¬ 7 ∣ x)

private theorem ordinary (np : p≠3) (a : ℤ) (good : Good a) :
    ∃ x y : ZMod p, x^3+y^3=a ∧ x≠0 := by
  by_cases h : p=7
  · subst p
    obtain ⟨x,y,e,hx⟩ := good.2
    exact ⟨x,y,by exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 7).mpr e,
      by rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd];exact hx⟩
  have hp := (Fact.out : p.Prime)
  have pd : p%3≠0 := by
    intro e
    exact np ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      (Nat.dvd_of_mod_eq_zero e)).symm
  by_cases e : p%3=1
  · exact large (s:=p/3) (by omega) (by have h2 := hp.two_le; have ne : p≠4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp); omega) _
  let b := (a:ZMod p)-1
  have eq : (b^(2*(p/3)+1))^3 = b := by
    rw [←pow_mul,show (2*(p/3)+1)*3=p-1+p by omega,pow_add,ZMod.pow_card]
    by_cases zero : b=0
    · rw [zero,mul_zero]
    rw [ZMod.pow_card_sub_one_eq_one zero,one_mul]
  exact ⟨1,_,by rw [eq]; unfold b;ring,one_ne_zero⟩

private theorem powers (a : ℤ) (g : Good a) (n : ℕ) : Has a (p^n) := by
  suffices Has a (p^(n+1)) by
    obtain ⟨x,y,h⟩ := this
    exact ⟨x,y,h.of_dvd (Int.ofNat_dvd.mpr (pow_dvd_pow _ (by omega)))⟩
  by_cases eq : p=3
  · subst p
    obtain ⟨x,y,e,hx⟩ := g.1
    have u : ((1*x^2 : ℤ) : ZMod 3) ≠ 0 := by
      rw [one_mul,Int.cast_pow]
      exact pow_ne_zero _ (by rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd];exact hx)
    obtain ⟨b,hb,_⟩ := lift (p:=3) (c:=3) (by decide) (by decide) u e n
    exact ⟨b,y,by push_cast;exact hb.of_mul_left _⟩
  obtain ⟨x,y,e,hx⟩ := ordinary eq a g
  have h3 : (3:ZMod p)≠0 := by
    have h : ¬ p ∣ 3 := fun dv => eq ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).mp dv)
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp h
  have u : ((3*(x.val:ℤ)^2 : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact mul_ne_zero h3 (pow_ne_zero _ hx)
  have sol : (x.val:ℤ)^3+(y.val:ℤ)^3 ≡ a [ZMOD (1:ℤ)*p] := by
    rw [one_mul,← ZMod.intCast_eq_intCast_iff]
    push_cast
    simpa only [ZMod.natCast_zmod_val] using e
  obtain ⟨b,hb,_⟩ := lift (p:=p) (c:=1) (one_dvd _) (by decide) u sol n
  exact ⟨b,y.val,by simpa using hb⟩

private theorem crt {m n : ℕ} (co : m.Coprime n) (hm : 1<m) (hn : 1<n) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD m] ∧ z ≡ y [ZMOD n] := by
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨w,wx,wy⟩ := Nat.chineseRemainder co (x : ZMod m).val (y : ZMod n).val
  refine ⟨w,?_,?_⟩
  · rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr wx).trans (ZMod.natCast_zmod_val _)
  · rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr wy).trans (ZMod.natCast_zmod_val _)

theorem allModuli {a : ℤ} (good : Good a) (m : ℕ) : 0<m → Has a m := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p n hp => have : Fact p.Prime := ⟨hp⟩; exact fun _ => powers a good n
  | coprime m n hm hn co a₁ a₂ =>
    intro _
    obtain ⟨x,y,h⟩ := a₁ (by omega)
    obtain ⟨u,v,e⟩ := a₂ (by omega)
    obtain ⟨b,bx,bu⟩ := crt co hm hn x u
    obtain ⟨d,dy,dv⟩ := crt co hm hn y v
    refine ⟨b,d,?_⟩
    rw [Nat.cast_mul]
    exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using co)).mp
      ⟨((bx.pow 3).add (dy.pow 3)).trans h,((bu.pow 3).add (dv.pow 3)).trans e⟩

end Adynatos.BinaryLocal
