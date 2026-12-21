import ExactPartition
import Product

namespace SignedCubes.ExactTrial
open Adynatos Adynatos.ExactPartition

def Branch (K R s b : ℤ) :=
  ∃ q r : ℤ, 0≤q ∧ q≤3 ∧ s=q*b+r ∧ -b≤2*r ∧ 2*r<b ∧
    b ∣ r^3-K ∧ b≤|r^3-K| ∧ (∀ j : ℤ, R < |s-j*b|) ∧
    (∀ j : ℤ, -b≤2*(s-j*b) → 2*(s-j*b)<b → j=q)

def Step (K R : ℤ) :=
  ∀ s b a : ℤ, 30≤s → 0<a → a≤b → s^3-K=3*a*b*(a+b+2*s) → Branch K R s b

theorem branch {K R s b : ℤ} {f : Form} (hb : 0<b) (e : f.P=[-K,0,0,1])
    (h : Cell f 3 s b ∧ R < |offset s b|) : Branch K R s b := by
  obtain ⟨⟨lim,lo,hi,dv,size⟩,gap⟩ := h
  have p : evalPoly f.P (offset s b) = (offset s b)^3-K := by
    rw [e]; simp only [evalPoly]; ring
  rw [p] at dv size
  have bound : b≤|(offset s b)^3-K| := by rw [←Int.natCast_natAbs]; omega
  have eq : s=(index s b : ℤ)*b+offset s b := by unfold offset; ring
  exact ⟨_,_,by omega,by omega,eq,lo,hi,dv,bound,
    fun j => gap.trans_le (nearest hb lo hi eq j).1,fun j => (nearest hb lo hi eq j).2⟩

/-- All oriented solutions, including both choices of sign and both factor orders. -/
def Result (k R : ℤ) :=
  (∀ K x y u : ℤ, (K=k ∨ K= -k) → 0≤x → 0≤y → x^3+y^3-u^3=K →
    Branch K R (x+y-u) (max (u-x) (u-y))) ∧
  (HasSolution k ↔ ∃ K s a b : ℤ, (K=k ∨ K= -k) ∧ a≤b ∧
    Split K s a b (a+b+2*s) ∧ Branch K R s b)

theorem result {k R : ℤ} (plan : Pilot k) (win : window k 29=true)
    (pos : Step k R) (neg : Step (-k) R) : Result k R := by
  have step {K s a b c : ℤ} (sg : K=k ∨ K= -k) (sp : Split K s a b c) (le : a≤b) :
      Branch K R s b := by
    have low := outside plan win sg sp
    obtain ⟨_,ha,_,hc,he⟩ := sp
    rw [hc] at he
    have applyStep : Step K R := by
      rcases sg with rfl|e
      · exact pos
      · rwa [e]
    exact applyStep s b a (by omega) ha le (by linear_combination he)
  have each (K x y u : ℤ) (sg : K=k ∨ K= -k) (hx : 0≤x) (hy : 0≤y)
      (eq : x^3+y^3-u^3=K) : Branch K R (x+y-u) (max (u-x) (u-y)) := by
    rcases le_total (u-x) (u-y) with le|le
    · rw [max_eq_right le]
      exact step sg (splitCone (toCone plan sg hx hy eq)) le
    · rw [max_eq_left le,add_comm x y]
      exact step sg (splitCone (toCone plan sg hy hx (by rwa [add_comm]))) le
  refine ⟨each,?_,?_⟩
  · intro h
    obtain ⟨K,x,y,u,sg,hx,hy,eq⟩ := orient h
    have br := each K x y u sg hx hy eq
    obtain ⟨hs,ha,hb,hc,he⟩ := splitCone (toCone plan sg hx hy eq)
    rcases le_total (u-x) (u-y) with le|le
    · rw [max_eq_right le] at br
      exact ⟨K,x+y-u,u-x,u-y,sg,le,⟨hs,ha,hb,rfl,by rw [←hc]; exact he⟩,br⟩
    · rw [max_eq_left le] at br
      exact ⟨K,x+y-u,u-y,u-x,sg,le,⟨hs,hb,ha,rfl,by linear_combination he⟩,br⟩
  · rintro ⟨K,s,a,b,sg,_,sp,_⟩
    exact unsplit sg sp


/-- No finite band and divisor check alone can exhaust the projected pairs.
    The missing condition is the quadratic equation in a. -/
def Projection (k R : ℤ) :=
    ∃ s b : ℤ, 30≤s ∧ R<s ∧ R<b ∧ s<3*b ∧ Branch k R s b ∧
      b ∣ s^3-k ∧ 0<s^3-k ∧ s^3-k<3*b*b*(b+b+2*s)

theorem projection (k : ℤ) (hk : 0<k) (R : ℤ) : Projection k R := by
  let v := |R|+k+10
  have large : 10<v ∧ k<v ∧ R<v := by
    unfold v
    have := le_abs_self R
    have := abs_nonneg R
    omega
  let b := v^3+k
  let s := b-v
  have big : 4*v<b := by
    unfold b
    nlinarith only [hk,large.1,mul_nonneg (show 0≤v by omega) (show 0≤v^2-4 by nlinarith [large.1])]
  have hs : 30≤s ∧ v<s ∧ s<b := by unfold s; omega
  have hb : 0<b := by omega
  have e : s=1*b+(-v) := by unfold s;ring
  have rem : (-v)^3-k= -b := by unfold b;ring
  have near := nearest hb (by omega : -b≤2*(-v)) (by omega : 2*(-v)<b) e
  refine ⟨s,b,hs.1,by omega,by omega,by omega,?_,?_,?_,?_⟩
  · refine ⟨1,-v,by decide,by decide,e,by omega,by omega,?_,?_,?_,fun j => (near j).2⟩
    · rw [rem];simp
    · rw [rem,abs_neg,abs_of_pos hb]
    · intro j
      exact lt_of_lt_of_le (by rw [abs_neg]; exact large.2.2.trans_le (le_abs_self v)) (near j).1
  · refine ⟨b^2-3*b*v+3*v^2-1,?_⟩
    unfold s b
    ring
  · have := cubeMono (show v≤s by omega)
    unfold b at big
    omega
  · have := cubeMono hs.2.2.le
    nlinarith only [this,hk,show 0<b^3 by positivity,
      mul_nonneg (sq_nonneg b) (show 0≤s by omega)]

end SignedCubes.ExactTrial
