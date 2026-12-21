import RootTrial
import RootObstruction

namespace SignedCubes.IsolatedTrial
open Adynatos.ExactPartition
set_option maxHeartbeats 3200000

def Excludes (K n d : ℤ) := ∀ a b s : ℤ, s^3-K=3*a*b*(a+b+2*s) →
  d ∣ b-n → d ∣ s → False

def Progression (K n P r : ℤ) := ∀ d : ℤ, 0<d → d%2=1 → d%P=r → Excludes K n d

def Shape (m n q : ℤ) :=
  (m=1 ∧ n=1 ∧ q=1) ∨ (m=2 ∧ n=1 ∧ q=2) ∨ (m=5 ∧ n=2 ∧ q=3) ∨
  (m=10 ∧ n=4 ∧ q=3)

def Cut (K m n q d s b j : ℤ) :=
  65536≤s ∧ b≤s ∧ 0<b ∧ -b≤2*(s-q*b) ∧ 2*(s-q*b)<b ∧
  (n*s-m*b)^3-n^3*K=j*b ∧ d ∣ b-n ∧ d ∣ s ∧
  ExactTrial.Branch K 32 s b ∧ RootTrial.Passes K s b ∧
  3*b ∣ s^3-K ∧ 101*(b+2*s)^2*(3*b)<10000*(s^3-K) ∧
  s^3-K<3*b*b*(b+b+2*s) ∧ ∀ a : ℤ, s^3-K≠3*a*b*(a+b+2*s)

theorem sizes {s b K : ℤ} (lo : -1000≤K) (hi : K≤1000)
    (hs : 65536≤s) (bs : b≤s) (sb : 5*s≤13*b) :
    101*(b+2*s)^2*(3*b)<10000*(s^3-K) ∧ s^3-K<3*b*b*(b+b+2*s) := by
  have hb : 100≤b := by omega
  have big := cubeMono hb
  have large := cubeMono hs
  constructor
  · have aux := pow_le_pow_left₀ (show 0≤b+2*s by omega) (show b+2*s≤3*s by omega) 2
    have le := mul_le_mul aux bs (by omega) (sq_nonneg _)
    nlinarith only [le,large,hi]
  · have a := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show 0≤5*s by omega) sb 2) (show 0≤s by omega)
    have c := mul_le_mul_of_nonneg_right sb (sq_nonneg b)
    nlinarith only [a,c,big,lo]

theorem branch {s b K q : ℤ} (lo : -1000≤K) (hi : K≤1000)
    (hb : 0<b) (hq : 1≤q) (maxq : q≤3)
    (low : -b≤2*(s-q*b)) (high : 2*(s-q*b)<b)
    (far : s-q*b< -32 ∨ 32<s-q*b) (dv : 3*b ∣ s^3-K) :
    ExactTrial.Branch K 32 s b := by
  let r := s-q*b
  have e : s=q*b+r := by unfold r;ring
  have near := nearest hb low high e
  have div : b ∣ r^3-K := by
    obtain ⟨u,eu⟩ := dv
    refine ⟨3*u-3*s^2*q+3*s*q^2*b-q^3*b^2,?_⟩
    unfold r
    linear_combination eu
  have nz : 0 < |r^3-K| := by
    apply abs_pos.mpr
    rcases far with h|h
    · have := cubeMono (show r≤ -32 by unfold r;omega)
      omega
    · have := cubeMono (show 32≤r by unfold r;omega)
      omega
  refine ⟨q,r,by omega,maxq,e,low,high,div,Int.le_of_dvd nz (by
    rcases abs_choice (r^3-K) with e|e <;> rw [e] <;> simp only [dvd_neg,div]),?_,fun i => (near i).2⟩
  intro i
  apply lt_of_lt_of_le _ (near i).1
  rcases far with h|h
  · exact lt_of_lt_of_le (by omega) (neg_le_abs _)
  · exact h.trans_le (le_abs_self _)

def B (K x z : ℤ) := 1+z*(3*x^2+3*x*(x^3-K)*z+(x^3-K)^2*z^2)
def T (K x z : ℤ) := x+(x^3-K)*z

theorem large {K x z : ℤ} (hi : K≤1000) (hx : 100≤x) (hz : 1≤z) :
    x<x^3-K ∧ x<T K x z ∧ 65536≤T K x z ∧ 100*T K x z≤B K x z := by
  let h := x^3-K
  have hx2 := pow_le_pow_left₀ (show (0:ℤ)≤100 by decide) hx 2
  have big : 1000*x≤h := by
    unfold h
    nlinarith only [mul_le_mul_of_nonneg_right hx2 (show 0≤x by omega),hx,hi]
  have ph : 0<h := by omega
  have le : h≤h*z := by nlinarith
  have lt : 0<h*z := by omega
  have pz : 0<z := by omega
  have px : 0<x := by omega
  change x<h ∧ x<x+h*z ∧ 65536≤x+h*z ∧ 100*(x+h*z)≤1+z*(3*x^2+3*x*h*z+h^2*z^2)
  refine ⟨by omega,by omega,by omega,?_⟩
  have mul := mul_le_mul_of_nonneg_right (show 200≤h*z by omega) lt.le
  have more := mul_le_mul_of_nonneg_right hz (sq_nonneg (h*z))
  nlinarith only [mul,more,show x≤h*z by omega,show 0≤z*(3*x^2+3*x*h*z) by positivity]

def Q (K m x z : ℤ) :=
  m^3*(B K x z)^2+3*m^2*(B K x z)*T K x z+3*m*(T K x z)^2+(x^3-K)

theorem cut {K m n q d x z : ℤ} (lo : -1000≤K) (hi : K≤1000)
    (shape : Shape m n q) (hx : 100≤x) (hz : 1≤z) (dx : d ∣ m+x) (dz : d ∣ z)
    (div : 3*n ∣ Q K m x z) (reject : Excludes K n d) :
    Cut K m n q d (m*B K x z+T K x z) (n*B K x z) (n^2*(x^3-K)) := by
  let u := B K x z
  let t := T K x z
  let s := m*u+t
  let b := n*u
  have t3 : t^3-K=(x^3-K)*u := by unfold t T u B; ring
  have e : s^3-K=u*Q K m x z := by
    change (m*u+t)^3-K=u*(m^3*u^2+3*m^2*u*t+3*m*t^2+(x^3-K))
    linear_combination t3
  have dv : 3*b ∣ s^3-K := by
    obtain ⟨v,hv⟩ := div
    refine ⟨v,?_⟩
    unfold b
    rw [e,hv]
    ring
  have db : d ∣ b-n := by
    obtain ⟨v,hv⟩ := dz
    refine ⟨n*v*(3*x^2+3*x*(x^3-K)*z+(x^3-K)^2*z^2),?_⟩
    unfold b u B
    rw [hv]; ring
  have ds : d ∣ s := by
    obtain ⟨v,hv⟩ := dz
    obtain ⟨w,hw⟩ := dx
    refine ⟨w+v*(m*(3*x^2+3*x*(x^3-K)*z+(x^3-K)^2*z^2)+x^3-K),?_⟩
    unfold s t T u B
    rw [hv]
    linear_combination hw
  obtain ⟨_,_,pt,ut⟩ := large hi hx hz
  change 65536≤t at pt
  change 100*t≤u at ut
  have bounds : 65536≤s ∧ b≤s ∧ 0<b ∧ 5*s≤13*b ∧ 1≤q ∧ q≤3 ∧
      -b≤2*(s-q*b) ∧ 2*(s-q*b)<b ∧ (s-q*b< -32 ∨ 32<s-q*b) := by
    unfold s b
    rcases shape with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
  obtain ⟨hs,bs,hb,sb,q1,q3,l,h,far⟩ := bounds
  obtain ⟨under,over⟩ := sizes lo hi hs bs sb
  refine ⟨hs,bs,hb,l,h,?_,db,ds,branch lo hi hb q1 q3 l h far dv,
    RootTrial.limitation hi hb hs (show b≤2*s by omega),dv,under,over,fun a eq => reject a b s eq db ds⟩
  change (n*(m*u+t)-m*(n*u))^3-n^3*K=n^2*(x^3-K)*(n*u)
  linear_combination n^3*t3

theorem divides {K m n x z : ℤ} (hz : 3*n ∣ z) (hx : 3*n ∣ (m+x)^3-K) :
    3*n ∣ Q K m x z := by
  have b : 1 ≡ B K x z [ZMOD 3*n] := by
    rw [Int.modEq_iff_dvd]
    unfold B
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left hz _
  have t : x ≡ T K x z [ZMOD 3*n] := by
    rw [Int.modEq_iff_dvd]
    unfold T
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right hz _
  have e : (m+x)^3-K ≡ Q K m x z [ZMOD 3*n] := by
    rw [show (m+x)^3-K=m^3*1^2+3*m^2*1*x+3*m*x^2+(x^3-K) by ring]
    exact ((((Int.ModEq.refl _).mul (b.pow 2)).add
      (((Int.ModEq.refl _).mul b).mul t)).add
      (((Int.ModEq.refl _).mul (t.pow 2)))).add (Int.ModEq.refl _)
  exact (dvd_sub_left (by exact hx)).mp (Int.modEq_iff_dvd.mp e)

def Family (K m n q P r : ℤ) :=
  Progression K n P r ∧
  (∀ d x z : ℤ, 0<d → d%2=1 → d%P=r → 100≤x → 1≤z → d ∣ m+x → d ∣ z →
    3*n ∣ Q K m x z → Cut K m n q d (m*B K x z+T K x z) (n*B K x z) (n^2*(x^3-K))) ∧
  (∀ M : ℤ, ∃ d s b j : ℤ, M<d ∧ M<b ∧ M<j ∧ d%P=r ∧ Cut K m n q d s b j)

theorem family {K m n q P r : ℤ} (lo : -1000≤K) (hi : K≤1000) (sh : Shape m n q)
    (even : P%2=0) (pr : 0<r) (rp : r<P) (odd : r%2=1)
    (np : 3*n ∣ P) (nz : 3*n ∣ 12) (nr : 3*n ∣ (r*(1200+K))^3-K)
    (ob : Progression K n P r) : Family K m n q P r := by
  refine ⟨ob,fun d x z hd ho hr hx hz dx dz dv => cut lo hi sh hx hz dx dz dv (ob d hd ho hr),?_⟩
  intro M
  let l := |M|+100
  let d := r+P*l
  let x := d*(1200+K)-m
  let z := 12*d
  have lp : 0<l := by unfold l; have := abs_nonneg M; omega
  have dl : l≤d := by unfold d; nlinarith
  have hd : 100≤d ∧ M<d := by unfold l at dl;have := le_abs_self M;have := abs_nonneg M;omega
  have dr : d%P=r := by
    unfold d
    rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt pr.le rp]
  have od : d%2=1 := by
    unfold d
    rw [Int.add_emod,Int.mul_emod,even,zero_mul,Int.zero_emod,odd]
    decide
  have mn : m≤10 ∧ 1≤n := by unfold Shape at sh; omega
  have xd : d≤x := by
    unfold x
    nlinarith only [mn.1,hd.1,mul_le_mul_of_nonneg_left lo (show 0≤d by omega)]
  have hx : 100≤x := by omega
  have hz : 1≤z := by unfold z;omega
  have dx : d ∣ m+x := ⟨1200+K,by unfold x;ring⟩
  have dz : d ∣ z := dvd_mul_left _ _
  have xm : r*(1200+K) ≡ m+x [ZMOD 3*n] := by
    rw [show m+x=d*(1200+K) by unfold x;ring]
    exact (show r ≡ d [ZMOD 3*n] by
      rw [Int.modEq_iff_dvd];unfold d;rw [add_sub_cancel_left];exact dvd_mul_of_dvd_left np _).mul
      (Int.ModEq.refl _)
  have dv := divides (dvd_mul_of_dvd_left nz d)
    ((dvd_sub_left nr).mp (Int.modEq_iff_dvd.mp ((xm.pow 3).sub (Int.ModEq.refl K))))
  have result := cut lo hi sh hx hz dx dz dv (ob d (by omega) od dr)
  obtain ⟨h,lt,_,ub⟩ := large hi hx hz
  have ub' := mul_le_mul_of_nonneg_right mn.2 (show 0≤B K x z by omega)
  have uj := mul_le_mul_of_nonneg_right (show 1≤n^2 by nlinarith [mn.2]) (show 0≤x^3-K by omega)
  exact ⟨d,_,_,_,hd.2,by omega,by omega,dr,result⟩

end SignedCubes.IsolatedTrial
