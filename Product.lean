import Spread
import Cone

namespace SignedCubes
open Adynatos
set_option maxHeartbeats 3200000

def Split (K s a b c : ℤ) : Prop :=
  0<s ∧ 0<a ∧ 0<b ∧ c=a+b+2*s ∧ s^3-K=3*(a*b*c)

theorem splitCone {K x y u : ℤ} (h : Cone K x y u) :
    Split K (x+y-u) (u-x) (u-y) (x+y) := by
  obtain ⟨_,_,_,hx,hy,hu,eq⟩ := h
  exact ⟨by omega,by omega,by omega,by ring,by linear_combination eq⟩

theorem unsplit {k K s a b c : ℤ} (sg : K=k ∨ K= -k) (e : Split K s a b c) :
    HasSolution k := by
  apply unorient (x:=s+b) (y:=s+a) (u:=s+a+b) sg
  obtain ⟨_,_,_,hc,he⟩ := e
  rw [hc] at he
  linear_combination he

def tryFactor (k s a : ℤ) : Bool :=
  let n := s^3-k
  if n≤0 ∨ n%(3*a)≠0 then true
  else nonsq 1 ((2*s+a)^2+4*(n/(3*a)))

def window (k : ℤ) (B : ℕ) : Bool :=
  every B fun i =>
    if (((i:ℤ)+1)^3-k)%3≠0 ∧ (((i:ℤ)+1)^3+k)%3≠0 then true else
    every (i+11) fun j =>
      tryFactor k ((i:ℤ)+1) ((j:ℤ)+1) && tryFactor (-k) ((i:ℤ)+1) ((j:ℤ)+1)

theorem testFactor {K s a b c : ℤ} (h : Split K s a b c)
    (test : tryFactor K s a=true) : False := by
  obtain ⟨hs,ha,hb,hc,he⟩ := h
  have npos : 0<s^3-K := by rw [he,hc]; positivity
  have div : s^3-K=3*a*(b*c) := by linear_combination he
  have hm := Int.dvd_iff_emod_eq_zero.mp (Int.dvd_mul_right (3*a) (b*c))
  have ha3 : 3*a≠0 := by positivity
  unfold tryFactor at test
  dsimp only at test
  rw [ite_eq_right (by rw [div] at npos ⊢;omega),div,Int.mul_ediv_cancel_left _ ha3] at test
  apply nonsq_sound test (2*s+a+2*b)
  rw [hc]
  ring

theorem outside {K k s a b c : ℤ} {B : ℕ} (plan : Pilot k) (test : window k B=true)
    (sg : K=k ∨ K= -k) (h : Split K s a b c) : (B:ℤ)<s := by
  by_contra! hsmall
  have aux {x y : ℤ} (hxy : x≤y) (eq : Split K s x y c) : False := by
    obtain ⟨hs,hx,hy,hc,he⟩ := eq
    have low : 0<c := by omega
    have bd : x≤s+10 := by
      by_contra! big
      have hk := plan.1
      have first := cubeMono (show s+10≤x by omega)
      have kc : -1000<K := by omega
      have sec := mul_le_mul hxy (show x≤c by omega) hx.le hy.le
      have pos : 0≤x^3 := by positivity
      nlinarith only [first,he,kc,mul_le_mul_of_nonneg_left sec hx.le,pos,hs,sq_nonneg s]
    have row := atIndex test (i:=(s-1).toNat) (by omega)
    rw [Int.toNat_of_nonneg (by omega : 0≤s-1),sub_add_cancel,ite_eq_right (by omega)] at row
    have col := atIndex row (i:=(x-1).toNat) (by omega)
    rw [Int.toNat_of_nonneg (by omega : 0≤x-1),sub_add_cancel] at col
    obtain ⟨p,n⟩ := Bool.and_eq_true_iff.mp col
    apply testFactor (K:=K) (s:=s) (a:=x) (b:=y) (c:=c) ⟨hs,hx,hy,hc,he⟩
    rcases sg with eq|eq
    · rwa [eq]
    · rwa [eq]
  rcases le_total a b with le|le
  · exact aux le h
  · obtain ⟨hs,ha,hb,hc,he⟩ := h
    exact aux le ⟨hs,hb,ha,by omega,by linear_combination he⟩

def contentTest (k : ℤ) : Bool :=
  every 21 fun i => decide (i≤2 ∨ (8*k) % ((i:ℤ)^3) ≠ 0)

theorem shape {K k s a b c : ℤ} (plan : Pilot k) (test : contentTest k=true)
    (sg : K=k ∨ K= -k) (h : Split K s a b c) : Shape (2*s) 2 a b c := by
  obtain ⟨hs,ha,hb,hc,he⟩ := h
  refine ⟨ha,hb,by omega,Or.inr (Or.inr hc),?_⟩
  intro r hr da db dc
  have dv : r ∣ 2*s := by rw [show 2*s=c-(a+b) by omega];exact Int.dvd_sub dc (Int.dvd_add da db)
  obtain ⟨i,hi⟩ := da
  obtain ⟨j,hj⟩ := db
  obtain ⟨l,hl⟩ := dc
  have prod : a*b*c=r^3*(i*j*l) := by rw [hi,hj,hl]; ring
  have div : r^3 ∣ 8*K := by
    obtain ⟨q,hq⟩ := dv
    refine ⟨q^3-24*(i*j*l),?_⟩
    linear_combination -8*he + ((2*s)^2+2*s*(r*q)+(r*q)^2)*hq - 24*prod
  have ds : r^3 ∣ 8*k := by
    rcases sg with sg|sg
    · rwa [sg] at div
    · rw [sg,mul_neg] at div
      exact Int.dvd_neg.mp div
  have hk := plan.1
  have ub : r≤20 := by
    by_contra! hi'
    have low := cubeMono (show 21≤r by omega)
    have hh := Int.le_of_dvd (show 0<8*k by omega) ds
    norm_num at low
    omega
  have chk := atIndex test (i:=r.toNat) (by omega)
  rw [decide_eq_true_eq,Int.toNat_of_nonneg hr.le] at chk
  have := Int.dvd_iff_emod_eq_zero.mp ds
  omega

theorem dominance {s m : ℤ} (hm : 0<m) (hs : 51*m^2 ≤ s) :
    3*spreadLimit (2*s) 2 m + 1000 < s^3 := by
  have hh : m≤m^2 := by nlinarith
  have ls : 51≤s := by omega
  have a : 3*spreadLimit (2*s) 2 m ≤ 48*m^2*(s+m)^2 := by
    unfold spreadLimit
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg (s+m))]
  have b := mul_self_le_mul_self (show 0≤51*(s+m) by omega) (show 51*(s+m)≤52*s by omega)
  have c := mul_le_mul hs b (by positivity : 0≤51*(s+m)*(51*(s+m))) (show 0≤s by omega)
  have d := cubeMono ls
  nlinarith only [a,c,d]

def Distributed (s N : ℤ) := ∀ (p e : ℕ) (m : ℤ), Nat.Prime p → 0<m →
    N=m*(p:ℤ)^e → s<51*m^2 ∧ 2<m

theorem distribute {K k s a b c : ℤ} (plan : Pilot k) (test : contentTest k=true)
    (win : window k 204=true) (sg : K=k ∨ K= -k) (h : Split K s a b c) :
    204<s ∧ Distributed s (a*b*c) := by
  have ll : 204<s := outside plan win sg h
  have sh := shape plan test sg h
  have hk := plan.1
  have eq := h.2.2.2.2
  refine ⟨ll,?_⟩
  intro p e m prime hm fac
  have bound := spread sh (by omega) hm prime fac
  have hh : s<51*m^2 := by
    by_contra! hge
    have := dominance hm hge
    omega
  refine ⟨hh,?_⟩
  by_contra! low
  have : m^2≤4 := by nlinarith
  omega

/-- All exact constraints are retained, with a converse taking witnesses back to the input. -/
def Residual (k : ℤ) : Prop :=
  ∃ K s a b c : ℤ, (K=k ∨ K= -k) ∧ Split K s a b c ∧
    204<s ∧ Distributed s (a*b*c) ∧ OnlyOriginal c (c-s) (b-a) K

def TheoremFor (k : ℤ) : Prop :=
  (HasSolution k ↔ Residual k) ∧
  ∀ K x y u : ℤ, (K=k ∨ K= -k) → Cone K x y u →
    OnlyOriginal (x+y) u (x-y) K ∧
    204<x+y-u ∧ Distributed (x+y-u) ((u-x)*(u-y)*(x+y))

theorem mainResult {k : ℤ} (plan : Pilot k) (test : contentTest k=true)
    (win : window k 204=true) : TheoremFor k := by
  have hk := plan.1
  have step (K x y u : ℤ) (sg : K=k ∨ K= -k) (h : Cone K x y u) :=
    And.intro (forced (show K<1000 by omega) h) (distribute plan test win sg (splitCone h))
  refine ⟨⟨?_,?_⟩,step⟩
  · intro start
    obtain ⟨K,x,y,u,sg,h⟩ := normalize plan start
    obtain ⟨ri,lt,di⟩ := step K x y u sg h
    refine ⟨K,x+y-u,u-x,u-y,x+y,sg,splitCone h,lt,di,?_⟩
    rwa [show x+y-(x+y-u)=u by ring,show (u-y)-(u-x)=x-y by ring]
  · rintro ⟨K,s,a,b,c,sg,e,_⟩
    exact unsplit sg e

def FullResult (k : ℤ) := TheoremFor k ∧
  ∀ x y z : ℤ, x^3+y^3+z^3=k →
    204 < |x+y+z| ∧ Distributed |x+y+z| |(x+y)*(y+z)*(z+x)|

theorem onSplit {k : ℤ} (plan : Pilot k) (P : ℤ → ℤ → Prop)
    (step : ∀ K s a b c, (K=k ∨ K= -k) → Split K s a b c → P s (a*b*c)) :
    ∀ x y z : ℤ, x^3+y^3+z^3=k → P |x+y+z| |(x+y)*(y+z)*(z+x)| := by
  let R (s n : ℤ) := P |s| |n|
  have oriented {K x y u : ℤ} (sg : K=k ∨ K= -k) (hx : 0≤x) (hy : 0≤y)
      (eq : x^3+y^3-u^3=K) : R (x+y-u) ((u-x)*(u-y)*(x+y)) := by
    have cone := toCone plan sg hx hy eq
    have ans := step _ _ _ _ _ sg (splitCone cone)
    obtain ⟨_,_,_,xu,yu,uu,_⟩ := cone
    have ha : 0<u-x := by omega
    have hb : 0<u-y := by omega
    unfold R
    rw [abs_of_pos (by omega : 0<x+y-u),abs_of_nonneg (by positivity : 0≤(u-x)*(u-y)*(x+y))]
    exact ans
  have pair (x y z : ℤ) (eq : x^3+y^3+z^3=k) (h : (0≤x ∧ 0≤y) ∨ (x≤0 ∧ y≤0)) :
      R (x+y+z) ((x+y)*(y+z)*(z+x)) := by
    rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
    · have h' := oriented (K:=k) (Or.inl rfl) hx hy
        (by linear_combination eq : x^3+y^3-(-z)^3=k)
      rw [show x+y-(-z)=x+y+z by ring,show (-z-x)*(-z-y)*(x+y)=(x+y)*(y+z)*(z+x) by ring] at h'
      exact h'
    · have h' := oriented (K:=-k) (Or.inr rfl) (by omega : 0≤ -x) (by omega : 0≤ -y)
        (by linear_combination -eq : (-x)^3+(-y)^3-z^3= -k)
      rw [show -x+ -y-z= -(x+y+z) by ring,
        show (z- -x)*(z- -y)*(-x+ -y)= -((x+y)*(y+z)*(z+x)) by ring] at h'
      unfold R at h'
      rw [abs_neg,abs_neg] at h'
      exact h'
  intro x y z eq
  change R (x+y+z) ((x+y)*(y+z)*(z+x))
  by_cases xy : (0≤x ∧ 0≤y) ∨ (x≤0 ∧ y≤0)
  · exact pair x y z eq xy
  by_cases yz : (0≤y ∧ 0≤z) ∨ (y≤0 ∧ z≤0)
  · rw [show x+y+z=y+z+x by ring,show (x+y)*(y+z)*(z+x)=(y+z)*(z+x)*(x+y) by ring]
    exact pair y z x (by omega) yz
  rw [show x+y+z=z+x+y by ring,show (x+y)*(y+z)*(z+x)=(z+x)*(x+y)*(y+z) by ring]
  exact pair z x y (by omega) (by omega)

theorem certified {k : ℤ} (plan : Pilot k) (test : contentTest k=true)
    (win : window k 204=true) : FullResult k :=
  ⟨mainResult plan test win, onSplit plan (fun s N => 204<s ∧ Distributed s N)
    (fun _ _ _ _ _ sg h => distribute plan test win sg h)⟩

end SignedCubes
