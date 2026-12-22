import LocalForms
import CubicLift
import Windows

namespace Windows
open Adynatos.LocalForms Adynatos.CubicImage
set_option maxHeartbeats 3000000

/-- Only the square equation in Remaining has been relaxed. -/
def Passes (k : ℤ) (region : ℤ → ℤ → Prop) :=
  ∀ ms : List ℕ, (∀ m ∈ ms, 0<m) → ∀ L : ℕ,
    ∃ h u Q w v : ℤ, (L:ℤ)<h ∧ (L:ℤ)<u ∧ 32*u<12*h ∧
      3*u*Q=h^3-k ∧ u*(2*h+2*u)≤Q ∧ 2*h+3*u≤w ∧ 11*h<16*(w-(2*h+u)) ∧
      region h u ∧ w=2*h+u+2*v ∧ ∀ m ∈ ms,
        w^2 ≡ (2*h+u)^2+4*Q [ZMOD m] ∧ Q ≡ v*(2*h+u+v) [ZMOD m]

def Far (k h u : ℤ) := ¬ Inside k h u ∧ ∀ i : ℤ, u < |h-3*u*i^2|

def Both (k : ℤ) := Passes k (Inside k) ∧ Passes k (Far k)

private def Seed (k : ℤ) (m : ℕ) (h u : ℤ) :=
  ∃ Q w : ℤ, 3*u*Q=h^3-k ∧ w^2 ≡ (2*h+u)^2+4*Q [ZMOD m]

private theorem shift {k h u j : ℤ} {m : ℕ} (e : Seed k m h u) (dv : (m:ℤ) ∣ j) :
    Seed k m (h+3*u*j) u := by
  obtain ⟨Q,w,eq,sq⟩ := e
  have dj := Int.modEq_zero_iff_dvd.mpr dv
  have dh : h+3*u*j ≡ h [ZMOD m] := by simpa using (dj.mul_left (3*u)).add_left h
  let r := j*((h+3*u*j)^2+(h+3*u*j)*h+h^2)
  have dr : Q+r ≡ Q [ZMOD m] := by
    simpa [r] using (dj.mul_right ((h+3*u*j)^2+(h+3*u*j)*h+h^2)).add_left Q
  refine ⟨Q+r,w,?_,sq.trans ((((dh.mul_left 2).add_right u).pow 2).add (dr.mul_left 4)).symm⟩
  unfold r
  linear_combination eq

private theorem start {c z : ℤ} {m : ℕ} (hc : 0<c) (hm : 0<m)
    (e : Has (-9*c) (6*c) z c m) (L : ℕ) :
    ∃ h u : ℤ, (L:ℤ)<u ∧ Seed (3*c^2*z) m h u := by
  obtain ⟨x,y,sq⟩ := e
  obtain ⟨i,hi,eq,_⟩ := combine (Nat.coprime_one_right m) (by simpa) (-x) 0 (L+|z|+1)
  have it : -i ≡ x [ZMOD m] := by simpa using eq.neg
  have a : 0< i := by have := abs_nonneg z;omega
  have big : i≤c*i^3 := by
    have := one_le_pow₀ (show 1≤ i by omega) (n:=2)
    rw [pow_succ i 2]
    exact (le_mul_of_one_le_left a.le this).trans (le_mul_of_one_le_left (by positivity) hc)
  refine ⟨3*c*(-i),z-9*c*(-i)^3,?_, -c^2,y,by ring,?_⟩
  · nlinarith only [big,a,hi,neg_le_abs z,abs_nonneg z]
  apply sq.trans
  convert (((((it.pow 3).mul_left (-9*c)).add (it.mul_left (6*c))).add_right z).pow 2).symm.sub_right (4*c^2) using 1
  ring

private theorem outside {u n x : ℤ} (hu : 0<u) (hn : 0<n) (hx : |x|<n) (k : ℤ) :
    ¬ Inside k (x+3*u*(n^2+n)) u := by
  have un : n≤u*n := le_mul_of_one_le_left hn.le hu
  obtain ⟨lo,hi⟩ := abs_lt.mp hx
  rintro ⟨i,t,pi,pt,eq,small,_⟩
  have le : i≤n := by
    by_contra! h
    have : (n+1)^2≤ i^2 := by gcongr;omega
    nlinarith only [eq,hi,hu,un,hn,pt,mul_le_mul_of_nonneg_left this hu.le]
  have ord : i^2≤n^2 := by gcongr
  have large : u*n<t := by nlinarith only [eq,un,lo,hn,mul_le_mul_of_nonneg_left ord hu.le]
  nlinarith only [large,un,hn,hu,small,mul_le_mul_of_nonneg_left le hu.le,
    sq_nonneg (t+u-1)]

private theorem distance {u n x : ℤ} (hu : 0<u) (hn : 0<n) (hx : |x|<n) (i : ℤ) :
    u < |x+3*u*(n^2+n)-3*u*i^2| := by
  have un : n≤u*n := le_mul_of_one_le_left hn.le hu
  have nu : u≤u*n := le_mul_of_one_le_right hu.le hn
  obtain ⟨lo,hi⟩ := abs_lt.mp hx
  rcases le_or_gt |i| n with le|gt
  · have ord : |i|^2≤n^2 := by gcongr
    rw [sq_abs] at ord
    apply lt_of_lt_of_le _ (le_abs_self _)
    nlinarith only [lo,un,nu,hu,mul_le_mul_of_nonneg_left ord hu.le]
  have ord : (n+1)^2≤|i|^2 := by gcongr;omega
  rw [sq_abs] at ord
  apply lt_of_lt_of_le _ (neg_le_abs _)
  nlinarith only [hi,un,nu,hu,mul_le_mul_of_nonneg_left ord hu.le]

private theorem grow {u : ℤ} (hu : 0<u) {m : ℕ} (hm : 0<m) (A : ℤ) :
    ∃ n : ℤ, 0<n ∧ (m:ℤ)∣n ∧ A<n ∧ n≤u*n^2 := by
  obtain ⟨n,h,e,_⟩ := combine (Nat.coprime_one_right m) (by simpa) 0 0 (max A 0)
  have pos : 0<n := by omega
  have nn : n≤n^2 := by nlinarith
  exact ⟨n,pos,Int.modEq_zero_iff_dvd.mp e,by omega,
    nn.trans (le_mul_of_one_le_left (sq_nonneg n) hu)⟩

private theorem position {k u x : ℤ} {m : ℕ} (hm : 0<m) (hu : 0<u)
    (seed : Seed k m x u) (b : Bool) :
    ∃ h : ℤ, 4*u+|k|<h ∧ Seed k m h u ∧ (if b then Inside k h u else Far k h u) := by
  obtain ⟨n,hn,dn,big,le⟩ := grow hu hm (4*u+|k|+|x|)
  have hx : |x|<n := by have := abs_nonneg k;omega
  have high : 4*u+|k|<x+3*u*(n^2+n) := by
    nlinarith only [big,le,hn,neg_le_abs x,mul_pos hu hn]
  have st := shift seed (dvd_add (dvd_pow dn (by decide : 2≠0)) dn)
  cases b
  · exact ⟨_,high,st,show Far k _ u from ⟨outside hu hn hx k,distance hu hn hx⟩⟩
  let t := x+3*u*(n^2+n)
  obtain ⟨j,hj,dj,hb,lj⟩ := grow hu hm ((t+u)^2+|k|)
  have tj : (t+u)^2≤u*j := by
    have := le_mul_of_one_le_left hj.le hu
    have := abs_nonneg k
    omega
  refine ⟨t+3*u*j^2,?_,shift st (dvd_pow dj (by decide : 2≠0)),
    show Inside k (t+3*u*j^2) u from ⟨j,t,hj,?_,by ring,tj,?_⟩⟩
  · change 4*u+|k|<t at high
    exact high.trans (lt_add_of_pos_right _ (by positivity))
  · change 4*u+|k|<t at high
    have := abs_nonneg k
    omega
  have := sq_nonneg (t+u)
  omega

private theorem realize {M s Q y : ℤ} (sq : y^2 ≡ s^2+4*Q [ZMOD 4*M]) :
    ∃ v : ℤ, y=s+2*v ∧ Q ≡ v*(s+v) [ZMOD M] := by
  obtain ⟨r,eq⟩ := Int.modEq_iff_dvd.mp sq
  have two : (y-s)%2=0 := by
    have := Adynatos.Coupled.parity y
    have := Adynatos.Coupled.parity s
    rw [mul_assoc] at eq
    omega
  let v := (y-s)/2
  have e : y=s+2*v := by dsimp [v];omega
  rw [e] at eq
  refine ⟨v,e,Int.modEq_iff_dvd.mpr ⟨-r,?_⟩⟩
  nlinarith only [eq]

private theorem pass {c z : ℤ} (hc : 0<c)
    (all : ∀ m : ℕ, 0<m → Has (-9*c) (6*c) z c m) (b : Bool) :
    Passes (3*c^2*z) (fun h u => if b then Inside (3*c^2*z) h u else Far (3*c^2*z) h u) := by
  intro ms positive L
  let k := 3*c^2*z
  let m := 4*ms.prod
  have hm : 0<m := Nat.mul_pos (by decide) (productPos ms positive)
  obtain ⟨x,u,large,seed⟩ := start hc hm (all m hm) L
  have hu : 0<u := by omega
  obtain ⟨h,hh,⟨Q,y,eq,sq⟩,side⟩ := position hm hu seed b
  change 4*u+|k|<h at hh
  have ak := abs_nonneg k
  obtain ⟨w,hw,wy,_⟩ := combine (Nat.coprime_one_right m) (by simpa) y 0 (4*h+3*u)
  have ws := (wy.pow 2).trans sq
  have prod : (m:ℤ)=4*(ms.prod:ℤ) := by simp [m]
  rw [prod] at ws
  obtain ⟨v,wv,qv⟩ := realize ws
  refine ⟨h,u,Q,w,v,by omega,large,by omega,eq,?_,by omega,by omega,side,wv,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0<3*u by omega)
    rw [eq]
    suffices 3*u*(u*(2*h+2*u))≤h^3-|k| by exact this.trans (sub_le_sub_left (le_abs_self k) _)
    obtain ⟨r,hr,e⟩ : ∃ r : ℤ, 0≤r ∧ h=4*u+|k|+1+r :=
      ⟨h-(4*u+|k|+1),by omega,by omega⟩
    rw [e,←sub_nonneg]
    ring_nf
    positivity
  intro j mem
  have div := Int.ofNat_dvd.mpr (List.dvd_prod mem)
  exact ⟨ws.of_dvd (dvd_mul_of_dvd_right div 4),qv.of_dvd div⟩

theorem signs {k c z : ℤ} (hc : 0<c) (eq : k=3*c^2*z)
    (all : ∀ m : ℕ, 0<m → Has (-9*c) (6*c) z c m) : Both k ∧ Both (-k) := by
  subst k
  have neg : ∀ m : ℕ, 0<m → Has (-9*c) (6*c) (-z) c m := by
    intro m hm
    obtain ⟨x,y,h⟩ := all m hm
    exact ⟨-x,y,by convert h using 1;ring⟩
  rw [show -(3*c^2*z)=3*c^2*(-z) by ring]
  exact ⟨⟨pass hc all true,pass hc all false⟩,⟨pass hc neg true,pass hc neg false⟩⟩

end Windows
