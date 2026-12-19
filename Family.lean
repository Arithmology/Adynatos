import Cubic
import Diagnostic
namespace SignedCubes
open Adynatos
set_option maxHeartbeats 3000000

theorem limits {d v k s H V : ℤ} (pd : 0 < d) (hp : 2 ≤ H) (pv : 0 ≤ V)
    (wide : -4*k < 2*H^2) (high : 3456*k^2 < 115*H^3)
    (short : H^2+4*|k| < 9*(V+1)^4)
    (h : 9*d*v^4 ≤ d^3-4*k) (noncube : v^3+k ≠ 0)
    (he : d^4-(s*v)^2=4*d*(v^3+k)) :
    d < H ∧ -V ≤ v ∧ v ≤ V := by
  have lt : d < H := by
    by_contra! hbig
    have big : 2 ≤ d := by omega
    have Hpos : 0 ≤ H := by omega
    have small : 3*v^2 ≤ d := by
      by_contra! large
      have le : d+1 ≤ 3*v^2 := by omega
      have hq := mul_self_le_mul_self (show 0 ≤ d+1 by omega) le
      nlinarith only [wide,pd,h,mul_le_mul_of_nonneg_left hq pd.le,mul_self_le_mul_self Hpos hbig]
    have gp := quarticGap big he noncube
    have cv := pow_le_pow_left₀ (show 0 ≤ 3*v^2 by positivity) small 3
    have cd := pow_le_pow_left₀ Hpos hbig 3
    nlinarith only [gp,cv,cd,high,sq_nonneg (v^3-k)]
  have he' : 9*v^4 ≤ d^2+4*|k| := by
    apply le_of_mul_le_mul_left _ pd
    have ha := neg_le_abs k
    have hh := mul_nonneg (show 0 ≤ d-1 by omega) (abs_nonneg k)
    nlinarith only [h,ha,hh]
  have lt4 : v^4 < (V+1)^4 := by
    nlinarith only [short,he',mul_self_le_mul_self pd.le lt.le]
  have abs : |v| < V+1 := by
    by_contra! ge
    have hq := pow_le_pow_left₀ (show 0 ≤ V+1 by omega) ge 4
    rw [show |v|^4=v^4 by linear_combination (|v|^2+v^2)*absSquared v] at hq
    omega
  have := le_abs_self v
  have := neg_le_abs v
  omega

def cell (k d v : ℤ) : Bool :=
  if v=0 then true else
  let c := d^3-4*k-v^3
  let a := 3*v^2
  if c%a ≠ 0 then true else
  let u := c/a
  if (u^3+k)%d ≠ 0 then true else
  nonsq 1 (3*d*(u-v))

def box (k : ℤ) (H V : ℕ) : Bool :=
  every (H-1) fun i => every (2*V+1) fun j => cell k ((i:ℤ)+1) ((j:ℤ)-V)

theorem cell_sound {k d v u s : ℤ} (nv : v≠0) (hd : d ∣ u^3+k)
    (hu : d^3-4*k=v^2*(3*u+v)) (hs : s^2=3*d*(u-v))
    (ok : cell k d v = true) : False := by
  have hh : d^3-4*k-v^3=3*v^2*u := by linear_combination hu
  have ha : 3*v^2≠0 := by positivity
  have hm := Int.dvd_iff_emod_eq_zero.mp (Int.dvd_mul_right (3*v^2) u)
  have he := Int.dvd_iff_emod_eq_zero.mp hd
  simp [cell,nv,hh,hm,Int.mul_ediv_cancel_left _ ha,he] at ok
  exact nonsq_sound ok s (by simpa using hs)

theorem box_sound {k d v : ℤ} {H V : ℕ} (pd : 0<d) (ok : box k H V = true)
    (lim : d < H ∧ -(V:ℤ) ≤ v ∧ v ≤ V) : cell k d v = true := by
  have row := atIndex ok (i := (d-1).toNat) (by omega)
  have col := atIndex row (i := (v+V).toNat) (by omega)
  simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ d-1),Int.toNat_of_nonneg (by omega : 0 ≤ v+V),
    sub_add_cancel, add_sub_cancel_right] using col

def checked (k : ℤ) (H V : ℕ) : Prop :=
  2 ≤ H ∧ -4*k < 2*(H:ℤ)^2 ∧ 3456*k^2 < 115*(H:ℤ)^3 ∧
  (H:ℤ)^2+4*|k| < 9*((V:ℤ)+1)^4 ∧
  direct 0 (-k) 1 3 9 = true ∧ box k H V = true

instance (k : ℤ) (H V : ℕ) : Decidable (checked k H V) := by
  unfold checked
  infer_instance

theorem noCube {k : ℤ} {H V : ℕ} (ok : checked k H V) (x : ℤ) : x^3+k ≠ 0 := by
  intro h
  have hh := direct_sound (a:=0) (b:=-k) (c:=1) (n:=3) (m:=9)
    (by decide) ok.2.2.2.2.1 x 0
  apply hh
  linear_combination -h

/-- The excluded branch includes every primitive direction satisfying the reduction bound. -/
theorem deny {k : ℤ} {H V : ℕ} (ok : checked k H V) {d u w s t r l : ℤ} (pd : 0<d)
    (eq : (3*d)*w^2+(d^3-4*k)=4*u^3) (div : d ∣ u^3+k)
    (det : s*l-t*r=1) (pos : 0 < Q (3*d) u w s t)
    (bd : 3*(Q (3*d) u w s t)^2 ≤ (3*d)*(d^3-4*k)) :
    F (3*d) u w s t ≠ 0 := by
  intro hf
  obtain ⟨v,hq,hu,hs⟩ := zeroParam (by omega : 0<3*d) eq det hf
  rw [hq] at pos bd
  have nv : v ≠ 0 := by intro hv; simp [hv] at pos
  have hh : 9*d*v^4 ≤ d^3-4*k := by
    apply le_of_mul_le_mul_left _ (show 0<3*d by omega)
    linarith only [bd]
  have gap : d^4-(s*v)^2=4*d*(v^3+k) := by
    linear_combination d*hu-v^2*hs
  have lim := limits (H:=H) (V:=V) pd (by have := ok.1; omega) (by omega) ok.2.1
    ok.2.2.1 ok.2.2.2.1 hh (noCube ok v) gap
  exact cell_sound nv div hu hs (box_sound pd ok.2.2.2.2.2 lim)

def Compatible (d k u w s t : ℤ) : Prop :=
  d ∣ u^3+k ∧ Q (3*d) u w s t ≡ u*s^2 [ZMOD 3*d] ∧
  F (3*d) u w s t ≡ -s^3 [ZMOD 9*d] ∧
  ∀ j : ℤ, j^2 ∣ d → F (3*d) u w s t ≠ 2*j^3

theorem compatible {k : ℤ} {H V : ℕ} (ok : checked k H V) {d u : ℤ} (div : d ∣ u^3+k)
    (w s t : ℤ) : Compatible d k u w s t := by
  have l := linked (d:=d) (u:=u) (w:=w) (s:=s) (t:=t)
  refine ⟨div,l.1,l.2,?_⟩
  intro j hj
  obtain ⟨n,hn⟩ := hj
  rw [mul_comm] at hn
  rw [hn] at div ⊢
  exact noLift ok.2.2.2.2.1 div

def ReductionSurvives (d u w k : ℤ) : Prop :=
  ∃ s t r l : ℤ, s*l-t*r=1 ∧ 0 < Q (3*d) u w s t ∧
    3*(Q (3*d) u w s t)^2 ≤ (3*d)*(d^3-4*k) ∧ F (3*d) u w s t ≠ 0 ∧
    Compatible d k u w s t ∧
    (3*d)*(W (3*d) u w s t)^2+(d^3-4*k)*(F (3*d) u w s t)^2 = 4*(Q (3*d) u w s t)^3

theorem transfer {k : ℤ} {H V : ℕ} (ok : checked k H V) {x y z : ℤ}
    (eq : x^3+y^3+z^3=k) (pd : 0<x+y) :
    (∀ s t r l : ℤ, s*l-t*r=1 → 0 < Q (3*(x+y)) (-z) (x-y) s t →
      3*(Q (3*(x+y)) (-z) (x-y) s t)^2 ≤ (3*(x+y))*((x+y)^3-4*k) →
      F (3*(x+y)) (-z) (x-y) s t ≠ 0) ∧
    (0 < (x+y)^3-4*k → ReductionSurvives (x+y) (-z) (x-y) k) := by
  have h : 3*(x+y)*(x-y)^2+((x+y)^3-4*k)=4*(-z)^3 := by linear_combination 4*eq
  have dv : x+y ∣ (-z)^3+k := by
    refine ⟨x^2-x*y+y^2,?_⟩
    linear_combination -eq
  have law := fun (s t r l : ℤ) => deny ok pd h dv (s:=s) (t:=t) (r:=r) (l:=l)
  refine ⟨law,?_⟩
  intro hb
  have ha : 0<3*(x+y) := by omega
  have hu : 0 < -z := by
    by_contra! hz
    nlinarith only [h,hb,mul_nonneg ha.le (sq_nonneg (x-y)),
      mul_nonpos_of_nonpos_of_nonneg hz (sq_nonneg (-z))]
  obtain ⟨s,t,pp,lim,r,l,det⟩ := minimum ha hb hu h
  exact ⟨s,t,r,l,det,pp,lim,law s t r l det pp lim,compatible ok dv _ _ _,covariant h s t⟩

def Direction (x y z k : ℤ) : Prop :=
  (∀ s t r l : ℤ, s*l-t*r=1 → 0 < Q (3*(x+y)) (-z) (x-y) s t →
      3*(Q (3*(x+y)) (-z) (x-y) s t)^2 ≤ (3*(x+y))*((x+y)^3-4*k) →
      F (3*(x+y)) (-z) (x-y) s t ≠ 0) ∧
  (0 < (x+y)^3-4*k → ReductionSurvives (x+y) (-z) (x-y) k)

def small (k : ℤ) (N : ℕ) : Bool :=
  every (2*N+1) fun i => every (2*N+1) fun j => every (2*N+1) fun l =>
    decide (((i:ℤ)-N)^3+((j:ℤ)-N)^3+((l:ℤ)-N)^3 ≠ k)

theorem negativePair {k x y z : ℤ} {N : ℕ} (hi : k < ((N:ℤ)+1)^3)
    (test : small k N = true) (eq : x^3+y^3+z^3=k) :
    x+y < 0 ∨ y+z < 0 ∨ z+x < 0 := by
  by_contra! h
  have bound (a b c : ℤ) (e : a^3+b^3+c^3=k) (bc : 0 ≤ b+c) : a ≤ N := by
    by_contra! large
    have low := pow_le_pow_left₀ (show 0 ≤ (N:ℤ)+1 by omega)
      (show (N:ℤ)+1 ≤ a by omega) 3
    have pos : 0 ≤ b^2-b*c+c^2 := by nlinarith [sq_nonneg (b-c)]
    nlinarith only [low,hi,e,mul_nonneg bc pos]
  have hx := bound x y z eq h.2.1
  have hy := bound y z x (by linarith only [eq]) h.2.2
  have hz := bound z x y (by linarith only [eq]) h.1
  have a := atIndex test (i:=(x+N).toNat) (by omega)
  have b := atIndex a (i:=(y+N).toNat) (by omega)
  have c := atIndex b (i:=(z+N).toNat) (by omega)
  rw [decide_eq_true_eq, Int.toNat_of_nonneg (by omega : 0 ≤ x+N),
    Int.toNat_of_nonneg (by omega : 0 ≤ y+N), Int.toNat_of_nonneg (by omega : 0 ≤ z+N),
    add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right] at c
  exact c eq

/-- All orientations are constrained. At least one always has positive discriminant parameter. -/
def AllSums (k : ℤ) : Prop :=
  ∀ x y z : ℤ, x^3+y^3+z^3=k →
    x+y ≠ 0 ∧ (0<x+y → Direction x y z k) ∧ (x+y<0 → Direction (-x) (-y) (-z) (-k)) ∧
    (x+y < 0 ∨ y+z < 0 ∨ z+x < 0)

theorem allSums {k : ℤ} {H V N : ℕ} (pos : checked k H V) (neg : checked (-k) H V)
    (hi : k < ((N:ℤ)+1)^3) (test : small k N = true) : AllSums k := by
  intro x y z eq
  refine ⟨?_,transfer pos eq,?_,negativePair hi test eq⟩
  · intro hz
    have hx : x = -y := by omega
    rw [hx] at eq
    apply noCube pos (-z)
    linear_combination -eq
  · intro hd
    exact transfer neg (by linear_combination -eq : (-x)^3+(-y)^3+(-z)^3= -k) (by omega)

/-- Exact reduced points exist at arbitrarily large pair sums, yet they do not
    come from the original equation with that choice of the cubic covariant. -/
def Barrier (k : ℤ) : Prop :=
  ∃ n : ℤ, k=3*n ∧ ∀ j : ℤ, 1 ≤ j →
    let d := n*j^2
    j ≤ d ∧ ReducedPoint (3*d) (d^3-4*k) (d*j^2) (2*j^3) (4*j^2) ∧
    ∀ x y z s t : ℤ, x+y=d → x^3+y^3+z^3=k →
      F (3*d) (-z) (x-y) s t ≠ 2*j^3

theorem certify {k n : ℤ} {H V N : ℕ} (pos : checked k H V) (neg : checked (-k) H V)
    (hi : k < ((N:ℤ)+1)^3) (test : small k N = true) (kn : k=3*n ∧ 4≤n) :
    AllSums k ∧ Barrier k := by
  refine ⟨allSums pos neg hi test,n,kn.1,?_⟩
  intro j hj
  have hp := relaxedFamily n j kn.2 hj
  dsimp only at hp ⊢
  rw [←kn.1] at hp
  refine ⟨hp.1,hp.2,?_⟩
  intro x y z s t hd eq
  have div : n*j^2 ∣ (-z)^3+k := by
    refine ⟨x^2-x*y+y^2,?_⟩
    rw [←hd]
    linear_combination -eq
  exact noLift pos.2.2.2.2.1 div

end SignedCubes
