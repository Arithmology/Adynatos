import Descent
import Rules

namespace SignedCubes
open Adynatos
set_option maxHeartbeats 2500000

def HasSolution (k : ℤ) := ∃ x y z : ℤ, x^3+y^3+z^3=k

theorem orient {k : ℤ} (h : HasSolution k) :
    ∃ K x y u : ℤ, (K=k ∨ K= -k) ∧ 0≤x ∧ 0≤y ∧ x^3+y^3-u^3=K := by
  obtain ⟨x,y,z,eq⟩ := h
  by_cases hx : 0≤x
  · by_cases hy : 0≤y
    · exact ⟨k,x,y,-z,Or.inl rfl,hx,hy,by linear_combination eq⟩
    by_cases hz : 0≤z
    · exact ⟨k,x,z,-y,Or.inl rfl,hx,hz,by linear_combination eq⟩
    exact ⟨-k,-y,-z,x,Or.inr rfl,by omega,by omega,by linear_combination -eq⟩
  by_cases hy : 0≤y
  · by_cases hz : 0≤z
    · exact ⟨k,y,z,-x,Or.inl rfl,hy,hz,by linear_combination eq⟩
    exact ⟨-k,-x,-z,y,Or.inr rfl,by omega,by omega,by linear_combination -eq⟩
  exact ⟨-k,-x,-y,z,Or.inr rfl,by omega,by omega,by linear_combination -eq⟩

theorem unorient {k K x y u : ℤ} (sg : K=k ∨ K= -k) (eq : x^3+y^3-u^3=K) :
    HasSolution k := by
  rcases sg with h|h
  · exact ⟨x,y,-u,by linear_combination eq+h⟩
  · exact ⟨-x,-y,u,by linear_combination -eq-h⟩

theorem cubeMono {x y : ℤ} (h : x≤y) : x^3≤y^3 := by
  have p : 0≤y^2+x*y+x^2 := by nlinarith [sq_nonneg (x+y)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) p]

def shortTest (k : ℤ) : Bool :=
  every 28 fun x => every (28-x) fun y => every 57 fun i =>
    let z := (i:ℤ)-28
    let r := (x:ℤ)^3+(y:ℤ)^3-z^3
    decide (r≠k ∧ r≠ -k)

theorem large {k K x y u : ℤ} (hk : 0<k ∧ k≤1000) (test : shortTest k = true)
    (sg : K=k ∨ K= -k) (hx : 0≤x) (hy : 0≤y) (eq : x^3+y^3-u^3=K) :
    28≤x+y := by
  by_contra! h
  have top := cubeMono (show x+y≤27 by omega)
  have both : 0≤x^3+y^3 := by positivity
  have le : x^3+y^3 ≤ (x+y)^3 := by
    nlinarith only [mul_nonneg (mul_nonneg hx hy) (add_nonneg hx hy)]
  have lo : -28≤u := by
    by_contra! hh
    have := cubeMono (show u≤ -29 by omega)
    norm_num at this
    omega
  have hi : u≤28 := by
    by_contra! hh
    have hb := cubeMono (show 29≤u by omega)
    norm_num at top hb
    omega
  have a := atIndex test (i:=x.toNat) (by omega)
  have b := atIndex a (i:=y.toNat) (by omega)
  have c := atIndex b (i:=(u+28).toNat) (by omega)
  dsimp only at c
  rw [decide_eq_true_eq,Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy,
    Int.toNat_of_nonneg (by omega : 0≤u+28),add_sub_cancel_right] at c
  omega

def Pilot (k : ℤ) : Prop :=
  (0 < k ∧ k < 1000) ∧ shortTest k = true ∧ direct 0 k 1 3 9 = true

instance (k : ℤ) : Decidable (Pilot k) := by unfold Pilot; infer_instance

theorem upper {x y u K : ℤ} (hk : K<1000) (nc : ∀ t : ℤ, t^3≠K)
    (hx : 0≤x) (hy : 0≤y) (hd : 28≤x+y) (eq : x^3+y^3-u^3=K) : x<u := by
  by_contra! h
  have cmp := cubeMono h
  have sm : y≤9 := by
    by_contra! h'
    have hh := cubeMono (show 10≤y by omega)
    norm_num at hh
    omega
  have big : 19≤x := by omega
  have lt : u<x := by
    by_contra! ge
    have hu : u=x := by omega
    rw [hu] at eq
    exact nc y (by omega)
  have lh := cubeMono (show u≤x-1 by omega)
  have low : 1027 ≤ x^3-(x-1)^3 := by
    nlinarith only [mul_nonneg (show 0≤x-19 by omega) (show 0≤x+18 by omega)]
  have nonneg : 0 ≤ y^3 := by positivity
  omega

def Cone (K x y u : ℤ) : Prop :=
  28≤x+y ∧ 0<x ∧ 0<y ∧ x<u ∧ y<u ∧ u<x+y ∧ x^3+y^3-u^3=K

theorem toCone {k K x y u : ℤ} (plan : Pilot k) (sg : K=k ∨ K= -k)
    (hx : 0≤x) (hy : 0≤y) (eq : x^3+y^3-u^3=K) : Cone K x y u := by
  obtain ⟨hk,test,dc⟩ := plan
  have hd := large (by omega : 0<k ∧ k≤1000) test sg hx hy eq
  have nc : ∀ t : ℤ, t^3 ≠ K := by
    intro t h
    have d := direct_sound (a:=0) (b:=k) (c:=1) (n:=3) (m:=9) (by decide) dc
    rcases sg with h'|h'
    · apply d t 0; linear_combination -h-h'
    · apply d (-t) 0; linear_combination h+h'
  have xu := upper (by omega : K<1000) nc hx hy hd eq
  have yu := upper (by omega : K<1000) nc hy hx (by omega) (by omega : y^3+x^3-u^3=K)
  have ud : u<x+y := by
    by_contra! hu
    by_cases hz : x=0 ∨ y=0
    · have hlt : x+y+1 ≤ u := by omega
      have he := cubeMono hlt
      have gap : 1000 < (x+y+1)^3-(x+y)^3 := by nlinarith [sq_nonneg (x+y-28)]
      rcases hz with hh|hh <;> rw [hh] at eq gap he <;> norm_num at eq gap he <;> omega
    have hxy : 27 ≤ x*y := by
      nlinarith only [hd,mul_nonneg (show 0≤x-1 by omega) (show 0≤y-1 by omega)]
    have hi := cubeMono hu
    have hp := mul_le_mul hxy hd (by decide : (0:ℤ)≤28) (by positivity)
    have kl : -1000<K := by omega
    nlinarith only [hp,hi,eq,kl]
  exact ⟨hd,by omega,by omega,xu,yu,ud,eq⟩

theorem normalize {k : ℤ} (plan : Pilot k) (start : HasSolution k) :
    ∃ K x y u, (K=k ∨ K= -k) ∧ Cone K x y u := by
  obtain ⟨K,x,y,u,sg,hx,hy,eq⟩ := orient start
  exact ⟨K,x,y,u,sg,toCone plan sg hx hy eq⟩

def OnlyOriginal (d u w K : ℤ) : Prop :=
  0 < d^3-4*K ∧ 0<u ∧
  (∀ s t r l : ℤ, s*l-t*r=1 →
    3*Q (3*d) u w s t ^ 2 ≤ 3*d*(d^3-4*K) →
    t=0 ∧ s^2=1 ∧ Q (3*d) u w s t=u ∧ (F (3*d) u w s t)^2=1 ∧ (W (3*d) u w s t)^2=w^2) ∧
  (3*Q (3*d) u w 1 0 ^ 2 ≤ 3*d*(d^3-4*K) ∧ F (3*d) u w 1 0 = -1)

theorem forced {K x y u : ℤ} (hk : K<1000) (h : Cone K x y u) :
    OnlyOriginal (x+y) u (x-y) K := by
  obtain ⟨hd,hx,hy,hxu,_,hu,eq⟩ := h
  have pos : 0<u := by omega
  have ha : 0<3*(x+y) := by omega
  have qb := pow_le_pow_left₀ (by decide : (0:ℤ)≤28) hd 2
  have lb : 3*(x+y)<(x+y)^3-4*K := by
    nlinarith only [hk,hd,mul_le_mul_of_nonneg_right qb (show 0≤x+y by omega)]
  have hb : 0<(x+y)^3-4*K := by omega
  have gap : 16*u^2 < 3*(3*(x+y))*((x+y)^3-4*K) := by
    nlinarith only [mul_lt_mul_of_pos_left lb (show 0<x+y by omega),
      mul_self_le_mul_self pos.le hu.le,sq_nonneg (x+y)]
  have he : 3*(x+y)*(x-y)^2+((x+y)^3-4*K)=4*u^3 := by linear_combination 4*eq
  refine ⟨hb,pos,fun _ _ _ _ det bd => rigid ha hb pos he gap det bd,?_,?_⟩
  · simp only [Q, one_pow, mul_one, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, add_zero]
    nlinarith only [gap,sq_nonneg u]
  · simp [F]

end SignedCubes
