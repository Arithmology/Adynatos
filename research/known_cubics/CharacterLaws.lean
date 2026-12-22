import Surface
namespace Check.Surface
open Adynatos.Pure Adynatos.Pure.ShiftData
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem normalized : ∀ i j k l : ZMod 9,
    readTwo (1+3*(i*l+j*k)+9*j*l) (i+k-3*(i*l+j*k)-6*j*l)
      (j+l+i*k+3*(i*l+j*k)+6*j*l) = digit i j + digit k l := by
  decide +kernel

set_option maxHeartbeats 2600000

lemma scale (u v w b : ZMod 9) (hb : b^6 = 1) :
    readTwo (u*b) (v*b) (w*b) = readTwo u v w := by
  unfold readTwo
  rw [mul_pow]
  congr 1
  · linear_combination v*u^5*hb
  · linear_combination w*u^5*hb

lemma combine (u v w t x y : ZMod 9) (hu : u^6 = 1) (ht : t^6 = 1) :
    readTwo (u*t+3*(v*y+w*x)+9*w*y) (v*t+u*x-3*(v*y+w*x)-6*w*y)
      (w*t+u*y+v*x+3*(v*y+w*x)+6*w*y) = readTwo u v w + readTwo t x y := by
  let i := v*u^5
  let j := w*u^5
  let k := x*t^5
  let l := y*t^5
  have iv : i*u=v := by unfold i;rw [mul_assoc,← pow_succ,hu,mul_one]
  have jw : j*u=w := by unfold j;rw [mul_assoc,← pow_succ,hu,mul_one]
  have kx : k*t=x := by unfold k;rw [mul_assoc,← pow_succ,ht,mul_one]
  have ly : l*t=y := by unfold l;rw [mul_assoc,← pow_succ,ht,mul_one]
  refine Eq.trans ?_ (normalized i j k l)
  conv_rhs => rw [← scale _ _ _ (u*t) (by rw [mul_pow,hu,ht,mul_one])]
  conv_lhs => rw [← iv,← jw,← kx,← ly]
  congr 1 <;> ring

private lemma nz (z : ℤ) (c : IsCoprime z 3) : (z:ZMod 3) ≠ 0 := by
  intro h
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h
  obtain ⟨a,b,c⟩ := c
  obtain ⟨l,rfl⟩ := d
  push_cast at c
  have h : 3*(a*l+b) = (1:ℤ) := by linear_combination c
  omega

lemma digitUnit (x : T ℤ) (cop : IsCoprime (N 2 x) 3) :
    (x.a-x.b+x.c:ZMod 9)^6 = 1 := by
  let m := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
  have aux : ∀ a b c : ZMod 9,
      m (a^3+2*b^3+2^2*c^3-3*2*a*b*c) ≠ 0 → (a-b+c)^6 = 1 := by decide +kernel
  apply aux
  simpa only [N,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,map_add,map_mul,map_sub,map_pow,map_ofNat,map_intCast] using nz _ cop

theorem twoProd (x y : T ℤ) (cop : IsCoprime (N 2 (mul 2 x y)) 3) :
    two (mul 2 x y) = two x + two y := by
  rw [mulNorm] at cop
  refine Eq.trans ?_ (combine _ (x.b-2*x.c) x.c _ (y.b-2*y.c) y.c (digitUnit x (cop.of_mul_left_left))
    (digitUnit y (cop.of_mul_left_right)))
  simp only [two,mul]
  push_cast
  congr 1 <;> ring

theorem sixProd (x y : T ℤ) (cop : IsCoprime (N 6 (mul 6 x y)) 3) :
    six (mul 6 x y) = six x + six y := by
  rw [mulNorm] at cop
  have ax (z : T ℤ) (c : IsCoprime (N 6 z) 3) : (z.a:ZMod 3)^2 = 1 := by
    have H := nz _ c
    simp only [N,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat] at H
    simp only [show (6:ZMod 3) = 0 by decide,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero,sub_zero] at H
    exact (by decide : ∀ a : ZMod 3, a^3+0*a^3+0^2*a^3-3*0*a*a*a ≠ 0 → a^2=1)
      _ (by simpa using H)
  have H := ax x cop.of_mul_left_left
  have G := ax y cop.of_mul_left_right
  simp only [six,mul]
  push_cast
  rw [show (6:ZMod 3) = 0 by decide]
  linear_combination (y.a*(y.b-y.c:ZMod 3)-(y.b:ZMod 3)^2)*H +
    (x.a*(x.b-x.c:ZMod 3)-(x.b:ZMod 3)^2)*G - (x.a*x.b*y.a*y.b : ZMod 3)*(by decide : (3:ZMod 3)=0)

end Check.Surface
