import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- A third intersection with a diagonal cubic. Use homogeneous coordinates
   throughout, so that preservation of the equation and integrality are
   separate obligations. -/
namespace Adynatos.Secant
set_option maxHeartbeats 3200000

def form (a b c x y z : ℤ) := a*x^3+b*y^3+c*z^3
def radius (x y z : ℤ) := max |x| (max |y| |z|)

def Anchor (a b c k B d p q r : ℤ) : Prop :=
  let m := min (a*p) (min (b*q) (c*r))
  let V := |a*p^2|+|b*q^2|+|c*r^2|
  let G := d*B-radius p q r
  0<k ∧ 0<B ∧ 0<d ∧ form a b c p q r=k*d^3 ∧ 0<m ∧ 0<G ∧
  2*B*(V*B+d^2*k)<G*(m*B^2-d*k)

instance (a b c k B d p q r : ℤ) : Decidable (Anchor a b c k B d p q r) := by
  unfold Anchor
  dsimp only
  infer_instance

/-- Only integral points outside this box are possible. -/
def Floor (a b c k B : ℤ) := ∀ x y z, form a b c x y z=k → B≤radius x y z

/-- The numerators and denominator of the third point. -/
def Result (a b c k B D u v w : ℤ) :=
  0<D ∧ form a b c u v w=k*D^3 ∧ radius u v w<B*D ∧ ¬(D∣u ∧ D∣v ∧ D∣w)

def Blocked (a b c k B d p q r : ℤ) :=
  ∀ x y z, form a b c x y z=k →
    let R := a*p*x^2+b*q*y^2+c*r*z^2-d*k
    let L := a*p^2*x+b*q^2*y+c*r^2*z-d^2*k
    Result a b c k B (d*R-L) (R*p-L*x) (R*q-L*y) (R*r-L*z)

private theorem third {a b c k d p q r x y z R L : ℤ}
    (hp : form a b c p q r=k*d^3) (hx : form a b c x y z=k)
    (er : R=a*p*x^2+b*q*y^2+c*r*z^2-d*k)
    (el : L=a*p^2*x+b*q^2*y+c*r^2*z-d^2*k) :
    form a b c (R*p-L*x) (R*q-L*y) (R*r-L*z)=k*(d*R-L)^3 := by
  unfold form at *
  linear_combination R^3*hp - L^3*hx - 3*R*L^2*er + 3*R^2*L*el

private theorem scale {B H G m d k V L R : ℤ} (hb : 0<B) (bh : B≤H)
    (hg : 0<G) (hd : 0<d) (hk : 0<k)
    (cost : 2*B*(V*B+d^2*k)<G*(m*B^2-d*k))
    (hr : m*H^2-d*k≤R) (hl : |L|≤V*H+d^2*k) : 2*H*|L|<G*R := by
  have hh : 0<H := lt_of_lt_of_le hb bh
  have hl' : B*|L|≤H*(V*B+d^2*k) := by
    linarith only [mul_le_mul_of_nonneg_left hl hb.le,
      mul_le_mul_of_nonneg_right bh (show 0≤d^2*k by positivity)]
  have hr' : H^2*(m*B^2-d*k)≤B^2*R := by
    linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg B),
      mul_nonneg (show 0≤(H-B)*(H+B) from mul_nonneg (by omega) (by omega))
        (show 0≤d*k by positivity)]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg B)
  linarith only [mul_lt_mul_of_pos_left cost (sq_pos_of_pos hh),
    mul_le_mul_of_nonneg_left hl' (show 0≤2*B*H by positivity),
    mul_le_mul_of_nonneg_left hr' hg.le]

private theorem coord {B H d C R L p x : ℤ} (hb : 0<B) (bh : B≤H)
    (hr : 0<R) (cost : 2*H*|L|<(d*B-C)*R) (hp : |p|≤C) (hx : |x|≤H) :
    |R*p-L*x|<B*(d*R-L) := by
  apply lt_of_le_of_lt (abs_sub _ _)
  rw [abs_mul, abs_mul, abs_of_pos hr]
  linarith only [cost, mul_le_mul_of_nonneg_left hp hr.le,
    mul_le_mul_of_nonneg_left hx (abs_nonneg L),
    mul_le_mul_of_nonneg_left (le_abs_self L) hb.le,
    mul_le_mul_of_nonneg_right bh (abs_nonneg L)]

private theorem exclude {a b c k B D u v w : ℤ} (floor : Floor a b c k B)
    (hd : 0<D) (eq : form a b c u v w=k*D^3) (small : radius u v w<B*D) :
    ¬(D∣u ∧ D∣v ∧ D∣w) := by
  rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩
  have h : form a b c x y z=k := by
    apply Int.eq_of_mul_eq_mul_left (pow_ne_zero 3 hd.ne')
    unfold form at *
    linear_combination eq
  have bd := floor x y z h
  unfold radius at small bd
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hd] at small
  rcases le_max_iff.mp bd with h|h
  · have := mul_le_mul_of_nonneg_left h hd.le
    rw [mul_comm B D] at small
    omega
  rcases le_max_iff.mp h with h|h <;>
    have := mul_le_mul_of_nonneg_left h hd.le <;>
    rw [mul_comm B D] at small <;> omega

theorem blocked {a b c k B d p q r : ℤ} (floor : Floor a b c k B)
    (anchor : Anchor a b c k B d p q r) : Blocked a b c k B d p q r := by
  intro x y z eq
  let H := radius x y z
  let m := min (a*p) (min (b*q) (c*r))
  let V := |a*p^2|+|b*q^2|+|c*r^2|
  let R := a*p*x^2+b*q*y^2+c*r*z^2-d*k
  let L := a*p^2*x+b*q^2*y+c*r^2*z-d^2*k
  obtain ⟨hk,hb,hd,hp,hm,hg,cost⟩ := anchor
  have bh : B≤H := floor x y z eq
  have ⟨hx,hy,hz⟩ : |x|≤H ∧ |y|≤H ∧ |z|≤H := by unfold H radius; omega
  have hr : m*H^2-d*k≤R := by
    have low : H^2≤x^2+y^2+z^2 := by
      unfold H radius
      rcases max_choice |x| (max |y| |z|) with h|h
      · rw [h,sq_abs]; linarith [sq_nonneg y,sq_nonneg z]
      rw [h]
      rcases max_choice |y| |z| with g|g <;> rw [g,sq_abs] <;>
        linarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
    unfold R
    linarith only [mul_le_mul_of_nonneg_left low hm.le,
      mul_le_mul_of_nonneg_right (show m≤a*p by unfold m; omega) (sq_nonneg x),
      mul_le_mul_of_nonneg_right (show m≤b*q by unfold m; omega) (sq_nonneg y),
      mul_le_mul_of_nonneg_right (show m≤c*r by unfold m; omega) (sq_nonneg z)]
  have hl : |L|≤V*H+d^2*k := by
    unfold L V
    apply le_trans (abs_sub _ _)
    rw [abs_of_pos (show 0<d^2*k by positivity),add_mul,add_mul]
    apply add_le_add_left
    apply le_trans (abs_add_le _ _)
    apply add_le_add
    · apply le_trans (abs_add_le _ _)
      rw [abs_mul (a*p^2), abs_mul (b*q^2)]
      exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    · rw [abs_mul (c*r^2)]
      exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have bound := scale hb bh hg hd hk cost hr hl
  have pos : 0<R := pos_of_mul_pos_right
    (lt_of_le_of_lt (mul_nonneg (by omega : 0≤2*H) (abs_nonneg L)) bound) hg.le
  have small : radius (R*p-L*x) (R*q-L*y) (R*r-L*z)<B*(d*R-L) := by
    apply max_lt
    · exact coord hb bh pos bound (by unfold radius; omega) hx
    apply max_lt
    · exact coord hb bh pos bound (by unfold radius; omega) hy
    · exact coord hb bh pos bound (by unfold radius; omega) hz
  have delta : 0<d*R-L := by
    apply pos_of_mul_pos_right _ hb.le
    exact lt_of_le_of_lt (le_trans (abs_nonneg _) (le_max_left _ _)) small
  have h := third (R:=R) (L:=L) hp eq rfl rfl
  exact ⟨delta,h,small,exclude floor delta h small⟩

end Adynatos.Secant
