import Jump
import Mathlib.Algebra.Order.Ring.Abs

namespace Adynatos.Quotient

theorem gap {x t n a : ℤ} (lo : a*t^2<n) (hi : n<a*(t+1)^2) (ht : 0≤t)
    (ha : 0<a) (hx : 0≤x) (eq : a*x^2=n) : False := by
  rcases le_or_gt x t with h|h
  · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 2) ha.le
    linarith
  · have := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by omega : 0≤t+1) (by omega : t+1≤x) 2) ha.le
    linarith

/-- Two exact, solution-dependent divisions on a binary norm equation.
    The conjugate factors witness divisibility even before a sign is chosen. -/
theorem step {a b c r s x y : ℤ}
    (unit : r^2-a*b*s^2=1) (eq : a*x^2+c=b*y^2) :
    (r*x+b*s*y)*(r*x-b*s*y)=x^2-b*c*s^2 ∧
    (r*y+a*s*x)*(r*y-a*s*x)=y^2+a*c*s^2 ∧
    a*(r*x-b*s*y)^2+c=b*(r*y-a*s*x)^2 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination x^2*unit + b*s^2*eq
  · linear_combination y^2*unit - a*s^2*eq
  · linear_combination (r^2-a*b*s^2)*eq - c*unit

theorem norm {a b c r s m : ℤ}
    (ha : 0<a) (_hb : 0<b) (hc : 0<c) (hr : 1<r) (hs : 0<s) (hm : 0<m)
    (unit : r^2-a*b*s^2=1) (bound : a*c*s^2<(r-1)*m^2)
    (small : ∀ x y : ℤ, 0≤x → 0<y → y<m → a*x^2+c=b*y^2 → False)
    (u v : ℤ) (start : a*u^2+c=b*v^2) : False := by
  have pos : 0 < |v| := by
    apply abs_pos.mpr
    intro h
    rw [h] at start
    nlinarith [mul_nonneg ha.le (sq_nonneg u)]
  apply Adynatos.descent (fun y => ∃ x : ℤ, 0≤x ∧ a*x^2+c=b*y^2)
  · exact ⟨|v|,pos,|u|,abs_nonneg _,by rwa [sq_abs,sq_abs]⟩
  rintro y hy ⟨x,hx,eq⟩
  by_cases lt : y<m
  · exact (small x y hx hy lt eq).elim
  obtain ⟨_,div,keep⟩ := step unit eq
  have rd : 0<r := by omega
  have den : 0<r*y+a*s*x := by positivity
  have less : a*c*s^2<(r-1)*y^2 := by
    apply lt_of_lt_of_le bound
    exact mul_le_mul_of_nonneg_left (by nlinarith : m^2≤y^2) (by omega)
  refine ⟨r*y-a*s*x,?_,?_,|r*x-b*s*y|,abs_nonneg _,by rwa [sq_abs]⟩
  · apply pos_of_mul_pos_right _ den.le
    rw [div]
    positivity
  · apply lt_of_mul_lt_mul_left _ den.le
    rw [div]
    linarith only [less,show 0≤a*s*x*y by positivity]

/-- A binary quadratic equation at a positive second coordinate. -/
structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  n : ℤ
  deriving DecidableEq

def Form.atHeight (f : Form) (y : ℤ) : Prop :=
  ∃ x : ℤ, 0 ≤ x ∧ f.a*x^2 - f.b*x*y - f.c*y^2 = f.n

-- Force q*y < x < (q+1)*y. Substituting x = q*y+t and negating
-- the equation leaves the same kind of problem on (y,t).
def Form.next (f : Form) (q : ℤ) : Form :=
  ⟨f.c + f.b*q - f.a*q^2, 2*f.a*q - f.b, f.a, -f.n⟩

def Form.valid (f : Form) (q : ℤ) : Bool :=
  decide (0 < f.a ∧ 0 ≤ q ∧ -f.c < min 0 f.n ∧
    f.a*q^2 - f.b*q - f.c < min 0 f.n ∧
    max 0 f.n < f.a*(q+1)^2 - f.b*(q+1) - f.c ∧ 0 ≤ f.a*(q+1)-f.b)

private theorem move {f : Form} {q y : ℤ} (ok : f.valid q = true)
    (hy : 0 < y) (eq : f.atHeight y) :
    ∃ t, 0 < t ∧ t < y ∧ (f.next q).atHeight t := by
  obtain ⟨x,hx,eq⟩ := eq
  unfold Form.valid at ok
  obtain ⟨ha,_,hc,lo,hi,hb⟩ := of_decide_eq_true ok
  rw [lt_min_iff] at hc lo
  rw [max_lt_iff] at hi
  have yy : (1 : ℤ) ≤ y^2 := by nlinarith
  have left : q*y < x := by
    by_contra! h
    have le := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg ha.le hx)
    rcases le_total 0 (f.a*q-f.b) with hp|hp
    · have h₁ := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg hp hy.le)
      have h₂ := mul_nonpos_of_nonpos_of_nonneg lo.1.le (sub_nonneg.mpr yy)
      linarith only [eq,le,h₁,h₂,lo.2]
    · have h₁ := mul_nonpos_of_nonpos_of_nonneg hp (mul_nonneg hx hy.le)
      have h₂ := mul_nonpos_of_nonpos_of_nonneg hc.1.le (sub_nonneg.mpr yy)
      linarith only [eq,le,h₁,h₂,hc.2]
  have right : x < (q+1)*y := by
    by_contra! h
    have h₁ := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg ha.le hx)
    have h₂ := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg hb hy.le)
    have h₃ := mul_nonneg hi.1.le (sub_nonneg.mpr yy)
    linarith only [eq,h₁,h₂,h₃,hi.2]
  refine ⟨x-q*y,sub_pos.mpr left,by linarith,y,hy.le,?_⟩
  dsimp [Form.next]
  linear_combination -eq

def walk (f : Form) : List ℤ → Option Form
  | [] => some f
  | q::qs => if f.valid q then walk (f.next q) qs else none

private theorem follow {qs : List ℤ} {f g : Form} {y : ℤ}
    (ok : walk f qs = some g) (hy : 0 < y) (eq : f.atHeight y) :
    ∃ z, 0 < z ∧ z ≤ y ∧ (qs ≠ [] → z < y) ∧ g.atHeight z := by
  induction qs generalizing f y with
  | nil =>
    simp [walk] at ok
    subst g
    exact ⟨y,hy,le_rfl,by simp,eq⟩
  | cons q qs ih =>
    rw [walk] at ok
    split at ok
    · rename_i valid
      obtain ⟨t,ht,lt,step⟩ := move valid hy eq
      obtain ⟨z,hz,le,_,sol⟩ := ih ok ht step
      exact ⟨z,hz,le_trans le lt.le,fun _ => lt_of_le_of_lt le lt,sol⟩
    · contradiction

/-- Returning to a previous equation after a nonempty walk forces
    infinite descent on the positive second coordinate. -/
theorem cycle {a b c : ℤ} (start : Form) (initial loop : List ℤ)
    (ha : 0 < a) (hc : 0 < c)
    (enter : walk ⟨a,0,b,-c⟩ initial = some start)
    (again : walk start loop = some start) (ne : loop ≠ [])
    (x y : ℤ) (eq : a*x^2+c = b*y^2) : False := by
  have hy : 0 < |y| := abs_pos.mpr (by
    rintro rfl
    simp at eq
    nlinarith [mul_nonneg ha.le (sq_nonneg x)])
  have h : Form.atHeight ⟨a,0,b,-c⟩ |y| := by
    refine ⟨|x|,abs_nonneg _,?_⟩
    simp only [sq_abs,zero_mul,sub_zero]
    linarith
  obtain ⟨z,hz,_,_,sol⟩ := follow enter hy h
  apply Adynatos.descent start.atHeight ⟨z,hz,sol⟩
  intro t ht st
  obtain ⟨u,hu,_,lt,su⟩ := follow again ht st
  exact ⟨u,hu,lt ne,su⟩

end Adynatos.Quotient
