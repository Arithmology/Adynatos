import Quotient
import AdynatosResidues

namespace Adynatos.Coverage

/-- A proof of coverage does not require the branches to be disjoint.
    It also does not assert that any branch is inhabited. -/
def Covers {α : Type} (P : α → Prop) (A : List (α → Prop)) :=
  ∀ x, P x → ∃ q ∈ A, q x

theorem close {α : Type} {P : α → Prop} {A : List (α → Prop)}
    (cover : Covers P A) (reject : ∀ q ∈ A, ∀ x, P x → q x → False) :
    ∀ x, P x → False := by
  intro x hx
  obtain ⟨q,hq,h⟩ := cover x hx
  exact reject q hq x hx h

/-- With every alternative already excluded, proving coverage is
    logically equivalent to ruling out the original solutions. -/
theorem gap {α : Type} {P : α → Prop} {A : List (α → Prop)}
    (reject : ∀ q ∈ A, ∀ x, P x → q x → False) :
    Covers P A ↔ ∀ x, P x → False :=
  ⟨fun h => close h reject,fun no x hx => (no x hx).elim⟩

theorem intersect {α : Type} {P : α → Prop} {A B : List (α → Prop)}
    (left : Covers P A) (right : Covers P B) :
    Covers P (A.flatMap fun p => B.map fun q x => p x ∧ q x) := by
  intro x hx
  obtain ⟨p,hp,u⟩ := left x hx
  obtain ⟨q,hq,v⟩ := right x hx
  exact ⟨_,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,u,v⟩

/-- Check BOTH signs of every possible divisor, completely independently
    of the algebra that will be used to eliminate the branches. -/
def signedTest (n : ℤ) (ds : List ℤ) :=
  (List.range n.natAbs).all fun i =>
    let t := (i:ℤ)+1
    decide (t∣n → t ∈ ds ∧ -t ∈ ds)

theorem signed {d n : ℤ} {ds : List ℤ} (nz : n≠0)
    (test : signedTest n ds=true) (div : d∣n) : d ∈ ds := by
  have pos : 0 < |d| := abs_pos.mpr (by rintro rfl; simp_all)
  have bd : |d| ≤ |n| := Int.le_of_dvd (abs_pos.mpr nz) (by simpa using div)
  rw [← Int.natCast_natAbs n] at bd
  have row := List.all_eq_true.mp test (|d|-1).toNat (List.mem_range.mpr (by omega))
  simp only [show ((|d|-1).toNat:ℤ)+1=|d| by omega] at row
  have hit := of_decide_eq_true row (by simpa using div)
  rcases le_total 0 d with h|h
  · simpa [abs_of_nonneg h] using hit.1
  · simpa [abs_of_nonpos h] using hit.2

theorem bound {x a b c n t : ℤ} (hc : 0<c) (ht : 0≤t) (hi : n<c*(t+1)^2)
    (le : c*(a*x+b)^2≤n) : -t≤a*x+b ∧ a*x+b≤t := by
  have small : (a*x+b)^2<(t+1)^2 := lt_of_mul_lt_mul_left (le.trans_lt hi) hc.le
  constructor <;> by_contra! h <;> nlinarith

/-- The two integral roots have sum -b and product c. If both magnitudes
    exceed t, subtracting one from each gives a product at least t². -/
theorem smallRoot {x b c t : ℤ} (ht : 0≤t) (bound : |c| < |b|+t^2-1)
    (root : x^2+b*x+c=0) : ∃ y : ℤ, (-t≤y ∧ y≤t) ∧ y^2+b*y+c=0 := by
  let z := -b-x
  by_cases hx : |x|≤t
  · exact ⟨x, abs_le.mp hx, root⟩
  by_cases hz : |z|≤t
  · exact ⟨z, abs_le.mp hz, by dsimp [z]; linear_combination root⟩
  have sum : |b| ≤ |x|+|z| := by
    rw [show b = -(x+z) by dsimp [z]; ring, abs_neg]
    exact abs_add_le _ _
  have prod : c = x*z := by dsimp [z]; linear_combination root
  rw [prod, abs_mul] at bound
  have large := mul_le_mul (show t≤|x|-1 by omega) (show t≤|z|-1 by omega) ht (by omega)
  nlinarith only [bound, sum, large]

theorem nonsquare {x n t : ℤ} (lo : t^2<n) (hi : n<(t+1)^2) (ht : 0≤t)
    (eq : x^2=n) : False := by
  have less : |x|≤t := by
    by_contra! above
    have := pow_le_pow_left₀ (show 0≤t+1 by omega) (show t+1≤|x| by omega) 2
    rw [sq_abs] at this
    omega
  have := pow_le_pow_left₀ (abs_nonneg x) less 2
  rw [sq_abs] at this
  omega

/-- Pick a solution of least total magnitude before replacing any roots. -/
theorem least {P : ℤ → ℤ → ℤ → Prop} {a b c : ℤ} (h : P a b c) :
    ∃ x y z, P x y z ∧ ∀ u v w, P u v w → |x|+|y|+|z| ≤ |u|+|v|+|w| := by
  classical
  let Q := fun n : ℕ => ∃ x y z, P x y z ∧ |x|+|y|+|z| = (n:ℤ)
  have size (i j k : ℤ) := Int.toNat_of_nonneg
    (add_nonneg (add_nonneg (abs_nonneg i) (abs_nonneg j)) (abs_nonneg k))
  have ex : ∃ n, Q n := ⟨(|a|+|b|+|c|).toNat,a,b,c,h,(size a b c).symm⟩
  obtain ⟨x,y,z,eq,sz⟩ := Nat.find_spec ex
  refine ⟨x,y,z,eq,?_⟩
  intro u v w hu
  have le := Nat.find_min' ex (m:=(|u|+|v|+|w|).toNat) ⟨u,v,w,hu,(size u v w).symm⟩
  rw [sz,← size u v w]
  exact_mod_cast le

/-- Opposite signs at y and -y force one of the two integer roots
    strictly between them. The other root is already outside. -/
theorem smaller {y z p c : ℤ} (ord : |y| ≤ |z|)
    (gap : |y^2+c| < |p| * y^2) (root : z^2+p*y*z+c=0) :
    ∃ w : ℤ, |w| < |z| ∧ w^2+p*y*w+c=0 := by
  let w := -p*y-z
  refine ⟨w,?_,by dsimp [w]; linear_combination root⟩
  by_contra! h
  have prod := mul_nonneg (sub_nonneg.mpr (sq_le_sq.mpr ord))
    (sub_nonneg.mpr (sq_le_sq.mpr (ord.trans h)))
  rw [show |p| * y^2 = |p*y^2| by rw [abs_mul,abs_of_nonneg (sq_nonneg y)]] at gap
  have neg := sq_lt_sq.mpr gap
  rw [show c = z*w by dsimp [w]; linear_combination root] at neg
  dsimp [w] at neg prod
  nlinarith only [neg,prod]

/-- With ordered magnitudes, the smallest bounds the mixed coefficient
    from below and the middle bounds the constant term from above. -/
theorem productGap {x y t n r : ℤ} (lo : t ≤ |x|) (ord : |x| ≤ |y|)
    (pos : 0 ≤ t) (scale : 0 < r) (slope : 3 ≤ r*t)
    (bound : n < (r*t-3)*t^2) :
    2*y^2+x^2+n < r * |x| * y^2 := by
  have ty := pow_le_pow_left₀ pos (lo.trans ord) 2
  rw [sq_abs] at ty
  nlinarith only [bound,sq_le_sq.mpr ord,
    mul_le_mul_of_nonneg_left ty (sub_nonneg.mpr slope),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lo scale.le) (sq_nonneg y)]

/-- For a coefficient proportional to x², check the gap at the corner
    and that its slope stays nonnegative above that corner. -/
theorem squareGap {x y t u n r d : ℤ} (hx : u ≤ |x|) (hy : t ≤ |y|)
    (pu : 0 ≤ u) (pt : 0 ≤ t) (scale : 0 < r) (large : 2 ≤ r*u^2)
    (slope : d ≤ r*t^2) (bound : d*u^2+n < (r*u^2-2)*t^2) :
    2*y^2+d*x^2+n < r*x^2*y^2 := by
  have ux := pow_le_pow_left₀ pu hx 2
  have ty := pow_le_pow_left₀ pt hy 2
  rw [sq_abs] at ux ty
  have rx := mul_le_mul_of_nonneg_left ux scale.le
  nlinarith only [bound,mul_nonneg (sub_nonneg.mpr slope) (sub_nonneg.mpr ux),
    mul_le_mul_of_nonneg_left ty (sub_nonneg.mpr (large.trans rx))]

end Adynatos.Coverage
