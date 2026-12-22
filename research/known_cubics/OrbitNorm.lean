import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Source audit only. An orbit product with a simple prime factor cannot be a
rational cube. The cyclic action below is the one in §4.3 of arXiv:2311.10008v4. -/
namespace OrbitNorm
variable {K : Type*} [Field K] [CharZero K]

def eval (x y z : ℚ) (b : K) : K := x + y*b + z*b^2

theorem moved (p q : ℕ) (hp : p.Prime) (hq : ¬ p ∣ q)
    (r : K →+* K) (ω b ε : K) (hw : ω^2 + ω + 1 = 0)
    (fix : r ω = ω) (move : r b = ω^2 * b)
    (x y z : ℚ) (repr : ε = eval x y z b)
    (prod : ε * r ε * r (r ε) = -((p : K)*q)) : r ε ≠ ε := by
  intro fixed
  have rotate (a : K) : r (eval x y z a) = eval x y z (r a) := by
    simp [eval]
  have first : r ε = eval x y z (ω^2*b) := by rw [repr, rotate, move]
  have second : r (r ε) = eval x y z (ω*b) := by
    rw [first, rotate, map_mul, map_pow, fix, move]
    congr 1
    linear_combination (ω^2-ω)*b * hw
  have trace : ε + r ε + r (r ε) = 3*(x : K) := by
    rw [second, first, repr]
    unfold eval
    linear_combination (y*b + z*b^2*(ω^2-ω+1)) * hw
  rw [fixed, fixed] at trace prod
  have rational : ε = (x : K) := by linear_combination trace / 3
  rw [rational] at prod
  have cube : x^3 = -((p : ℚ)*q) := by
    rw [pow_succ, sq]
    exact_mod_cast prod
  have : Fact p.Prime := ⟨hp⟩
  have hq0 : q ≠ 0 := fun h => hq (h ▸ dvd_zero p)
  have val := congrArg (padicValRat p) cube
  rw [padicValRat.pow, padicValRat.neg, padicValRat.mul (by exact_mod_cast hp.ne_zero)
    (by exact_mod_cast hq0), padicValRat.self hp.one_lt, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd hq] at val
  norm_num at val
  omega

/-- Finite data for §8.2. The norm is evaluated at b³ = 10. For P = -(5+2b+b²)u,
check D = P'(1)/P(1) mod 3 and the total D - 2 + 1 in thirds. This checks
arithmetic only. The interpretation of the digits uses the paper's (4.6). -/
def row (q m n l d total : ℤ) : Bool :=
  let norm := fun a b c : ℤ => a^3 + 10*b^3 + 100*c^3 - 30*a*b*c
  let value := (-8)*(m+n+l)
  let deriv := (-4)*(m+n+l) + (-8)*(n+2*l)
  norm (-5) (-2) (-1) == -5 && norm m n l == q && value % 3 != 0 &&
    (d*value - deriv) % 3 == 0 && (d - 2 + 1) % 3 == total

end OrbitNorm
