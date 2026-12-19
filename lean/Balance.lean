import Rules
namespace Adynatos
set_option maxHeartbeats 2600000

def Balanced (L N : List ℤ) (t a b : ℤ) : Prop :=
  a*b*(a+b+evalPoly L t) = evalPoly N t

def ExcludedBalance (L N : List ℤ) : Prop := ∀ t a b : ℤ, ¬Balanced L N t a b

def filterBalance (L N : List ℤ) (m : ℕ) (keep : List ℤ) : Bool :=
  every m fun t =>
    if (t:ℤ) ∈ keep then true else
    every m fun a => every m fun b =>
      decide (((a:ℤ)*b*(a+b+evalPoly L t))%(m:ℤ) ≠ evalPoly N t%(m:ℤ))

theorem evalMod {x y m : ℤ} (h : x ≡ y [ZMOD m]) (L : List ℤ) :
    evalPoly L x ≡ evalPoly L y [ZMOD m] := by
  induction L with
  | nil => exact Int.ModEq.refl _
  | cons c cs ih => exact (Int.ModEq.refl c).add (h.mul ih)

theorem keepBalance {L N : List ℤ} {m : ℕ} {keep : List ℤ} (pm : 0<m)
    (test : filterBalance L N m keep=true) {t a b : ℤ} (eq : Balanced L N t a b) :
    t%(m:ℤ) ∈ keep := by
  have ip : 0<(m:ℤ) := by omega
  have range (z : ℤ) : (z%(m:ℤ)).toNat<m := by
    have := Int.emod_lt_of_pos z ip
    omega
  have r := atIndex test (range t)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg t ip.ne')] at r
  by_contra ng
  rw [ite_eq_right ng] at r
  have ra := atIndex r (range a)
  have rb := atIndex ra (range b)
  rw [decide_eq_true_eq, Int.toNat_of_nonneg (Int.emod_nonneg a ip.ne'),
    Int.toNat_of_nonneg (Int.emod_nonneg b ip.ne')] at rb
  apply rb
  have ta := Int.mod_modEq a (m:ℤ)
  have tb := Int.mod_modEq b (m:ℤ)
  have tt := Int.mod_modEq t (m:ℤ)
  have hh := (ta.mul tb).mul ((ta.add tb).add (evalMod tt L))
  unfold Balanced at eq
  rw [eq] at hh
  exact (hh.trans (evalMod tt N).symm).eq

theorem balanceRule {L N : List ℤ} {m : ℕ} (pm : 0<m)
    (test : filterBalance L N m []=true) : ExcludedBalance L N := by
  intro t a b eq
  have := keepBalance pm test eq
  simp at this

end Adynatos
