import FiniteRules
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Adynatos.Refutation.Product
set_option maxHeartbeats 1500000

/-- Two arbitrary functions of a parameter. Each fibre has three
unbounded signed factors with prescribed sum and scaled product. -/
structure Form where
  scale : ℤ
  total : ℤ → ℤ
  rhs : ℤ → ℤ

def interval (B : ℕ) := (List.range (2*B+1)).map fun i : ℕ => (i:ℤ)-B

theorem mem_interval {a : ℤ} {B : ℕ} (h : |a| ≤ B) : a ∈ interval B := by
  obtain ⟨_,_⟩ := abs_le.mp h
  exact List.mem_map.mpr ⟨(a+B).toNat,List.mem_range.mpr (by omega),by omega⟩

def feasible (f : Form) (t a : ℤ) := decide (f.scale*a ∣ f.rhs t)

def disc (f : Form) (t a : ℤ) := (f.scale*a*(f.total t-a))^2-4*f.scale*a*f.rhs t

def gap (z : ℤ) (n : ℕ) :=
  decide (z<0 ∨ (n:ℤ)^2<z ∧ z<((n:ℤ)+1)^2)

def rules (f : Form) (ts : List ℤ) (D : ℕ) : Rules where
  choices ctx i := if i=0 then ts else
    match ctx.lookup 0 with
    | none => interval D
    | some t => (interval D).filter (feasible f t)
  reject ctx n := match ctx.lookup 0, ctx.lookup 1 with
    | some t, some a => gap (disc f t a) n
    | _,_ => false

def cap (f : Form) (ts : List ℤ) (D : ℕ) :=
  ts.all fun t => decide (|f.rhs t| < |f.scale| * ((D:ℤ)+1)^3)

structure Point where
  t : ℤ
  a : ℤ
  b : ℤ
  c : ℤ

def view (p : Point) (i : ℕ) := if i=0 then p.t else p.a

def admitted (f : Form) (ts : List ℤ) (p : Point) :=
  p.t ∈ ts ∧ p.a+p.b+p.c=f.total p.t ∧ f.scale*p.a*p.b*p.c=f.rhs p.t ∧
  |p.a|≤|p.b| ∧ |p.a|≤|p.c|

theorem sound {f : Form} {ts : List ℤ} {D : ℕ} (size : cap f ts D = true) :
    Sound (admitted f ts) view (rules f ts D) := by
  constructor
  · rintro p ⟨pt,_,prod,ab,ac⟩ ctx hm i
    have bd := of_decide_eq_true (List.all_eq_true.mp size p.t pt)
    rw [←prod,abs_mul,abs_mul,abs_mul] at bd
    have low : |p.a|≤D := by
      by_contra! h
      have l : (D:ℤ)+1≤|p.a| := by omega
      rw [pow_succ,pow_two,←mul_assoc,←mul_assoc] at bd
      exact (not_le_of_gt bd) (by gcongr <;> omega)
    simp only [rules,view]
    split
    · exact pt
    split
    · exact mem_interval low
    next t ht =>
      have he : p.t=t := lookup hm ht
      subst t
      have dvd : f.scale*p.a ∣ f.rhs p.t := ⟨p.b*p.c,by rw [←prod];ring⟩
      exact List.mem_filter.mpr ⟨mem_interval low,decide_eq_true dvd⟩
  rintro p ⟨_,total,prod,_,_⟩ ctx hm n bad
  simp only [rules] at bad
  split at bad
  next t a ht ha =>
    have et : p.t=t := lookup hm ht
    have ea : p.a=a := lookup hm ha
    subst t a
    have eq : disc f p.t p.a = (f.scale*p.a*(p.b-p.c))^2 := by
      unfold disc
      rw [←total,←prod];ring
    rw [eq] at bad
    let x := f.scale*p.a*(p.b-p.c)
    rcases of_decide_eq_true bad with h|⟨lo,hi⟩
    · exact (sq_nonneg _).not_gt h
    rcases le_or_gt |x| (n:ℤ) with h|h
    · exact lo.not_ge (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2)
    have h' : (n:ℤ)+1 ≤ |x| := by omega
    exact hi.not_ge (by simpa only [sq_abs] using pow_le_pow_left₀ (by omega : (0:ℤ)≤n+1) h' 2)
  · contradiction

/-- Sorting by the least absolute factor costs no sign or ordering cases. -/
theorem exclude {f : Form} {ts : List ℤ} {D : ℕ} (size : cap f ts D = true)
    (tree : Tree) (ok : check (rules f ts D) [] tree = true)
    (t a b c : ℤ) (ht : t ∈ ts) (total : a+b+c=f.total t)
    (prod : f.scale*a*b*c=f.rhs t) : False := by
  have no := refute (sound size) tree ok
  rcases le_total |a| |b| with ab|ba
  · rcases le_total |a| |c| with ac|ca
    · exact no ⟨t,a,b,c⟩ ⟨ht,total,prod,ab,ac⟩
    exact no ⟨t,c,a,b⟩ ⟨ht,by dsimp;linarith,by dsimp;rw [←prod];ring,ca,ca.trans ab⟩
  rcases le_total |b| |c| with bc|cb
  · exact no ⟨t,b,a,c⟩ ⟨ht,by dsimp;linarith,by dsimp;rw [←prod];ring,ba,bc⟩
  exact no ⟨t,c,a,b⟩ ⟨ht,by dsimp;linarith,by dsimp;rw [←prod];ring,cb.trans ba,cb⟩

theorem fixed {p s : ℤ} {D : ℕ}
    (size : cap ⟨1,fun _ => s,fun _ => p⟩ [0] D = true)
    (tree : Tree) (ok : check (rules ⟨1,fun _ => s,fun _ => p⟩ [0] D) [] tree = true) :
    ∀ a b c : ℤ, a+b+c=s → a*b*c≠p := by
  intro a b c sum prod
  exact exclude size tree ok 0 a b c (by simp) sum (by simpa using prod)

end Adynatos.Refutation.Product
