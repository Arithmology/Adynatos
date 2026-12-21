import Rules

namespace Adynatos.ExactPartition
set_option maxHeartbeats 1500000

/-- An equation P(s) = b (A a² + B a + C), with coefficients depending on s and b. -/
structure Form where
  P : List ℤ
  A : ℤ → ℤ → ℤ
  B : ℤ → ℤ → ℤ
  C : ℤ → ℤ → ℤ

def Eqn (f : Form) (s b a : ℤ) :=
  evalPoly f.P s = b*(f.A s b*a^2 + f.B s b*a + f.C s b)

def index (s b : ℤ) := ((s+b/2)/b).toNat
def offset (s b : ℤ) := s - index s b*b

def Cell (f : Form) (L : ℕ) (s b : ℤ) :=
  index s b ≤ L ∧ -b ≤ 2*offset s b ∧ 2*offset s b < b ∧
  b ∣ evalPoly f.P (offset s b) ∧ b.toNat ≤ (evalPoly f.P (offset s b)).natAbs

theorem congr (p : List ℤ) {s r b : ℤ} (h : s ≡ r [ZMOD b]) :
    evalPoly p s ≡ evalPoly p r [ZMOD b] := by
  induction p with
  | nil => exact Int.ModEq.refl _
  | cons c cs ih => exact (Int.ModEq.refl c).add (h.mul ih)

def rootFree (p : List ℤ) (m : ℕ) :=
  every m fun i => decide (evalPoly p i % (m:ℤ) ≠ 0)

theorem nonzero {p : List ℤ} {m : ℕ} (hm : 0<m) (h : rootFree p m=true) (r : ℤ) :
    evalPoly p r ≠ 0 := by
  have t := atResidue (f:=fun i => decide (evalPoly p i % (m:ℤ) ≠ 0)) hm h r
  rw [decide_eq_true_eq,(congr p (Int.mod_modEq r (m:ℤ))).eq] at t
  intro e
  simp [e] at t

theorem cover {f : Form} {s b a : ℤ} {L : ℕ} (hs : 0<s) (hb : 0<b)
    (bound : s<L*b) (nz : ∀ r, evalPoly f.P r ≠ 0) (eq : Eqn f s b a) :
    Cell f L s b := by
  have hq : (index s b : ℤ) = (s+b/2)/b :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hb.le)
  have lim : (s+b/2)/b < (L:ℤ)+1 := by
    apply (Int.ediv_lt_iff_lt_mul hb).mpr
    rw [add_mul,one_mul]
    omega
  have rem : offset s b = (s+b/2)%b - b/2 := by
    rw [offset,hq,mul_comm]
    have := Int.emod_add_mul_ediv (s+b/2) b
    omega
  have := Int.emod_nonneg (s+b/2) hb.ne'
  have := Int.emod_lt_of_pos (s+b/2) hb
  have md : offset s b ≡ s [ZMOD b] := by
    rw [Int.modEq_iff_dvd,offset,sub_sub_cancel]
    exact Int.dvd_mul_left _ _
  have dv := (congr f.P md).dvd_iff.mpr (show b ∣ evalPoly f.P s from ⟨_,eq⟩)
  have dn : b.toNat ∣ (evalPoly f.P (offset s b)).natAbs := by
    rwa [←Int.natCast_dvd,Int.toNat_of_nonneg hb.le]
  exact ⟨by omega,by omega,by omega,dv,Nat.le_of_dvd (Int.natAbs_pos.mpr (nz _)) dn⟩

/-- A divisor larger than the square root is checked as a cofactor. -/
def pairs (n : ℕ) (test : ℕ → Bool) :=
  every n.sqrt fun i =>
    if n%(i+1)=0 then test (i+1) && test (n/(i+1)) else true

theorem pairAt {n d : ℕ} {test : ℕ → Bool} (hn : n≠0) (dv : d∣n)
    (h : pairs n test=true) : test d=true := by
  have step (i : ℕ) (div : i∣n) (le : i*i≤n) : test i=true ∧ test (n/i)=true := by
    have := Nat.pos_of_dvd_of_pos div (Nat.pos_of_ne_zero hn)
    have small := Nat.le_sqrt.mpr le
    have hit := atIndex h (i:=i-1) (by omega)
    rw [show i-1+1=i by omega,ite_eq_left (Nat.mod_eq_zero_of_dvd div)] at hit
    exact Bool.and_eq_true_iff.mp hit
  rcases le_total d (n/d) with lo|hi
  · exact (step d dv ((Nat.mul_le_mul_left d lo).trans_eq (Nat.mul_div_cancel' dv))).1
  have e := Nat.mul_div_cancel' dv
  have big := (step (n/d) ⟨d,by rw [mul_comm,e]⟩
    ((Nat.mul_le_mul_right (n/d) hi).trans_eq e)).2
  rwa [Nat.div_div_self dv hn] at big

def misses (A B C b : ℤ) : Bool :=
  let D := B^2-4*A*C
  let t : ℤ := D.natAbs.sqrt
  let fail := fun w : ℤ =>
    let a := (w-B)/(2*A)
    decide (a<1 ∨ b<a ∨ A*a^2+B*a+C≠0)
  decide (A≠0) && (nonsq 1 D || (fail t && fail (-t)))

theorem misses_sound {A B C b a : ℤ} (ha : 0<a) (hab : a≤b) (eq : A*a^2+B*a+C=0)
    (test : misses A B C b=true) : False := by
  let w := 2*A*a+B
  have e : 1*w^2=B^2-4*A*C := by unfold w; linear_combination 4*A*eq
  simp only [misses,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  obtain ⟨ne,sq|both⟩ := test
  · exact nonsq_sound sq w e
  have t : (↑(B^2-4*A*C).natAbs.sqrt : ℤ) = |w| := by
    rw [←e,one_mul,Int.natAbs_pow,Nat.sqrt_eq',Int.natCast_natAbs]
  have div : (w-B)/(2*A)=a := by
    unfold w
    rw [add_sub_cancel_right,Int.mul_ediv_cancel_left _ (by simp [ne])]
  rw [t] at both
  rcases le_total 0 w with pos|neg
  · rw [abs_of_nonneg pos,div] at both
    omega
  · rw [abs_of_nonpos neg,neg_neg,div] at both
    omega

def reject (f : Form) (H L : ℕ) (r : ℤ) (d : ℕ) :=
  let b : ℤ := d
  if 2*r < -b ∨ b ≤ 2*r then true else
  every (L+1) fun q =>
    let s := (q:ℤ)*b+r
    if s<H ∨ L*b≤s then true else
    misses (b*f.A s b) (b*f.B s b) (b*f.C s b-evalPoly f.P s) b

def check (f : Form) (H L R : ℕ) :=
  every (2*R+1) fun i =>
    let r : ℤ := (i:ℤ)-R
    pairs (evalPoly f.P r).natAbs (reject f H L r)

theorem exclude {f : Form} {s b a : ℤ} {H L R : ℕ} (hs : (H:ℤ)≤s) (ha : 0<a)
    (hab : a≤b) (bound : s<L*b) (eq : Eqn f s b a) (cell : Cell f L s b)
    (test : check f H L R=true) : (R:ℤ) < |offset s b| := by
  by_contra! h
  rw [abs_le] at h
  have hb : 0<b := by omega
  obtain ⟨le,lo,hi,dv,dn⟩ := cell
  have hit := atIndex test (i:=(offset s b+R).toNat) (by omega)
  dsimp only at hit
  rw [Int.toNat_of_nonneg (by omega : 0≤offset s b+R),add_sub_cancel_right] at hit
  have div : b.toNat ∣ (evalPoly f.P (offset s b)).natAbs := by
    rwa [←Int.natCast_dvd,Int.toNat_of_nonneg hb.le]
  have entry := pairAt (by omega) div hit
  unfold reject at entry
  rw [Int.toNat_of_nonneg hb.le,ite_eq_right (by omega)] at entry
  have bad := atIndex entry (i:=index s b) (by omega)
  dsimp only at bad
  rw [show (index s b : ℤ)*b+offset s b=s by unfold offset; ring,
    ite_eq_right (by omega)] at bad
  apply misses_sound ha hab _ bad
  unfold Eqn at eq
  linear_combination -eq

/-- The half-open convention breaks ties, and the bound holds for every multiple. -/
theorem nearest {s b q r : ℤ} (hb : 0<b) (lo : -b≤2*r) (hi : 2*r<b)
    (e : s=q*b+r) (j : ℤ) : |r| ≤ |s-j*b| ∧
    (-b≤2*(s-j*b) → 2*(s-j*b)<b → j=q) := by
  rcases lt_trichotomy j q with lt|eq|gt
  · have step := mul_le_mul_of_nonneg_right (show j+1≤q by omega) hb.le
    rw [add_mul,one_mul] at step
    rw [abs_le]
    have := le_abs_self (s-j*b)
    omega
  · rw [eq,show s-q*b=r by omega]
    exact ⟨le_rfl,fun _ _ => rfl⟩
  · have step := mul_le_mul_of_nonneg_right (show q+1≤j by omega) hb.le
    rw [add_mul,one_mul] at step
    rw [abs_le]
    have := neg_le_abs (s-j*b)
    omega

end Adynatos.ExactPartition
