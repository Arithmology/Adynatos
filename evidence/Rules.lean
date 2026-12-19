import Sieve

namespace Adynatos
set_option maxHeartbeats 1500000

/- A closed region rules out any path from a start state to a goal. -/
inductive Path (edges : List (ℕ × ℕ)) (s : ℕ) : ℕ → Prop where
  | start : Path edges s s
  | step {x y : ℕ} : Path edges s x → (x,y) ∈ edges → Path edges s y

def Separated (start goal : List ℕ) (edges : List (ℕ × ℕ)) : Prop :=
  ∀ s ∈ start, ∀ g ∈ goal, ¬ Path edges s g

theorem separation {start goal closed : List ℕ} {edges : List (ℕ × ℕ)}
    (hs : ∀ s ∈ start, s ∈ closed)
    (hg : ∀ g ∈ goal, g ∉ closed)
    (he : ∀ e ∈ edges, e.1 ∈ closed → e.2 ∈ closed) :
    Separated start goal edges := by
  intro s h g hit path
  apply hg g hit
  clear hit
  induction path with
  | start => exact hs s h
  | step _ edge ih => exact he _ edge ih

def direct (a b c : ℤ) (n m : ℕ) : Bool :=
  every m fun x => every m fun y =>
    decide ((a*(y:ℤ)^2+b)%m ≠ (c*(x:ℤ)^n)%m)

theorem direct_sound {a b c : ℤ} {n m : ℕ} (hm : 0 < m)
    (h : direct a b c n m = true) : ∀ x y : ℤ, a*y^2+b ≠ c*x^n := by
  intro x y he
  have pm : 0 < (m:ℤ) := by omega
  have step := atIndex h (i := (x%(m:ℤ)).toNat)
    (by have := Int.emod_lt_of_pos x pm;omega)
  have e := atIndex step (i := (y%(m:ℤ)).toNat)
    (by have := Int.emod_lt_of_pos y pm;omega)
  rw [decide_eq_true_eq, Int.toNat_of_nonneg (Int.emod_nonneg x pm.ne'),
    Int.toNat_of_nonneg (Int.emod_nonneg y pm.ne')] at e
  apply e
  have hx := (Int.ModEq.refl c).mul ((Int.mod_modEq x (m:ℤ)).pow n)
  have hy := ((Int.ModEq.refl a).mul ((Int.mod_modEq y (m:ℤ)).pow 2)).add (Int.ModEq.refl b)
  rw [he] at hy
  exact (hy.trans hx.symm).eq

def evalPoly : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c::cs, x => c+x*evalPoly cs x

theorem constant_mod (A : List ℤ) (d : ℤ) :
    evalPoly A d ≡ evalPoly A 0 [ZMOD d] := by
  cases A with
  | nil => exact Int.ModEq.refl _
  | cons c cs =>
    simp only [evalPoly, zero_mul, add_zero]
    exact Int.add_mul_emod_self_left c d (evalPoly cs d)

def nonsq (a b : ℤ) : Bool :=
  if a=0 then decide (b≠0) else
  let z := b/a
  decide (b%a ≠ 0 ∨ z<0 ∨ z.natAbs.sqrt^2 ≠ z.natAbs)

theorem nonsq_sound {a b : ℤ} (h : nonsq a b = true) (y : ℤ) (e : a*y^2=b) : False := by
  subst b
  unfold nonsq at h
  split at h
  · next ha => simp [ha] at h
  · next ha =>
      have hz : (y^2).natAbs = y.natAbs^2 := by
        apply Int.ofNat_inj.mp
        rw [Int.natCast_pow,Int.natAbs_sq,Int.natAbs_of_nonneg (sq_nonneg _)]
      have hm := Int.dvd_iff_emod_eq_zero.mp (Int.dvd_mul_right a (y^2))
      simp [Int.mul_ediv_cancel_left _ ha,hm,not_lt_of_ge (sq_nonneg y),hz,Nat.sqrt_eq'] at h

def polyCheck (A B : List ℤ) (lo : ℕ) : Bool :=
  every (evalPoly B 0).natAbs fun k =>
    if lo ≤ k+1 ∧ (evalPoly B 0).natAbs%(k+1)=0 then
      nonsq (evalPoly A (k+1:ℕ)) (evalPoly B (k+1:ℕ)) else true

def PolyExcluded (A B : List ℤ) (lo : ℕ) : Prop :=
  ∀ d y : ℤ, (lo:ℤ) ≤ d → evalPoly A d*y^2 ≠ evalPoly B d

theorem poly_sound {A B : List ℤ} {lo : ℕ}
    (h0 : 0 < lo ∧ evalPoly A 0=0 ∧ evalPoly B 0 ≠ 0)
    (ok : polyCheck A B lo = true) : PolyExcluded A B lo := by
  intro d y hd he
  obtain ⟨hl,ha,hb⟩ := h0
  have dp : 0 < d := by omega
  have da := constant_mod A d
  rw [ha] at da
  have dv : d ∣ evalPoly B 0 := by
    apply (constant_mod B d).dvd_iff.mp
    rw [←he]
    exact Int.dvd_mul_of_dvd_left (Int.modEq_zero_iff_dvd.mp da)
  have dn : d.toNat ∣ (evalPoly B 0).natAbs := by
    rw [←Int.natCast_dvd,Int.toNat_of_nonneg dp.le]
    exact dv
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) dn
  have e := atIndex ok (i:=d.toNat-1) (by omega)
  rw [show d.toNat-1+1=d.toNat by omega,ite_eq_left (And.intro (by omega) (Nat.mod_eq_zero_of_dvd dn)),
      Int.toNat_of_nonneg dp.le] at e
  exact nonsq_sound e y he

end Adynatos
