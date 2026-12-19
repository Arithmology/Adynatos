import Sieve
namespace Adynatos
set_option maxHeartbeats 1500000

/- Packed hints are completely untrusted. A supplied integer v succeeds only
   when substitution proves that two successive squares bracket the target. -/
def between (a b p f v : ℕ) : Bool :=
  let n := 4*p*p*p
  let d := b*f*f
  (d+a*v*v < n && n < d+a*(v+1)*(v+1))

def cell (a b p f v : ℕ) (mods : List ℕ) : Bool :=
  between a b p f v || mods.any (checkLocal a b p f)

def line (a b L p₀ f data : ℕ) (mods : List ℕ) : Bool :=
  if f = 0 ∨ L < p₀ then true else
  let cut := data % 65536
  (cut = 0 || 4*(p₀+a*(cut-1))^3 < b*f^2) &&
    every ((L-p₀)/a+1-cut) fun l =>
      let p := p₀+a*(cut+l)
      let v := (data >>> (16+24*l)) % 16777216
      if p = 0 then true else cell a b p f v mods

def batch (a b L M r : ℕ) (mods : List ℕ) (lo len : ℕ) (data : List (List ℕ)) : Bool :=
  every len fun l =>
    let i := lo+l
    let j₀ := i^3%(3*a)
    let p₀ := r*i^2%a
    if M<j₀ then true else
      every ((M-j₀)/(3*a)+1) fun j =>
        line a b L p₀ (j₀+3*a*j) ((data[l]?.getD [])[j]?.getD 0) mods

theorem cell_ok {a b p f w v : ℕ} {mods : List ℕ}
    (h : a*w^2+b*f^2 = 4*p^3)
    (ok : cell a b p f v mods = true) :
    ∃ m ∈ mods, checkLocal a b p f m = true := by
  rcases Bool.or_eq_true_iff.mp ok with h₁|h₂
  · unfold between at h₁
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁
    have hh : b*f*f + a*w*w = 4*p*p*p := by linear_combination h
    rcases le_or_gt w v with e|e
    · have hlt := Nat.mul_le_mul_left a (Nat.mul_self_le_mul_self e)
      rw [←mul_assoc, ←mul_assoc] at hlt
      omega
    · have hlt := Nat.mul_le_mul_left a (Nat.mul_self_le_mul_self (show v+1 ≤ w by omega))
      rw [←mul_assoc, ←mul_assoc] at hlt
      omega
  · exact List.any_eq_true.mp h₂

theorem line_ok {a b L p₀ f data : ℕ} {mods : List ℕ}
    (ok : line a b L p₀ f data mods = true)
    (ha : 0 < a) {p w : ℕ} (hp : 0 < p) (hf : 0 < f)
    (hpl : p ≤ L) (ep : p%a=p₀)
    (h : a*w^2+b*f^2=4*p^3) :
    ∃ m ∈ mods, checkLocal a b p f m = true := by
  have pq : p₀+a*(p/a)=p := by rw [←ep,Nat.mod_add_div]
  unfold line at ok
  rw [ite_eq_right (by omega : ¬(f=0 ∨ L<p₀))] at ok
  obtain ⟨step,rest⟩ := Bool.and_eq_true_iff.mp ok
  let cut := data%65536
  have lower : cut ≤ p/a := by
    by_contra! hlt
    have bad : 4*(p₀+a*(cut-1))^3 < b*f^2 := by
      exact of_decide_eq_true ((Bool.or_eq_true_iff.mp step).resolve_left
        (by simp only [decide_eq_true_eq];change cut ≠ 0;intro hz;rw [hz] at hlt;exact Nat.not_lt_zero _ hlt))
    have cl := Nat.mul_le_mul_left a (show p/a ≤ cut-1 by omega)
    have pw := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show p ≤ p₀+a*(cut-1) by omega) 3)
    omega
  have upper : p/a ≤ (L-p₀)/a := by
    rw [Nat.le_div_iff_mul_le ha,mul_comm]
    omega
  have e := atIndex rest (i := p/a-cut) (by change p/a-cut < (L-p₀)/a+1-cut; omega)
  dsimp only at e
  rw [show data%65536+(p/a-cut) = p/a by unfold cut at *;omega,pq,ite_eq_right hp.ne'] at e
  exact cell_ok h e

def Span (a b L M r : ℕ) (mods : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ i p f w : ℕ, lo ≤ i → i < hi → 0 < p → 0 < f → p ≤ L → f ≤ M →
    p%a = r*i^2%a → f%(3*a) = i^3%(3*a) → a*w^2+b*f^2=4*p^3 →
    ∃ m ∈ mods, checkLocal a b p f m = true

theorem join {a b L M r i j k : ℕ} {mods : List ℕ}
    (left : Span a b L M r mods i j) (right : Span a b L M r mods j k) :
    Span a b L M r mods i k := by
  intro t p f w lo hi
  rcases lt_or_ge t j with h|h
  · exact left t p f w lo h
  · exact right t p f w h hi

theorem batch_ok {a b L M r lo hi : ℕ} {mods : List ℕ} {data : List (List ℕ)}
    (ha : 0 < a) (ok : batch a b L M r mods lo (hi-lo) data = true) :
    Span a b L M r mods lo hi := by
  intro i p f w hlo hhi hp hf pl fm ep ef h
  have e := atIndex ok (i:=i-lo) (by omega)
  have f1 : i^3%(3*a)+3*a*(f/(3*a))=f := by rw [←ef,Nat.mod_add_div]
  dsimp only at e
  rw [Nat.add_sub_of_le hlo, ite_eq_right (by omega : ¬ M < i^3%(3*a))] at e
  have hh : f/(3*a) ≤ (M-i^3%(3*a))/(3*a) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 3*a),mul_comm]
    omega
  have t := atIndex e (Nat.lt_succ_of_le hh)
  rw [f1] at t
  exact line_ok t ha hp hf pl ep h

end Adynatos
