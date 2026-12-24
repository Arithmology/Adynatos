import AdynatosResidues
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Adynatos.NormFactor
open Residues

/-- An inert prime occurs to even order in a norm. Strip its square from d
    until a negative symbol forces a prime shared with the other factor. -/
theorem common {d : ℕ} {a e u v : ℤ} (bad : jacobiSym a d = -1)
    (eq : (d:ℤ)*e = u^2-a*v^2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ (p:ℤ) ∣ e ∧ jacobiSym a p = -1 := by
  induction d using Nat.strong_induction_on generalizing u v with
  | ind d ih =>
    have nz : d ≠ 0 := by rintro rfl; simp at bad
    obtain ⟨p,hp,pd,jp⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one bad
    by_cases pe : (p:ℤ) ∣ e
    · exact ⟨p,hp,pd,pe,jp⟩
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := jacobiSym.prime_dvd_of_eq_neg_one jp
      (x:=u) (y:=v) (eq ▸ dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr pd) e)
    obtain ⟨t,rfl⟩ := pd
    have ne : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have next : (t:ℤ)*e = p*(x^2-a*y^2) := by
      apply mul_left_cancel₀ ne
      push_cast at eq
      linear_combination eq
    have pt := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (show (p:ℤ) ∣ (t:ℤ)*e from ⟨_,next⟩)
    obtain ⟨r,rfl⟩ := Int.natCast_dvd_natCast.mp (pt.resolve_right pe)
    have rn : r ≠ 0 := by rintro rfl; simp at nz
    have lt : r < p*(p*r) := by
      have grow (k : ℕ) (hk : k ≠ 0) : k < p*k := by
        simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hk)
      exact (grow r rn).trans (grow _ (mul_ne_zero hp.ne_zero rn))
    have jr : jacobiSym a r = -1 := by
      rw [jacobiSym.mul_right' a hp.ne_zero (mul_ne_zero hp.ne_zero rn),
          jacobiSym.mul_right' a hp.ne_zero rn, jp] at bad
      linarith
    have reduced : (r:ℤ)*e = x^2-a*y^2 := by
      apply mul_left_cancel₀ ne
      push_cast at next
      linear_combination next
    obtain ⟨q,hq,qr,qe,jq⟩ := ih r lt jr reduced
    exact ⟨q,hq,dvd_mul_of_dvd_right (dvd_mul_of_dvd_right qr _) _,qe,jq⟩

/-- A constant polynomial combination limits the possible shared primes. -/
theorem reject {a d e u v g k s t : ℤ}
    (eq : g*d*e = u^2-a*v^2) (comb : s*d+t*e = k)
    (hd : 0 ≤ d) (odd : d.natAbs % 2 = 1)
    (bad : jacobiSym a (d.natAbs % (4*a.natAbs)) = -1)
    (exclude : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ (g*k).natAbs →
      (p:ℤ) ∣ g*d → (p:ℤ) ∣ g*e → jacobiSym a p ≠ -1) : False := by
  rw [← jacobiSym.mod_right a (Nat.odd_iff.mpr odd)] at bad
  have fac : (d.natAbs:ℤ)*(g*e) = u^2-a*v^2 := by
    rw [Int.natCast_natAbs,abs_of_nonneg hd]
    linear_combination eq
  obtain ⟨p,hp,pd,pe,jp⟩ := common bad fac
  have two : p ≠ 2 := by rintro rfl; omega
  have pg := dvd_mul_of_dvd_right (Int.natCast_dvd.mpr pd) g
  apply exclude p hp two _ pg pe jp
  apply Int.natCast_dvd.mp
  rw [show g*k = s*(g*d)+t*(g*e) by linear_combination -g*comb]
  exact dvd_add (dvd_mul_of_dvd_right pg _) (dvd_mul_of_dvd_right pe _)

/-- A positive divisor of a sum of squares cannot have odd part 3 mod 4
    if no prime divides both factors and the second summand's root. -/
theorem rejectSum {d e x y s t w : ℤ} (eq : d*e = x^2+y^2)
    (unit : s*d+t*e+w*y = 1) (pos : 0 < d) (bad : d%4 = 3 ∨ d%8 = 6) : False := by
  obtain ⟨n,g,hn,fac,hg⟩ : ∃ n : ℕ, ∃ g : ℤ, n%4 = 3 ∧ d = n*g ∧ g ∣ 2 := by
    rcases bad with h|h
    · exact ⟨d.toNat,1,by omega,by omega,one_dvd _⟩
    · exact ⟨(d/2).toNat,2,by omega,by omega,dvd_refl _⟩
  have neg : jacobiSym (-1) n = -1 := by
    rw [jacobiSym.mod_right (-1) (Nat.odd_iff.mpr (by omega : n%2 = 1))]
    change jacobiSym (-1) (n%4) = -1
    norm_num [hn]
  have norm : (n:ℤ)*(g*e) = x^2-(-1)*y^2 := by rw [← mul_assoc,← fac,eq]; ring
  obtain ⟨p,hp,pn,pe,jp⟩ := common neg norm
  let _ : Fact p.Prime := ⟨hp⟩
  have pd : (p:ℤ) ∣ d := by rw [fac]; exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr pn) _
  have py := (jacobiSym.prime_dvd_of_eq_neg_one jp (x:=x) (y:=y)
    (norm ▸ dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr pn) (g*e))).2
  have pg : (p:ℤ) ∣ g := by
    rw [show g = s*g*d+t*(g*e)+w*g*y by linear_combination -g*unit]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right pd _) (dvd_mul_of_dvd_right pe _))
      (dvd_mul_of_dvd_right py _)
  have two : p ∣ 2 := by exact_mod_cast dvd_trans pg hg
  obtain rfl : p = 2 := Nat.le_antisymm (Nat.le_of_dvd (by decide) two) hp.two_le
  omega

/-- A discriminant can vary with the parameter. If it agrees with a
    constant times a square modulo d, apply the constant norm obstruction.
    The extra factor r in the combination accounts for the changed root. -/
theorem variableNormPow {m : ℕ} {a d e u v D l r h s t k g : ℤ} {n : ℕ}
    (fac : d*e = u^2-D*v^2) (change : l^2*D-a*r^2 = d*h)
    (comb : s*d+t*(r*l^2*e) = k) (strip : d=n*g) (small : g ∣ 2^m)
    (odd : n%2=1) (bad : jacobiSym a (n % (4*a.natAbs)) = -1)
    (exclude : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k.natAbs →
      (p:ℤ) ∣ d → (p:ℤ) ∣ r*l^2*e → jacobiSym a p ≠ -1) : False := by
  rw [← jacobiSym.mod_right a (Nat.odd_iff.mpr odd)] at bad
  have norm : (n:ℤ)*(g*(l^2*e+h*v^2)) = (l*u)^2-a*(r*v)^2 := by
    rw [← mul_assoc,← strip]
    linear_combination l^2*fac - v^2*change
  obtain ⟨p,hp,pn,pe,jp⟩ := common bad norm
  have two : p ≠ 2 := by rintro rfl; omega
  have pg : ¬ (p:ℤ) ∣ g := by
    intro hit
    have le : p ∣ 2 := hp.dvd_of_dvd_pow (n:=m) (by exact_mod_cast dvd_trans hit small)
    exact two (Nat.le_antisymm (Nat.le_of_dvd (by decide) le) hp.two_le)
  have pd : (p:ℤ) ∣ (n:ℤ) := Int.natCast_dvd_natCast.mpr pn
  let _ : Fact p.Prime := ⟨hp⟩
  have pv := (jacobiSym.prime_dvd_of_eq_neg_one jp (x:=l*u) (y:=r*v)
    (norm ▸ dvd_mul_of_dvd_left pd _)).2
  have left : (p:ℤ) ∣ d := by rw [strip]; exact dvd_mul_of_dvd_left pd _
  have right : (p:ℤ) ∣ r*l^2*e := by
    have hit := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd pe).resolve_left pg
    rw [show r*l^2*e=r*(l^2*e+h*v^2)-h*v*(r*v) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hit _) (dvd_mul_of_dvd_right pv _)
  apply exclude p hp two _ left right jp
  apply Int.natCast_dvd.mp
  rw [← comb]
  exact dvd_add (dvd_mul_of_dvd_right left _) (dvd_mul_of_dvd_right right _)

theorem variableNorm {a d e u v D l r h s t k g : ℤ} {n : ℕ}
    (fac : d*e = u^2-D*v^2) (change : l^2*D-a*r^2 = d*h)
    (comb : s*d+t*(r*l^2*e) = k) (strip : d=n*g) (small : g ∣ 2)
    (odd : n%2=1) (bad : jacobiSym a (n % (4*a.natAbs)) = -1)
    (exclude : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k.natAbs →
      (p:ℤ) ∣ d → (p:ℤ) ∣ r*l^2*e → jacobiSym a p ≠ -1) : False :=
  variableNormPow (m:=1) fac change comb strip (by simpa using small) odd bad exclude

/-- If d divides u² − a(lr)², we may remove l² from d and l from u.
    Every negative character on an odd divisor of the quotient must
    come from a prime shared with the remaining scale r. -/
theorem squareDivisor {d u a l r g : ℤ} {n : ℕ}
    (div : d ∣ u^2-a*(l*r)^2) (strip : d=n*g*l^2) (hl : l ≠ 0)
    (odd : n%2=1) (bad : jacobiSym a (n % (4*a.natAbs)) = -1)
    (exclude : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ r.natAbs → jacobiSym a p ≠ -1) :
    False := by
  obtain ⟨z,hz⟩ := div
  rw [strip] at hz
  have lu : l^2 ∣ u^2 := by
    refine ⟨a*r^2+n*g*z, ?_⟩
    linear_combination hz
  obtain ⟨v,hv⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp lu
  have h : v^2-a*r^2 = (n:ℤ)*(g*z) := by
    rw [hv] at hz
    apply mul_left_cancel₀ (pow_ne_zero 2 hl)
    linear_combination hz
  rw [← jacobiSym.mod_right a (Nat.odd_iff.mpr odd)] at bad
  obtain ⟨p,hp,pn,jp⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one bad
  have two : p ≠ 2 := by rintro rfl; omega
  let _ : Fact p.Prime := ⟨hp⟩
  have pd : (p:ℤ) ∣ v^2-a*r^2 := by
    rw [h]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr pn) _
  exact exclude p hp two (Int.natCast_dvd.mp (jacobiSym.prime_dvd_of_eq_neg_one jp pd).2) jp

def column (m : ℕ) (f : Form ℤ) (r : ℤ) :=
  (residues m).flatMap fun s => values m f [r,s]

/-- At fixed x, compare the two sides f(x,y) and h(x,z) independently.
    Only residues allowing equality need an obstructing factor. -/
theorem choose (m : ℕ) (f h d e : Form ℤ) (ds es : List ℤ) (x y z : ℤ)
    (pos : 0<m) (eq : eval f [x,y] = eval h [x,z])
    (cert : ((residues m).all fun r => decide (∀ i ∈ values m d [r], ∀ j ∈ values m e [r],
      i ∈ ds ∨ j ∈ es) || apart (column m f r) (column m h r)) = true) :
    eval d [x] % (m:ℤ) ∈ ds ∨ eval e [x] % (m:ℤ) ∈ es := by
  have mem (a : Form ℤ) (b : ℤ) : eval a [x,b] % m ∈ column m a (x % m) :=
    List.mem_flatMap.mpr ⟨_,memResidues m pos b,sound m pos a [x,b]⟩
  rcases Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp cert _ (memResidues m pos x)) with ok|no
  · exact of_decide_eq_true ok _ (sound m pos d [x]) _ (sound m pos e [x])
  · have ne := of_decide_eq_true (List.all_eq_true.mp no _ (mem f y))
    rw [eq] at ne
    exact False.elim (ne (mem h z))

end Adynatos.NormFactor
