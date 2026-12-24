import AdynatosResidues
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/- A quadratic identity H*T = U^2 + d*V^2 on the integer points of a curve
   (Grechuk and Go, arXiv:2610.18916, Proposition 2). If the Jacobi symbol of -d at the
   part of H that the residue tables fix is -1, a prime p with symbol -1 divides H, T,
   U and V. A Bezout identity bounds p, and a sweep modulo each remaining prime finds
   no common zero. Two identities that each settle part of the residue classes combine
   when their parts cover every solution. -/
namespace Adynatos.QuadraticIdentity
open Adynatos.Residues

/-- Descent on n: each prime with symbol -1 divides u and v, so either it divides t
    or its square divides n, and the quotient keeps the symbol -1. -/
theorem common_prime (d : ℤ) : ∀ (n : ℕ) (t u v : ℤ), jacobiSym (-d) n = -1 →
    (n : ℤ) * t = u ^ 2 + d * v ^ 2 →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ jacobiSym (-d) p = -1 ∧
      (p : ℤ) ∣ t ∧ (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t u v hJ hn
    obtain ⟨p, hp, hpn, hJp⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
    have := Fact.mk hp
    have hdiv : (p : ℤ) ∣ u ^ 2 - (-d) * v ^ 2 := by
      have e : u ^ 2 - (-d) * v ^ 2 = (n : ℤ) * t := by rw [hn]; ring
      rw [e]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpn) t
    obtain ⟨hu, hv⟩ := jacobiSym.prime_dvd_of_eq_neg_one hJp hdiv
    by_cases ht : (p : ℤ) ∣ t
    · exact ⟨p, hp, hpn, hJp, ht, hu, hv⟩
    · obtain ⟨u', rfl⟩ := hu
      obtain ⟨v', rfl⟩ := hv
      have hn0 : n ≠ 0 := by
        rintro rfl
        simp at hJ
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have h2 : (p : ℤ) ^ 2 ∣ (n : ℤ) * t := ⟨u' ^ 2 + d * v' ^ 2, by rw [hn]; ring⟩
      have h3 : (p : ℤ) ^ 2 ∣ (n : ℤ) := hpz.pow_dvd_of_dvd_mul_right 2 ht h2
      have h4 : p ^ 2 ∣ n := by exact_mod_cast h3
      obtain ⟨m, rfl⟩ := h4
      have hm0 : m ≠ 0 := by
        rintro rfl
        simp at hn0
      have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
      have hlt : m < p ^ 2 * m := by
        have : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hp.one_lt
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) this
      have hJm : jacobiSym (-d) m = -1 := by
        rw [jacobiSym.mul_right' _ hp2 hm0, jacobiSym.pow_right, hJp] at hJ
        simpa using hJ
      have hm : (m : ℤ) * t = u' ^ 2 + d * v' ^ 2 := by
        have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
        apply mul_left_cancel₀ hp0
        push_cast at hn
        linear_combination hn
      obtain ⟨q, hq, hqm, hJq, hqt, hqu, hqv⟩ := ih m hlt t u' v' hJm hm
      exact ⟨q, hq, dvd_mul_of_dvd_right hqm _, hJq, hqt,
        dvd_mul_of_dvd_right hqu _, dvd_mul_of_dvd_right hqv _⟩

/-- Strip a known factor s of H and keep the sign of the cofactor out of the way. -/
theorem witness {d H T U V : ℤ} (s : ℕ) (hs : (s : ℤ) ∣ H)
    (iden : H * T = U ^ 2 + d * V ^ 2) (hJ : jacobiSym (-d) (H / s).natAbs = -1) :
    ∃ p : ℕ, p.Prime ∧ jacobiSym (-d) p = -1 ∧ (p : ℤ) ∣ H ∧ (p : ℤ) ∣ s * T ∧
      (p : ℤ) ∣ U ∧ (p : ℤ) ∣ V := by
  obtain ⟨k, hk⟩ := hs
  have hs0 : (s : ℤ) ≠ 0 := by
    rintro h
    rw [h, Int.ediv_zero] at hJ
    simp at hJ
  have hq : H / s = k := by rw [hk]; exact Int.mul_ediv_cancel_left k hs0
  rw [hq] at hJ
  have lift : ∀ p : ℕ, p ∣ k.natAbs → (p : ℤ) ∣ H := fun p h => by
    rw [hk]; exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr h) _
  rcases Int.natAbs_eq k with h | h
  · obtain ⟨p, hp, hpn, hJp, ht, hu, hv⟩ :=
      common_prime d k.natAbs (s * T) U V hJ (by rw [← h, ← iden, hk]; ring)
    exact ⟨p, hp, hJp, lift p hpn, ht, hu, hv⟩
  · obtain ⟨p, hp, hpn, hJp, ht, hu, hv⟩ :=
      common_prime d k.natAbs (-(s * T)) U V hJ
        (by rw [← iden, hk]; linear_combination (-(s * T)) * h)
    exact ⟨p, hp, hJp, lift p hpn, (dvd_neg).mp ht, hu, hv⟩

/-- Reciprocity for a top argument that is 1 mod 4. -/
theorem reciprocal {a : ℤ} (ha : a % 4 = 1) {m : ℕ} (hm : Odd m) :
    jacobiSym a m = jacobiSym m a.natAbs := by
  obtain ⟨A, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hA : A % 4 = 1 := by omega
    simpa using jacobiSym.quadratic_reciprocity_one_mod_four hA hm
  · have hA : A % 4 = 3 := by omega
    rw [jacobiSym.neg _ hm, Int.natAbs_neg, Int.natAbs_natCast]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hm) with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h, one_mul]
      exact jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) h
    · rw [ZMod.χ₄_nat_three_mod_four h, jacobiSym.quadratic_reciprocity_three_mod_four hA h]
      ring

/-- When a is 1 mod 8 the prime 2 splits, so J(a | n) depends on n mod |a| alone,
    even for even n: no residue table at 2 is needed. -/
theorem splits {a : ℤ} (ha : a % 8 = 1) {n : ℕ} (hn : 0 < n) (k : ℕ) (rs : List ℕ)
    (hk : a.natAbs = k) (hr : n % k ∈ rs) (bad : ∀ r ∈ rs, jacobiSym r k = -1) :
    jacobiSym a n = -1 := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have two : jacobiSym a 2 = 1 := by
    rw [jacobiSym.mod_left, show a % ((2 : ℕ) : ℤ) = 1 by push_cast; omega]
    exact jacobiSym.one_left 2
  have hk8 : k % 8 = 1 ∨ k % 8 = 7 := by omega
  have twok : jacobiSym 2 k = 1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
    rcases hk8 with h | h <;> simp [h, show k % 2 = 1 by omega]
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [jacobiSym.mul_right' a (pow_ne_zero _ two_ne_zero) hm0, jacobiSym.pow_right, two, one_pow,
    one_mul, reciprocal (by omega) hm, hk]
  have lift : jacobiSym ((2 ^ e * m : ℕ) : ℤ) k = jacobiSym (m : ℤ) k := by
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.pow_left, twok, one_pow, one_mul]
  rw [← lift, jacobiSym.mod_left]
  have : ((2 ^ e * m : ℕ) : ℤ) % (k : ℤ) = (((2 ^ e * m) % k : ℕ) : ℤ) := by push_cast; rfl
  rw [this]
  exact bad _ hr

/-- A prime dividing a power of a product of primes is one of them. -/
theorem listed {p : ℕ} (hp : p.Prime) : ∀ (l : List ℕ) (e : ℕ), (∀ q ∈ l, q.Prime) →
    p ∣ l.prod ^ e → p ∈ l
  | [], e, _, h => by
    simp only [List.prod_nil, one_pow, Nat.dvd_one] at h
    exact absurd h hp.one_lt.ne'
  | q :: l, e, hl, h => by
    have h' := hp.dvd_of_dvd_pow h
    rw [List.prod_cons] at h'
    rcases (Nat.Prime.dvd_mul hp).mp h' with h'' | h''
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp
        (hl q List.mem_cons_self)).mp h''))
    · exact List.mem_cons_of_mem _ (listed hp l 1 (fun r hr => hl r (List.mem_cons_of_mem _ hr))
        (by simpa using h''))

/-- The symbol from the residue of n modulo 4|a|, when the residue is one of a listed few. -/
theorem symbols {a : ℤ} {n : ℕ} (k : ℕ) (rs : List ℕ) (hk : 4 * a.natAbs = k) (odd : n % 2 = 1)
    (hr : n % k ∈ rs) (bad : ∀ r ∈ rs, jacobiSym a r = -1) : jacobiSym a n = -1 := by
  rw [jacobiSym.mod_right a (Nat.odd_iff.mpr odd), hk]
  exact bad _ hr

/-- A prime dividing N is among the listed primes whose power N divides. -/
theorem bounded {p : ℕ} (hp : p.Prime) {N : ℤ} (hN : (p : ℤ) ∣ N) (l : List ℕ) (e : ℕ)
    (hl : ∀ q ∈ l, q.Prime) (cover : N.natAbs ∣ l.prod ^ e) : p ∈ l :=
  listed hp l e hl (dvd_trans (Int.natCast_dvd.mp hN) cover)

/-- A prime with symbol -1 does not divide the stripped factor s. -/
theorem strip {d T : ℤ} {p s : ℕ} (hp : p.Prime) (hJ : jacobiSym (-d) p = -1)
    (hs : (p : ℤ) ∣ s * T) (l : List ℕ) (e : ℕ) (hl : ∀ q ∈ l, q.Prime)
    (cover : s ∣ l.prod ^ e) (good : ∀ q ∈ l, jacobiSym (-d) q ≠ -1) : (p : ℤ) ∣ T := by
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hs with h | h
  · exact absurd hJ (good p (listed hp l e hl (dvd_trans (Int.natCast_dvd_natCast.mp h) cover)))
  · exact h

/-- U^2 + d V^2 is positive for d > 0 when U and V never vanish together. -/
theorem norm_pos {U V E G d N : ℤ} (hd : 0 < d) (hN : N ≠ 0) (e : N = E * U + G * V) :
    0 < U ^ 2 + d * V ^ 2 := by
  rcases eq_or_ne U 0 with hU | hU
  · rcases eq_or_ne V 0 with hV | hV
    · exact absurd (by rw [e, hU, hV]; ring) hN
    · have : 0 < V ^ 2 := by positivity
      nlinarith [sq_nonneg U]
  · have : 0 < U ^ 2 := by positivity
    nlinarith [sq_nonneg V]

/-- A nonnegative factor of a positive product is positive. -/
theorem left_pos {H T R : ℤ} (h : H * T = R) (hR : 0 < R) (hH : 0 ≤ H) : 0 < H := by
  rcases hH.lt_or_eq with hH | hH
  · exact hH
  · rw [← hH, zero_mul] at h; omega

/-- The other factor's sign: a positive product with a nonnegative cofactor. -/
theorem right_pos {H T R : ℤ} (h : H * T = R) (hR : 0 < R) (hT : 0 ≤ T) : 0 < H := by
  rcases lt_or_ge 0 H with hH | hH
  · exact hH
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hH hT]

/-- S^2 * W = D with D > 0 forces W ≥ 0. On a curve y^3 + a y^2 + b y + c = 0, F_y^2 * W = -Δ(x)
    for W = 3y^2 + 2ay + 4b - a^2, so W ≥ 0 wherever the discriminant Δ is negative. -/
theorem disc_nonneg {S W D : ℤ} (h : S ^ 2 * W = D) (hD : 0 < D) : 0 ≤ W := by
  by_contra hW
  have : S ^ 2 * W ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg S) (by omega)
  linarith

/-- Every variable index of a form is below k. -/
def within {α} (k : ℕ) : Form α → Bool
  | .atom _ | .lit _ => true
  | .var i => decide (i < k)
  | .add a b | .sub a b | .mul a b => within k a && within k b
  | .neg a | .pow a _ => within k a

theorem eval_take (k : ℕ) (xs : List ℤ) : ∀ f : Form ℤ, within k f = true →
    eval f xs = eval f (xs.take k)
  | .atom _, _ | .lit _, _ => rfl
  | .var i, h => by
    simp only [within, decide_eq_true_eq] at h
    simp [eval, h]
  | .add a b, h | .sub a b, h | .mul a b, h => by
    simp only [within, Bool.and_eq_true] at h
    simp only [eval, eval_take k xs a h.1, eval_take k xs b h.2]
  | .neg a, h | .pow a _, h => by
    simp only [within] at h
    simp only [eval, eval_take k xs a h]

/-- Each listed form is divisible by m at the point. -/
def AllDvd (m : ℤ) (xs : List ℤ) : List (Form ℤ) → Prop
  | [] => True
  | f :: fs => m ∣ eval f xs ∧ AllDvd m xs fs

theorem allDvd_mem {m : ℤ} {xs : List ℤ} : ∀ {fs : List (Form ℤ)}, AllDvd m xs fs →
    ∀ f ∈ fs, m ∣ eval f xs
  | [], _, f, h => absurd h List.not_mem_nil
  | g :: gs, ⟨hg, hgs⟩, f, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact hg
    · exact allDvd_mem hgs f h

/-- Evaluation commutes with reducing the point modulo m. -/
theorem eval_mod (m : ℤ) (xs : List ℤ) : ∀ f : Form ℤ, eval f xs ≡ eval f (xs.map (· % m)) [ZMOD m]
  | .atom _ | .lit _ => Int.ModEq.refl _
  | .var i => by
    simp only [eval, List.getElem?_map]
    rcases xs[i]? with _ | x
    · exact Int.ModEq.refl _
    · exact (Int.mod_modEq x m).symm
  | .add a b => (eval_mod m xs a).add (eval_mod m xs b)
  | .sub a b => (eval_mod m xs a).sub (eval_mod m xs b)
  | .mul a b => (eval_mod m xs a).mul (eval_mod m xs b)
  | .neg a => (eval_mod m xs a).neg
  | .pow a n => (eval_mod m xs a).pow n

/-- At every residue point that solves f modulo m, d lies in rs. Direct evaluation keeps
    the kernel's work to one number per node. -/
def scan (m : ℕ) (f d : Form ℤ) (rs : List ℤ) : ℕ → List ℤ → Bool
  | 0, xs => eval f xs % m != 0 || decide (eval d xs % m ∈ rs)
  | n+1, xs => (residues m).all fun r => scan m f d rs n (xs ++ [r])

theorem restrict (m : ℕ) (f d : Form ℤ) (rs xs : List ℤ) (pos : 0 < m)
    (cert : scan m f d rs xs.length [] = true) (h : eval f xs = 0) :
    eval d xs % (m : ℤ) ∈ rs := by
  have specialize (ys zs : List ℤ) (ok : scan m f d rs ys.length zs = true) :
      scan m f d rs 0 (zs ++ ys.map (· % (m : ℤ))) = true := by
    induction ys generalizing zs with
    | nil => simpa using ok
    | cons y ys ih =>
      rw [List.length_cons, scan] at ok
      simpa only [List.map_cons, List.append_assoc, List.singleton_append]
        using ih _ (List.all_eq_true.mp ok _ (memResidues m pos y))
  have ok := specialize xs [] cert
  rw [List.nil_append, scan] at ok
  have hf := (eval_mod (m : ℤ) xs f).eq
  rw [h] at hf
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at ok
  rcases ok with ok | ok
  · exact absurd (by simpa using hf.symm) ok
  · rw [(eval_mod (m : ℤ) xs d).eq]; exact ok

/-- At every residue point that solves f modulo m, d lies in rs or e lies in ts. -/
def scanOr (m : ℕ) (f d e : Form ℤ) (rs ts : List ℤ) : ℕ → List ℤ → Bool
  | 0, xs => eval f xs % m != 0 || decide (eval d xs % m ∈ rs) || decide (eval e xs % m ∈ ts)
  | n+1, xs => (residues m).all fun r => scanOr m f d e rs ts n (xs ++ [r])

/-- Two identities that each settle part of the residue classes: every solution falls in
    the part of one of them. -/
theorem restrict_or (m : ℕ) (f d e : Form ℤ) (rs ts xs : List ℤ) (pos : 0 < m)
    (cert : scanOr m f d e rs ts xs.length [] = true) (h : eval f xs = 0) :
    eval d xs % (m : ℤ) ∈ rs ∨ eval e xs % (m : ℤ) ∈ ts := by
  have specialize (ys zs : List ℤ) (ok : scanOr m f d e rs ts ys.length zs = true) :
      scanOr m f d e rs ts 0 (zs ++ ys.map (· % (m : ℤ))) = true := by
    induction ys generalizing zs with
    | nil => simpa using ok
    | cons y ys ih =>
      rw [List.length_cons, scanOr] at ok
      simpa only [List.map_cons, List.append_assoc, List.singleton_append]
        using ih _ (List.all_eq_true.mp ok _ (memResidues m pos y))
  have ok := specialize xs [] cert
  rw [List.nil_append, scanOr] at ok
  have hf := (eval_mod (m : ℤ) xs f).eq
  rw [h] at hf
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at ok
  rcases ok with (ok | ok) | ok
  · exact absurd (by simpa using hf.symm) ok
  · exact Or.inl (by rw [(eval_mod (m : ℤ) xs d).eq]; exact ok)
  · exact Or.inr (by rw [(eval_mod (m : ℤ) xs e).eq]; exact ok)

/-- Modulo m, f vanishes at no point over x0. -/
def fibre (m : ℕ) (f : Form ℤ) (x0 : ℤ) : Bool :=
  (residues m).all fun r => eval f [x0 % m, r] % m != 0

/-- No integer point of f lies over x0. -/
theorem off_fibre (m : ℕ) (f : Form ℤ) (x0 x y : ℤ) (pos : 0 < m) (cert : fibre m f x0 = true)
    (hx : x = x0) (h : eval f [x, y] = 0) : False := by
  rw [hx] at h
  have hf := (eval_mod (m : ℤ) [x0, y] f).eq
  rw [h] at hf
  have c := List.all_eq_true.mp cert _ (memResidues m pos y)
  simp only [List.map_cons, List.map_nil] at hf
  simp only [bne_iff_ne, ne_eq] at c
  exact c (by simpa using hf.symm)

/-- Some listed form is nonzero modulo m at these residues. -/
def clear (m : ℕ) (fs : List (Form ℤ)) (xs : List ℤ) : Bool :=
  fs.any fun f => eval f xs % m != 0

/-- First sweep the residues of the first variable against the forms in it alone,
    then the second variable against the rest. -/
def sweep (m : ℕ) (fs gs : List (Form ℤ)) : Bool :=
  fs.all (within 1) && (residues m).all fun r =>
    clear m fs [r] || (residues m).all fun r' => clear m gs [r, r']

theorem cleared {m : ℕ} {fs : List (Form ℤ)} {xs : List ℤ}
    (c : clear m fs (xs.map (· % (m : ℤ))) = true) (h : ∀ f ∈ fs, (m : ℤ) ∣ eval f xs) : False := by
  obtain ⟨f, hf, hz⟩ := List.any_eq_true.mp c
  have e := (eval_mod (m : ℤ) xs f).eq
  rw [Int.emod_eq_zero_of_dvd (h f hf)] at e
  simp only [bne_iff_ne, ne_eq] at hz
  exact hz e.symm

/-- No common zero modulo m of the equation and the listed forms. -/
theorem exclude (m : ℕ) (f : Form ℤ) (fs gs : List (Form ℤ)) (x y : ℤ) (pos : 0 < m)
    (cert : sweep m fs (f :: gs) = true) (eq : eval f [x, y] = 0)
    (hf : AllDvd (m : ℤ) [x, y] fs) (hg : AllDvd (m : ℤ) [x, y] gs) : False := by
  simp only [sweep, Bool.and_eq_true, List.all_eq_true] at cert
  obtain ⟨below, rows⟩ := cert
  rcases Bool.or_eq_true_iff.mp (rows _ (memResidues m pos x)) with c | c
  · refine cleared (xs := [x]) (by simpa using c) fun g hg' => ?_
    have := allDvd_mem hf g hg'
    rwa [eval_take 1 [x, y] g (below g hg')] at this
  · refine cleared (xs := [x, y]) (by simpa using List.all_eq_true.mp c _ (memResidues m pos y))
      fun g hg' => ?_
    rcases List.mem_cons.mp hg' with rfl | hg'
    · rw [eq]; exact dvd_zero _
    · exact allDvd_mem hg g hg'

end Adynatos.QuadraticIdentity
