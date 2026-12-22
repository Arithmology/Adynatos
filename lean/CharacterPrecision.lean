import Mathlib.RingTheory.Int.Basic
import PureLift
import PairedNorm
/-! Method limits for cubic residue characters. Higher modulus alone
does not necessarily let an additive character distinguish more pairs. -/
namespace Adynatos.Pure
namespace CharacterPrecision
set_option maxHeartbeats 2600000

def UnitAt (d : ℤ) (p : ℕ) (x : T ℤ) := ¬ (p:ℤ) ∣ N d x

def Law (d : ℤ) (p : ℕ) (f : T ℤ → ZMod 3) : Prop :=
  ∀ x y, UnitAt d p x → UnitAt d p y → f (mul d x y) = f x + f y

def Reads (d : ℤ) (p k : ℕ) (f : T ℤ → ZMod 3) : Prop :=
  ∀ x y, UnitAt d p x → UnitAt d p y → red (p^k) x = red (p^k) y → f x = f y

variable {p k n : ℕ} {d : ℤ} {x y : T ℤ} {f : T ℤ → ZMod 3}

lemma UnitAt.mul (hp : p.Prime) (a : UnitAt d p x) (b : UnitAt d p y) :
    UnitAt d p (Pure.mul d x y) := by
  rw [UnitAt,mulNorm]
  exact fun h => ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h).elim a b

lemma UnitAt.congr (a : UnitAt d p x) (e : red p x = red p y) : UnitAt d p y := by
  unfold UnitAt at *
  rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd,redN,← e,← redN,ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma equal (v w : T ℤ) (m : ℕ) :
    red m v = red m w ↔ ∃ z, v = add w (sc (m:ℤ) z) := by
  constructor
  · intro h
    have H (g : T (ZMod m) → ZMod m) := congrArg g h
    have sub (a b : ℤ) (eq : (a:ZMod m) = b) : ∃ t, a = b + m*t := by
      obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) m).mp
        (by rw [Int.cast_sub,eq,sub_self])
      exact ⟨t,by omega⟩
    obtain ⟨a,ha⟩ := sub v.a w.a (H T.a)
    obtain ⟨b,hb⟩ := sub v.b w.b (H T.b)
    obtain ⟨c,hc⟩ := sub v.c w.c (H T.c)
    exact ⟨⟨a,b,c⟩,T.ext ha hb hc⟩
  · rintro ⟨z,rfl⟩
    ext <;> simp [red,add,sc]

theorem reduce {m : ℕ} (dv : m ∣ n) (h : red n x = red n y) : red m x = red m y := by
  obtain ⟨z,rfl⟩ := (equal x y n).mp h
  obtain ⟨u,rfl⟩ := dv
  exact (equal _ _ _).mpr ⟨sc u z,by rw [scSc,Nat.cast_mul]⟩

private lemma drop (m : ℕ) (u : ℤ) (v w : T ℤ) (dv : (m:ℤ) ∣ u) :
    red m (add v (sc u w)) = red m v := by
  obtain ⟨r,rfl⟩ := dv
  exact (equal _ _ _).mpr ⟨sc r w,by rw [scSc]⟩

/-- To forget one digit, correct the difference by a cube. -/
private theorem correction (d : ℤ) (m n : ℕ) (u : ℤ)
    (hu : (n:ℤ) ∣ 3*u-m) (h2 : (n:ℤ) ∣ 3*u^2) (h3 : (n:ℤ) ∣ u^3)
    (y v : T ℤ) :
    red n (cb d (add y (sc u v))) =
      red n (mul d (add y (sc (m:ℤ) v)) (mul d y y)) := by
  have H := cubeAdd (d:=d) y v 1 u
  rw [show sc (1:ℤ) y = y by ext <;> simp [sc],one_pow,one_pow,mul_one,
    show sc (1:ℤ) (cb d y) = cb d y by ext <;> simp [sc]] at H
  have reassoc (x y z : T ℤ) : add x (add y z) = add (add x y) z := by
    ext <;> simp [add,add_assoc]
  have e : ((3*u:ℤ):ZMod n) = ((m:ℤ):ZMod n) :=
    sub_eq_zero.mp (by rw [← Int.cast_sub];exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr hu)
  rw [H,reassoc,reassoc,drop _ _ _ _ h3,drop _ _ _ _ h2,
    commute d (add _ _),mulAdd,mulSc,commute d (mul d y y) y,
    ← assoc d y y v]
  have eq (z : T ℤ) : red n (sc (3*u) z) = red n (sc (m:ℤ) z) := by
    rw [redSc,redSc,e]
  have sum (a b : T ℤ) : red n (add a b) =
      ⟨(red n a).a+(red n b).a,(red n a).b+(red n b).b,(red n a).c+(red n b).c⟩ :=
    by ext <;>simp [red,add]
  rw [sum,eq,sum]
  rfl

private theorem lose (hp : p.Prime) (law : Law d p f)
    (read : Reads d p (k+1) f) (u : ℤ)
    (dv : (p:ℤ) ∣ u)
    (hu : (p:ℤ)^(k+1) ∣ 3*u-(p:ℤ)^k)
    (h2 : (p:ℤ)^(k+1) ∣ 3*u^2) (h3 : (p:ℤ)^(k+1) ∣ u^3) :
    Reads d p k f := by
  intro x y ux uy e
  obtain ⟨v,rfl⟩ := (equal x y _).mp e
  let z := add y (sc u v)
  have uz : UnitAt d p z := uy.congr (drop _ _ _ _ dv).symm
  have eq := read _ _ (uz.mul hp (uz.mul hp uz)) (ux.mul hp (uy.mul hp uy))
    (correction d (p^k) (p^(k+1)) u (by simpa) (by simpa) (by simpa) y v)
  rw [law _ _ uz (uz.mul hp uz),law _ _ uz uz,law _ _ ux (uy.mul hp uy),
    law _ _ uy uy] at eq
  exact (by decide : ∀ a b c : ZMod 3, c+(c+c) = a+(b+b) → a=b) _ _ _ eq

/-- At three, two digits suffice even for an arbitrary finite precision. -/
theorem wild (law : Law d 3 f) (read : Reads d 3 n f) : Reads d 3 2 f := by
  induction n with
  | zero =>
    exact fun _ _ a b e => read _ _ a b (reduce (by decide : 3^0 ∣ 3^2) e)
  | succ n ih =>
    by_cases h : n < 2
    · exact fun _ _ a b e => read _ _ a b (reduce (pow_dvd_pow _ (by omega : n+1 ≤ 2)) e)
    apply ih
    obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    apply lose (by decide) law read (3^(m+1))
    · exact dvd_pow_self _ (by omega)
    · rw [← pow_succ', Nat.cast_ofNat,sub_self]
      exact dvd_zero _
    · rw [← pow_mul,← pow_succ']
      exact pow_dvd_pow _ (by omega)
    · rw [← pow_mul]
      exact pow_dvd_pow _ (by omega)

/-- At every other prime, one digit suffices. -/
theorem tame (hp : p.Prime) (ne : p ≠ 3) (law : Law d p f)
    (read : Reads d p n f) : Reads d p 1 f := by
  have c : IsCoprime 3 (p:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact (Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr ne |>.symm
  obtain ⟨a,b,ab⟩ := c
  induction n with
  | zero =>
    exact fun _ _ u v e => read _ _ u v (reduce (one_dvd _) e)
  | succ k ih =>
    by_cases z : k = 0
    · simpa [z] using read
    apply ih
    apply lose hp law read ((p:ℤ)^k*a)
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ z) _
    · exact ⟨-b,by rw [pow_succ];linear_combination (p:ℤ)^k*ab⟩
    · rw [mul_pow,← pow_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
    · rw [mul_pow,← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

end CharacterPrecision
end Adynatos.Pure
