import PureRing

/-! Equal norms in two cubic orders. The general transfer requires a primitive
first adjugate. For prime powers, aligned characters can replace primitivity.
The second element can contain scalar factors and quadratic factors.
The only requirement on local lifts is at primes dividing the shared norm. -/
namespace Adynatos.Pure
set_option maxHeartbeats 1500000

def Simple (d : ℤ) (x : T ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → red p (adj d x) ≠ emb 0

/-- At each first root choose a norm-p lift. Its character must cancel
the character of a lift at every second root. -/
def Compatible (d e : ℤ) (f g : T ℤ → ZMod 3) (p : ℕ) : Prop :=
  ∀ t : ZMod p, t^3 = d →
    ∃ w : T ℤ, N d w = p ∧ ev (red p w) t = 0 ∧
      ∀ s : ZMod p, s^3 = e →
        ∃ v : T ℤ, N e v = p ∧ ev (red p v) s = 0 ∧ f w + g v = 0

structure Rules (d h : ℤ) (f : T ℤ → ZMod 3) : Prop where
  product : ∀ a b, IsCoprime (N d (mul d a b)) h → f (mul d a b) = f a + f b
  scalar : ∀ a, IsCoprime (a^3) h → f (emb a) = 0
  unit : ∀ a, (N d a).natAbs = 1 → f a = 0

variable {p : ℕ} {d e h : ℤ} {x y w : T ℤ} {f g : T ℤ → ZMod 3}

lemma Simple.of_mul (simp : Simple d (mul d w x)) : Simple d x := by
  intro p hp z
  apply simp p hp
  rw [adjMul,redMul,z,commute,embMul,zeroSc]

private lemma divide {t : ZMod p} (hp : p.Prime) (ht : t^3 = d)
    (hn : N d w = p) (hw : ev (red p w) t = 0)
    (hx : ev (red p x) t = 0) : ∃ a, x = mul d w a := by
  have : Fact p.Prime := ⟨hp⟩
  have z := vanishAdj ht hw hx
  rw [← redAdj] at z
  exact remove hp (by rw [mulAdj,hn]) z

/-- A nonzero adjugate forces the same root after each division. -/
private lemma strip {t : ZMod p} (hp : p.Prime) (ht : t^3 = d)
    (hn : N d w = p) (hw : ev (red p w) t = 0)
    (root : ∀ a, mul (d:ZMod p) (red p (adj d x)) a = emb 0 ↔ ev a t = 0)
    (F : Rules d h f) (cop : IsCoprime (N d x) h)
    (k : ℕ) (dv : (p:ℤ)^k ∣ N d x) :
    ∃ a b, x = mul d b a ∧ N d b = (p:ℤ)^k ∧ f b = (k:ZMod 3)*f w := by
  have : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero =>
    exact ⟨x,emb 1,by ext <;> simp [mul,emb],by simp [N,emb],
      by rw [F.scalar _ (by rw [one_pow];exact isCoprime_one_left)];simp⟩
  | succ k ih =>
    rw [pow_succ] at dv
    obtain ⟨a,b,eq,nb,fb⟩ := ih (dvd_of_mul_right_dvd dv)
    have pa : (p:ℤ) ∣ N d a := by
      rw [eq,mulNorm,nb] at dv
      exact (mul_dvd_mul_iff_left (pow_ne_zero k
        (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero))).mp dv
    have z : ev (red p a) t = 0 := by
      apply (root _).mp
      rw [← redMul,eq,adjMul,assoc,commute d (adj d a),mulAdj,commute,embMul,redSc,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr pa,zeroSc]
    obtain ⟨c,hc⟩ := divide hp ht hn hw z
    rw [hc,← assoc] at eq
    rw [eq,mulNorm] at cop
    refine ⟨c,mul d b w,eq,by rw [mulNorm,nb,hn,pow_succ],?_⟩
    rw [F.product _ _ (cop.of_isCoprime_of_dvd_left (dvd_mul_right _ _)),fb]
    push_cast
    ring

/-- Scalar, linear and complementary quadratic factors consume three,
one and two copies of the first lift respectively. -/
private lemma rightPower (hp : p.Prime) (G : Rules e h g)
    (cop : IsCoprime (N e y) h) (py : (p:ℤ) ∣ N e y)
    (matchRoots : ∀ s : ZMod p, s^3 = e →
      ∃ v, N e v = p ∧ ev (red p v) s = 0 ∧ f w + g v = 0) :
    ∃ (k : ℕ) (u b : T ℤ), 0 < k ∧ y = mul e u b ∧ N e u = (p:ℤ)^k ∧
      (k:ZMod 3)*f w + g u = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have cp := cop.of_isCoprime_of_dvd_left py
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,redN] at py
  by_cases nz : red p y = emb 0
  · obtain ⟨b,hb⟩ := extract nz
    refine ⟨3,emb p,b,by decide,by rw [embMul,hb],by simp [N,emb],?_⟩
    rw [G.scalar _ (cp.pow_left)]
    norm_num;exact Or.inl (by decide)
  by_cases az : adj (e:ZMod p) (red p y) = emb 0
  · obtain ⟨s,hs,r⟩ := vanishing nz az
    obtain ⟨v,hv,rv,vg⟩ := matchRoots s hs
    have eq := mulAdj e v
    rw [hv,commute] at eq
    have z := (r _).mpr rv
    rw [commute] at z
    obtain ⟨b,hb⟩ := remove hp eq z
    refine ⟨2,adj e v,b,by decide,hb,by rw [normAdj,hv],?_⟩
    have eq' := G.product (adj e v) v (by rw [eq];simp [N,emb];exact cp.pow_left)
    rw [eq,G.scalar _ cp.pow_left] at eq'
    have char : (3:ZMod 3) = 0 := by decide
    push_cast
    linear_combination char * f w - vg - eq'
  obtain ⟨s,hs,r⟩ := vanishing az (by rw [adjAdj,py,zeroSc])
  obtain ⟨v,hv,rv,vg⟩ := matchRoots s hs
  obtain ⟨b,hb⟩ := divide hp hs hv rv ((r _).mp (by rw [commute,mulAdj,py]))
  exact ⟨1,v,b,by decide,hb,by rw [hv,pow_one],by simpa using vg⟩

/-- A character mismatch forces a prime divisor where compatibility fails. -/
theorem transfer {x y : T ℤ} (F : Rules d h f) (G : Rules e h g)
    (nz : N d x ≠ 0) (cop : IsCoprime (N d x) h)
    (simple : Simple d x) (eq : N d x = N e y)
    (all : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ N d x → Compatible d e f g p) :
    f x + g y = 0 := by
  by_cases base : (N d x).natAbs = 1
  · rw [F.unit _ base,G.unit _ (by rw [← eq];exact base),zero_add]
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd base
  have : Fact p.Prime := ⟨hp⟩
  have px := Int.natCast_dvd.mpr pd
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr px
  obtain ⟨t,ht,root⟩ := vanishing (d:=(d:ZMod p)) (simple p hp)
    (by rw [← redAdj,adjAdj,redSc,z,zeroSc])
  obtain ⟨w,hn,hw,matchRoots⟩ := all p hp px t ht
  obtain ⟨k,u,b,pos,ey,nu,gu⟩ := rightPower hp G (eq ▸ cop) (eq ▸ px) matchRoots
  have dv : (p:ℤ)^k ∣ N d x := by rw [eq,ey,mulNorm,nu]; exact dvd_mul_right _ _
  obtain ⟨a,v,ex,nv,fv⟩ := strip hp ht hn hw root F cop k dv
  have ne : N d x = (p:ℤ)^k * N d a := by rw [ex,mulNorm,nv]
  have sub : N d a ∣ N d x := by rw [ne]; exact dvd_mul_left _ _
  have smaller := cop.of_isCoprime_of_dvd_left sub
  have na : N d a ≠ 0 := fun h => nz (by rw [ne,h,mul_zero])
  have same : N d a = N e b := by
    rw [ne,ey,mulNorm,nu] at eq
    exact mul_left_cancel₀ (pow_ne_zero k
      (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)) eq
  have sa := Simple.of_mul (show Simple d (mul d v a) by rw [← ex];exact simple)
  have ih := transfer F G na smaller sa same (fun q hq qd => all q hq (dvd_trans qd sub))
  have cy : IsCoprime (N e y) h := eq ▸ cop
  rw [ex,F.product _ _ (by rw [← ex];exact cop),fv,ey,G.product _ _ (by rw [← ey];exact cy)]
  linear_combination gu + ih
termination_by (N d x).natAbs
decreasing_by
  rw [ne,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr na) (one_lt_pow₀ hp.one_lt pos.ne')

variable {r : ℕ}

lemma simpleOfPrime (hp : p.Prime) (nx : N d x = p) : Simple d x := by
  intro q hq z
  obtain ⟨b,hb⟩ := extract z
  have dv : (q:ℤ)^3 ∣ (p:ℤ)^2 := by
    rw [← nx,← normAdj,hb,normSc]
    exact dvd_mul_right _ _
  have div : q^3 ∣ p^2 := by exact_mod_cast dv
  have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow (dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0)) div))
  subst q
  exact (by decide : ¬3 ≤ 2) ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp div)

/-- The character of a norm-p lift can determine the character at all powers,
even when the adjugate is imprimitive. -/
def Slope (d : ℤ) (f : T ℤ → ZMod 3) (p : ℕ) (u : ZMod 3) : Prop :=
  ∀ s : ZMod p, s^3 = d → ∃ v, N d v = p ∧ ev (red p v) s = 0 ∧ f v = u

theorem onPowers {r : ℕ} {x : T ℤ} (hp : p.Prime) (F : Rules d h f) {u : ZMod 3}
    (lift : Slope d f p u) (cop : IsCoprime (N d x) h)
    (nx : N d x = (p:ℤ)^r) : f x = (r:ZMod 3)*u := by
  by_cases z : r = 0
  · subst r
    rw [F.unit _ (by simp [nx])]
    simp
  have dv : (p:ℤ) ∣ N d x := by rw [nx];exact dvd_pow_self _ z
  obtain ⟨k,v,b,pos,eq,nv,hv⟩ := rightPower (f:=fun _ => -u) (w:=emb 0) hp F cop dv
    (fun s hs => by
      obtain ⟨t,nt,ht,ft⟩ := lift s hs
      exact ⟨t,nt,ht,by rw [ft,neg_add_cancel]⟩)
  have he : (p:ℤ)^k * N d b = (p:ℤ)^r := by rw [← nx,eq,mulNorm,nv]
  have div : (p:ℤ)^k ∣ (p:ℤ)^r := ⟨_,he.symm⟩
  have le : k ≤ r := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (by exact_mod_cast div)
  have nb : N d b = (p:ℤ)^(r-k) := by
    apply mul_left_cancel₀ (pow_ne_zero k (Int.natCast_ne_zero.mpr hp.ne_zero))
    rw [he,← pow_add,Nat.add_sub_of_le le]
  have cb := cop.of_isCoprime_of_dvd_left
    (show N d b ∣ N d x by rw [eq,mulNorm];exact dvd_mul_left _ _)
  have ih := onPowers hp F lift cb nb
  rw [eq,F.product _ _ (by rw [← eq];exact cop),ih,Nat.cast_sub le]
  linear_combination hv
termination_by r
decreasing_by omega

def Aligned (d e : ℤ) (f g : T ℤ → ZMod 3) (p : ℕ) : Prop :=
  ∃ u, Slope d f p u ∧ Slope e g p (-u)

theorem powerTransfer (hp : p.Prime) (pos : 0 < r)
    (F : Rules d h f) (G : Rules e h g)
    (cop : IsCoprime (N d x) h) (nx : N d x = (p:ℤ)^r) (eq : N d x = N e y)
    (pair : Compatible d e f g p) (higher : 2 ≤ r → Aligned d e f g p) :
    f x + g y = 0 := by
  by_cases small : r = 1
  · rw [small,pow_one] at nx
    apply transfer F G (by rw [nx];exact Int.natCast_ne_zero.mpr hp.ne_zero)
      cop (simpleOfPrime hp nx) eq
    intro q hq div
    rw [nx] at div
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (by exact_mod_cast div)
    rwa [this]
  obtain ⟨u,l,r'⟩ := higher (by omega)
  rw [onPowers hp F l cop nx,onPowers hp G r' (eq ▸ cop) (eq.symm.trans nx)]
  ring

/-- A sufficient test at primes whose squares are still in range.
The test allows two empty lists because scalar factors and units have value zero. -/
abbrev RootShape (d e : ℤ) (p : ℕ) : Prop :=
  ((∀ s : ZMod p, s^3 ≠ d) ∧ (∀ t : ZMod p, t^3 ≠ e)) ∨
      ((∃ s : ZMod p, ∀ t : ZMod p, t^3 = d ↔ t = s) ∧
       (∃ s : ZMod p, ∀ t : ZMod p, t^3 = e ↔ t = s))

theorem alignedOfRoots {p : ℕ} {d e : ℤ} {f g : T ℤ → ZMod 3}
    (pair : Compatible d e f g p)
    (test : RootShape d e p) : Aligned d e f g p := by
  rcases test with ⟨le,ri⟩|⟨⟨s,hs⟩,⟨t,ht⟩⟩
  · exact ⟨0,fun u hu => (le u hu).elim,fun u hu => (ri u hu).elim⟩
  obtain ⟨x,nx,ex,rest⟩ := pair s ((hs s).mpr rfl)
  obtain ⟨y,ny,ey,z⟩ := rest t ((ht t).mpr rfl)
  refine ⟨f x,?_,?_⟩
  · intro u hu
    rw [(hs u).mp hu]
    exact ⟨x,nx,ex,rfl⟩
  · intro u hu
    rw [(ht u).mp hu]
    exact ⟨y,ny,ey,by linear_combination z⟩

end Adynatos.Pure

namespace Adynatos.Pure
set_option maxHeartbeats 1500000

abbrev Rows := List (ℕ × ℕ × T ℤ)
def entry (p : ℕ) (d : ℤ) (t : ℕ) (row : ℕ × ℕ × T ℤ) : Bool :=
  decide (row.1 = p ∧ row.2.1 = t ∧ N d row.2.2 = p ∧ (p:ℤ) ∣ ev row.2.2 t)

def pairedTable (d e : ℤ) (f g : T ℤ → ZMod 3) (h n : ℕ) (A B : Rows) : Bool :=
  (List.range (n+1)).all fun p =>
    decide (p.Prime → ¬p ∣ h →
      (List.range p).all (fun t => decide (t*t*t%p = (d%p).toNat →
        A.any (fun a => entry p d t a &&
          (List.range p).all (fun s => decide (s*s*s%p = (e%p).toNat →
            B.any (fun b => entry p e s b && decide (f a.2.2 + g b.2.2 = 0)) = true))) = true)) = true)

private lemma atRoot {d : ℤ} {p : ℕ} [NeZero p] (x : ZMod p) (e : x^3 = d) :
    x.val*x.val*x.val%p = (d%p).toNat := by
  have H := congrArg ZMod.val e
  rw [← ZMod.natCast_zmod_val x,← Nat.cast_pow,ZMod.val_natCast] at H
  rw [← ZMod.val_intCast (n:=p) d,Int.toNat_natCast]
  simpa only [pow_succ,pow_zero,one_mul] using H

private lemma getRow {p : ℕ} [NeZero p] {d : ℤ} {r : ℕ × ℕ × T ℤ} {t : ZMod p}
    (a : entry p d t.val r) : N d r.2.2 = p ∧ ev (red p r.2.2) t = 0 := by
  obtain ⟨_,_,u,v⟩ := of_decide_eq_true a
  refine ⟨u,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at v
  unfold ev at v
  push_cast at v
  rw [ZMod.natCast_zmod_val] at v
  exact v

theorem verifyPairs {p h n : ℕ} {d e : ℤ} {f g : T ℤ → ZMod 3} (A B : Rows)
    (cert : pairedTable d e f g h n A B) (hp : p.Prime) (ex : ¬p ∣ h) (le : p ≤ n) :
    Compatible d e f g p := by
  have : Fact p.Prime := ⟨hp⟩
  intro t ht
  have q := of_decide_eq_true (List.all_eq_true.mp cert p (List.mem_range.mpr (by omega))) hp ex
  have a := of_decide_eq_true (List.all_eq_true.mp q t.val (List.mem_range.mpr t.val_lt)) (atRoot t ht)
  obtain ⟨r,_,ok⟩ := List.any_eq_true.mp a
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨norm,ev⟩ := getRow (t:=t) first
  refine ⟨r.2.2,norm,ev,?_⟩
  intro s hs
  have b := of_decide_eq_true (List.all_eq_true.mp second s.val (List.mem_range.mpr s.val_lt)) (atRoot s hs)
  obtain ⟨v,_,pair⟩ := List.any_eq_true.mp b
  obtain ⟨row,chars⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨nn,ee⟩ := getRow (t:=s) row
  exact ⟨v.2.2,nn,ee,of_decide_eq_true chars⟩
end Adynatos.Pure
