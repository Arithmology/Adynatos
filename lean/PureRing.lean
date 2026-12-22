import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Arithmetic in a monogenic cubic order. No unique factorization assumption. -/
namespace Adynatos.Pure
set_option maxHeartbeats 3200000
@[ext] structure T (R : Type) where
  a : R
  b : R
  c : R

section Algebra
variable {R : Type} [CommRing R] (d : R) (x y z : T R)

def sc (k : R) (x : T R) : T R := ⟨k*x.a,k*x.b,k*x.c⟩
def emb (a : R) : T R := ⟨a,0,0⟩
def mul : T R :=
  ⟨x.a*y.a+d*(x.b*y.c+x.c*y.b),x.a*y.b+x.b*y.a+d*x.c*y.c,
   x.a*y.c+x.b*y.b+x.c*y.a⟩
def adj : T R := ⟨x.a^2-d*x.b*x.c,d*x.c^2-x.a*x.b,x.b^2-x.a*x.c⟩
def N : R := x.a^3+d*x.b^3+d^2*x.c^3-3*d*x.a*x.b*x.c
def ev (x : T R) (t : R) : R := x.a+t*x.b+t^2*x.c

theorem commute : mul d x y = mul d y x := by ext <;> simp only [mul] <;> ring
theorem assoc : mul d (mul d x y) z = mul d x (mul d y z) := by ext <;> simp only [mul] <;> ring
theorem mulSc (k : R) : mul d x (sc k y) = sc k (mul d x y) := by ext <;> simp only [mul,sc] <;> ring
theorem scMul (k : R) : mul d (sc k x) y = sc k (mul d x y) := by rw [commute, mulSc, commute d y]
theorem mulAdj : mul d x (adj d x) = emb (N d x) := by ext <;> simp only [mul,adj,emb,N] <;> ring
theorem mulNorm : N d (mul d x y) = N d x * N d y := by simp only [N,mul]; ring
theorem normAdj : N d (adj d x) = N d x ^ 2 := by simp only [N,adj]; ring
theorem adjAdj : adj d (adj d x) = sc (N d x) x := by ext <;> simp only [N,adj,sc] <;> ring
theorem adjMul : adj d (mul d x y) = mul d (adj d x) (adj d y) := by
  ext <;> simp only [mul,adj] <;> ring
theorem normSc (k : R) : N d (sc k x) = k^3*N d x := by unfold N sc; dsimp; ring
theorem adjSc (k : R) : adj d (sc k x) = sc (k^2) (adj d x) := by
  ext <;> simp only [adj,sc] <;> ring
theorem embMul (k : R) : mul d (emb k) x = sc k x := by ext <;> simp [mul,emb,sc]
theorem scSc (k l : R) : sc k (sc l x) = sc (k*l) x := by ext <;> simp [sc,mul_assoc]
theorem cancelSc [IsDomain R] {k : R} (hk : k ≠ 0) {a b : T R} (h : sc k a = sc k b) : a = b :=
  T.ext (mul_left_cancel₀ hk (congrArg T.a h)) (mul_left_cancel₀ hk (congrArg T.b h))
    (mul_left_cancel₀ hk (congrArg T.c h))

end Algebra

variable {p : ℕ}

def red (p : ℕ) (x : T ℤ) : T (ZMod p) := ⟨x.a,x.b,x.c⟩
@[simp] theorem redMul (d : ℤ) (x y : T ℤ) :
    red p (mul d x y) = mul (d:ZMod p) (red p x) (red p y) := by ext <;> simp [red,mul]
@[simp] theorem redAdj (d : ℤ) (x : T ℤ) :
    red p (adj d x) = adj (d:ZMod p) (red p x) := by ext <;> simp [red,adj]
@[simp] theorem redSc (k : ℤ) (x : T ℤ) :
    red p (sc k x) = sc (k:ZMod p) (red p x) := by ext <;> simp [red,sc]
@[simp] theorem redN (d : ℤ) (x : T ℤ) :
    ((N d x : ℤ):ZMod p) = N (d:ZMod p) (red p x) := by simp [red,N]
@[simp] theorem zeroSc {R : Type} [CommRing R] (x : T R) : sc 0 x = emb 0 := by ext <;> simp [emb,sc]
theorem extract {x : T ℤ} (h : red p x = emb 0) : ∃ y, x = sc (p:ℤ) y := by
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.a p).mp (congrArg T.a h)
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.b p).mp (congrArg T.b h)
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.c p).mp (congrArg T.c h)
  exact ⟨⟨a,b,c⟩, T.ext ha hb hc⟩

end Adynatos.Pure

namespace Adynatos.Pure
set_option maxHeartbeats 1300000
section Field
variable {F : Type} [Field F] {d : F} {x y : T F}

private lemma geometric (nz : x ≠ emb 0) (h : adj d x = emb 0) :
    ∃ t : F, t^3 = d ∧ x.a = t^2*x.c ∧ x.b = t*x.c ∧ x.c ≠ 0 := by
  have a : x.a^2-d*x.b*x.c = 0 := congrArg T.a h
  have b : d*x.c^2-x.a*x.b = 0 := congrArg T.b h
  have c : x.b^2-x.a*x.c = 0 := congrArg T.c h
  have nc : x.c ≠ 0 := by
    intro e
    simp [e] at a c
    exact nz (T.ext a c e)
  let t := x.b / x.c
  have eb : x.b = t*x.c := (div_mul_cancel₀ _ nc).symm
  have ea : x.a = t^2*x.c := by
    apply mul_right_cancel₀ nc
    rw [eb] at c
    linear_combination -c
  refine ⟨t,?_,ea,eb,nc⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 nc)
  rw [ea,eb] at b
  linear_combination -b

theorem vanishing (nz : x ≠ emb 0) (h : adj d x = emb 0) :
    ∃ t : F, t^3 = d ∧ ∀ z, mul d x z = emb 0 ↔ ev z t = 0 := by
  obtain ⟨t,ht,ea,eb,nc⟩ := geometric nz h
  refine ⟨t,ht,fun z ↦ ⟨fun hz ↦ ?_,fun hz ↦ ?_⟩⟩
  · have c : x.a*z.c+x.b*z.b+x.c*z.a = 0 := congrArg T.c hz
    rw [ea,eb] at c
    apply mul_left_cancel₀ nc
    unfold ev
    linear_combination c
  · unfold ev at hz
    ext <;> simp only [mul,emb,ea,eb,← ht]
    · linear_combination t^2*x.c*hz
    · linear_combination t*x.c*hz
    · linear_combination x.c*hz

/-- Two singular multipliers with vanishing mixed adjugate products
have a common factor. A quadratic factor is recorded by its complement. -/
theorem common (hx : N d x = 0) (hy : N d y = 0)
    (hxy : mul d (adj d x) y = emb 0) (hyx : mul d (adj d y) x = emb 0) :
    x = emb 0 ∧ y = emb 0 ∨
    ∃ t, t^3 = d ∧ ((ev x t = 0 ∧ ev y t = 0) ∨
      ∀ w, ev w t = 0 → mul d w x = emb 0 ∧ mul d w y = emb 0) := by
  by_cases a : adj d x = emb 0
  case neg =>
    obtain ⟨t,ht,h⟩ := vanishing a (by rw [adjAdj,hx,zeroSc])
    exact Or.inr ⟨t,ht,Or.inl ⟨(h x).mp (by rw [commute, mulAdj,hx]),(h y).mp hxy⟩⟩
  by_cases b : adj d y = emb 0
  case neg =>
    obtain ⟨t,ht,h⟩ := vanishing b (by rw [adjAdj,hy,zeroSc])
    exact Or.inr ⟨t,ht,Or.inl ⟨(h x).mp hyx,(h y).mp (by rw [commute,mulAdj,hy])⟩⟩
  by_cases nx : x = emb 0
  · by_cases ny : y = emb 0
    · exact Or.inl ⟨nx,ny⟩
    obtain ⟨t,ht,h⟩ := vanishing ny b
    exact Or.inr ⟨t,ht,Or.inr fun w hw ↦ ⟨by rw [nx,commute,embMul,zeroSc],
      by rw [commute]; exact (h w).mpr hw⟩⟩
  obtain ⟨t,ht,h⟩ := vanishing nx a
  by_cases ny : y = emb 0
  · exact Or.inr ⟨t,ht,Or.inr fun w hw ↦ ⟨by rw [commute]; exact (h w).mpr hw,
      by rw [ny,commute,embMul,zeroSc]⟩⟩
  obtain ⟨s,hs,g⟩ := vanishing ny b
  by_cases eq : s = t
  · subst s
    exact Or.inr ⟨t,ht,Or.inr fun w hw ↦ ⟨by rw [commute]; exact (h w).mpr hw,
      by rw [commute]; exact (g w).mpr hw⟩⟩
  have rel : s^2+s*t+t^2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr eq)
    linear_combination hs-ht
  let w : T F := ⟨(-s-t)^2,-s-t,1⟩
  have e : (-s-t)^3 = d := by linear_combination ht - (s+2*t)*rel
  have aux (z : T F) (hz : mul d z w = emb 0) : ev z (-s-t) = 0 := by
    have hc := congrArg T.c hz
    simpa [mul,w,emb,ev,mul_comm,add_assoc,add_comm,add_left_comm] using hc
  refine Or.inr ⟨-s-t,e,Or.inl ⟨aux x ((h w).mpr ?_),aux y ((g w).mpr ?_)⟩⟩
  · simp only [ev,w]; linear_combination rel
  · simp only [ev,w]; linear_combination rel
end Field
end Adynatos.Pure

namespace Adynatos.Pure
set_option maxHeartbeats 1300000

def Covers (d : ℤ) (bound : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ bound → ∀ t : ZMod p, t^3 = d →
    ∃ w : T ℤ, N d w = p ∧ ev (red p w) t = 0

private lemma vanishAdj {F : Type} [Field F] {t d : F} {x w : T F}
    (ht : t^3 = d) (hw : ev w t = 0) (hx : ev x t = 0) :
    mul d (adj d w) x = emb 0 := by
  have a : w.a = -t*w.b-t^2*w.c := by unfold ev at hw; linear_combination hw
  have b : x.a = -t*x.b-t^2*x.c := by unfold ev at hx; linear_combination hx
  ext <;> simp only [mul,adj,emb,a,b,← ht] <;> ring

private lemma remove {p : ℕ} (hp : p.Prime) {d : ℤ} {x w v : T ℤ}
    (e : mul d w v = emb (p:ℤ))
    (h : mul (d:ZMod p) (red p v) (red p x) = emb 0) : ∃ a, x = mul d w a := by
  rw [← redMul] at h
  obtain ⟨a,ha⟩ := extract h
  refine ⟨a,cancelSc (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero) ?_⟩
  rw [← mulSc,← ha,← assoc,e,embMul]

theorem factor {p m : ℕ} (hp : p.Prime) (le : p ≤ m) {d : ℤ} (tab : Covers d m)
    {x y : T ℤ} (hx : (p:ℤ) ∣ N d x) (hy : (p:ℤ) ∣ N d y)
    (hxy : red p (mul d (adj d x) y) = emb 0) (hyx : red p (mul d (adj d y) x) = emb 0) :
    ∃ w a b, 1 < N d w ∧ x = mul d w a ∧ y = mul d w b := by
  have : Fact p.Prime := ⟨hp⟩
  have big : 1 < (p:ℤ) := by exact_mod_cast hp.one_lt
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,redN] at hx hy
  rw [redMul,redAdj] at hxy hyx
  rcases common hx hy hxy hyx with ⟨a,b⟩ | ⟨t,ht,alt⟩
  · obtain ⟨i,hi⟩ := extract a
    obtain ⟨j,hj⟩ := extract b
    refine ⟨emb (p:ℤ),i,j,?_,by rw [embMul,hi],by rw [embMul,hj]⟩
    simpa [N,emb] using one_lt_pow₀ big (by decide : 3 ≠ 0)
  obtain ⟨w,hn,hw⟩ := tab p hp le t ht
  have e := mulAdj d w
  rw [hn] at e
  rcases alt with ⟨a,b⟩ | h
  · have u := vanishAdj ht hw a
    have v := vanishAdj ht hw b
    rw [← redAdj] at u v
    obtain ⟨i,hi⟩ := remove hp e u
    obtain ⟨j,hj⟩ := remove hp e v
    exact ⟨w,i,j,by omega,hi,hj⟩
  · rw [commute] at e
    obtain ⟨u,v⟩ := h _ hw
    obtain ⟨i,hi⟩ := remove hp e u
    obtain ⟨j,hj⟩ := remove hp e v
    exact ⟨adj d w,i,j,by rw [normAdj,hn]; nlinarith,hi,hj⟩

theorem cancel {d : ℤ} {w x y : T ℤ} (hw : N d w ≠ 0) (e : mul d w x = mul d w y) :
    x = y := by
  have h := congrArg (mul d (adj d w)) e
  rw [← assoc,← assoc,commute d (adj d w),mulAdj,embMul,embMul] at h
  exact cancelSc hw h

end Adynatos.Pure
