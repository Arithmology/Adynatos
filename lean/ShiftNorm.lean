import JointProjection

/-! Exact relative norms and nilpotence certificates for a cubic generator
over a pure cubic order. All arithmetic on the witness side is integral. -/
namespace Adynatos.Pure
open NumberField LocalNorm Ideal Module

structure ShiftData where
  d : ℤ
  s : T ℤ
  t : T ℤ
  u : T ℤ

namespace ShiftData
abbrev Row := T (T ℤ)
def plus (x y : T ℤ) : T ℤ := ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩
def minus (x y : T ℤ) : T ℤ := ⟨x.a-y.a,x.b-y.b,x.c-y.c⟩
def start : Row := ⟨emb 1,emb 0,emb 0⟩
def inc (x : Row) : Row := ⟨plus x.a (emb 1),x.b,x.c⟩

variable (D : ShiftData)
def shift (x : Row) : Row :=
  ⟨mul D.d D.u x.c, minus x.a (mul D.d D.t x.c), plus x.b (mul D.d D.s x.c)⟩

def det (x : Row) : T ℤ :=
  let y := D.shift x
  let z := D.shift y
  let m := mul D.d
  plus (minus (m x.a (minus (m y.b z.c) (m y.c z.b)))
    (m x.b (minus (m y.a z.c) (m y.c z.a))))
    (m x.c (minus (m y.a z.b) (m y.b z.a)))

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (a : 𝓞 K)

def val (x : T ℤ) : K := (evaluate a x:K)

structure Model (π : 𝓞 F) where
  cube : a^3 = D.d
  basis : CubicBasis K F (val a D.s) (val a D.t) (val a D.u)
  root : (π:F) = basis.basis 1

variable {a D} {π : 𝓞 F} (M : D.Model a π)

noncomputable def Model.vec (x : Row) := M.basis.vec (val a x.a) (val a x.b) (val a x.c)

lemma addVal (a : 𝓞 K) (x y : T ℤ) :
    val a (plus x y) = val a x + val a y := by
  simp [val,plus,evaluate]
  ring

lemma subVal (a : 𝓞 K) (x y : T ℤ) :
    val a (minus x y) = val a x - val a y := by
  simp [val,minus,evaluate]
  ring

lemma mulVal (a : 𝓞 K) {d : ℤ} (ha : a^3 = d) (x y : T ℤ) :
    val a (mul d x y) = val a x * val a y := by rw [val,evaluate_mul ha]; rfl

theorem Model.shift (x : Row) : M.vec (D.shift x) = M.vec x * π := by
  simp only [vec,ShiftData.shift,M.root,CubicBasis.shift,addVal,subVal,mulVal a M.cube]

theorem Model.det (x : Row) :
    Algebra.norm K (M.vec x) = val a (D.det x) := by
  rw [vec,CubicBasis.norm_vec]
  simp only [ShiftData.det,ShiftData.shift,addVal,subVal,mulVal a M.cube,form]
  ring

theorem Model.inc (x : Row) : M.vec (inc x) = 1 + M.vec x := by
  simp only [vec,ShiftData.inc,addVal,CubicBasis.vec,M.basis.one,Algebra.smul_def,map_add]
  simp [val,evaluate,emb]
  ring

theorem Model.start : M.vec start = 1 := by
  simp [vec,ShiftData.start,val,emb,evaluate,CubicBasis.vec,M.basis.one]

def power (D : ShiftData) : ℕ → Row
  | 0 => start
  | k+1 => D.shift (D.power k)

def normFactor (D : ShiftData) (k : ℕ) := D.det (inc (D.power k))

theorem Model.power (k : ℕ) : M.vec (D.power k) = (π:F)^k := by
  induction k with
  | zero => rw [ShiftData.power,M.start,pow_zero]
  | succ k ih => rw [ShiftData.power,M.shift,ih,pow_succ]

variable [NumberField K] [NumberField F]

theorem Model.normFactor (M : D.Model a π) (k : ℕ) :
    Algebra.intNorm (𝓞 K) (𝓞 F) (1+π^k) = evaluate a (D.normFactor k) := by
  apply IsFractionRing.injective (𝓞 K) K
  rw [Algebra.algebraMap_intNorm (K:=K) (L:=F),map_add,map_one,map_pow]
  exact (by rw [M.inc,M.power] : Algebra.norm K (M.vec (ShiftData.inc (D.power k))) =
    Algebra.norm K (1+(π:F)^k)).symm.trans (M.det _)

theorem Model.norm (M : D.Model a π) :
    Algebra.intNorm (𝓞 K) (𝓞 F) π = evaluate a D.u := by
  apply IsFractionRing.injective (𝓞 K) K
  rw [Algebra.algebraMap_intNorm (K:=K) (L:=F)]
  have e : M.basis.vec 0 1 0 = (π:F) := by simp [CubicBasis.vec,M.root]
  change Algebra.norm K (π:F) = val a D.u
  rw [← e,M.basis.norm_vec]
  simp [form]

theorem Model.size (M : D.Model a π) {h : ℤ} {f : T ℤ → ZMod 3}
    (A : OrderRule a D.d h f) : (Algebra.norm ℤ π).natAbs = (N D.d D.u).natAbs := by
  rw [← absNorm_span_singleton,← absNorm_relNorm (𝓞 K),relNorm_singleton,
    M.norm,absNorm_span_singleton,A.norm]

abbrev divisible (q : ℕ) (z : T ℤ) := (q:ℤ) ∣ z.a ∧ (q:ℤ) ∣ z.b ∧ (q:ℤ) ∣ z.c
abbrev clears (D : ShiftData) (q k : ℕ) :=
  divisible q (D.power k).a ∧ divisible q (D.power k).b ∧ divisible q (D.power k).c

omit [NumberField K] [NumberField F] in
theorem Model.nil (M : D.Model a π) {q k : ℕ} (H : D.clears q k) :
    (q:𝓞 F) ∣ π^k := by
  let m := algebraMap (𝓞 K) (𝓞 F)
  have dv (z : T ℤ) (hz : divisible q z) : (q:𝓞 F) ∣ m (evaluate a z) := by
    obtain ⟨⟨r,er⟩,⟨s,es⟩,⟨t,et⟩⟩ := hz
    refine ⟨m (evaluate a ⟨r,s,t⟩),?_⟩
    simp only [evaluate,er,es,et,map_add,map_mul,map_intCast,map_pow]
    push_cast
    ring
  have eq : π^k = m (evaluate a (D.power k).a) + m (evaluate a (D.power k).b)*π +
      m (evaluate a (D.power k).c)*π^2 := by
    apply RingOfIntegers.ext
    have e := M.power k
    simp only [Model.vec,CubicBasis.vec,M.basis.one,M.basis.square,← M.root,
      Algebra.smul_def,mul_one,val] at e
    simp only [map_pow,map_add,map_mul,m]
    exact e.symm
  rw [eq]
  exact dvd_add (dvd_add (dv _ H.1) (dvd_mul_of_dvd_left (dv _ H.2.1) _))
    (dvd_mul_of_dvd_left (dv _ H.2.2) _)

variable {L : Type*} [Field L] [NumberField L] [Algebra L F] {b : 𝓞 L} {E : ShiftData}
variable {f g : T ℤ → ZMod 3} {p q n : ℕ}

/-- Only the recurrence and the characters are inputs to this finite test.
The row at a given exponent cannot be replaced by another of equal norm. -/
abbrev passes (D E : ShiftData) (f g : T ℤ → ZMod 3) (p k : ℕ) :=
  let x := D.normFactor k
  let y := E.normFactor k
  Nat.Coprime (N D.d x).natAbs p ∧ Nat.Coprime (N E.d y).natAbs p ∧ f x + g y = 0

theorem Model.mark (M : D.Model a π) (W : E.Model b π) {k : ℕ}
    (ok : passes D E f g p k) :
    JointMark a b D.d E.d p f g (1+π^k) 0 := by
  refine ⟨_,_,⟨_,M.normFactor k,?_,rfl⟩,⟨_,W.normFactor k,?_,rfl⟩,ok.2.2⟩
  · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast];exact ok.1
  · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast];exact ok.2.1

theorem cancel (M : D.Model a π) (W : E.Model b π)
    (A : OrderRule a D.d p f) (B : OrderRule b E.d p g)
    (hp : p.Prime) (hq : p ∣ q) (odd : Odd q)
    (div : p ∣ (N D.d D.u).natAbs)
    (bound : Nat.gcd (N D.d D.u).natAbs (q^Module.finrank ℚ F) ∣ p)
    (hn : 0 < n) (nil : D.clears q n)
    (precA : Precise a f q) (precB : Precise b g q)
    (steps : ∀ i : Fin n, 0 < i.val → passes D E f g p i.val)
    (x : 𝓞 F) (v : ZMod 3) (mk : JointMark a b D.d E.d p f g x v) : v = 0 := by
  refine cancelJoint A B M.basis W.basis π hp odd ?_ hn (M.nil nil) precA precB ?_ x v mk
  · apply LocalFiltration.indexExact π hp hq
    · rwa [M.size A]
    · rwa [M.size A,RingOfIntegers.rank]
  · exact fun k pos lt => M.mark W (steps ⟨k,lt⟩ pos)

end ShiftData
end Adynatos.Pure
