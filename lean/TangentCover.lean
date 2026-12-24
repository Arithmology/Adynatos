import Tangent
import AdynatosResidues

namespace Adynatos.Tangent
open Adynatos.Residues (memResidues residues)
set_option maxHeartbeats 8000000

def Primitive (v : V) := ∃ l : V, dot l v=1

theorem primitiveMove {a x v : V} (ok : Exact a x v) :
    ∃ w c, Primitive w ∧ Exact a x w ∧ v=scale c w ∧ c≠0 := by
  obtain ⟨i,j,l⟩ := v
  let g : ℤ := Int.gcd i j
  let c : ℤ := Int.gcd g l
  have ne : c≠0 := by
    intro h
    simp only [c,g,Nat.cast_eq_zero,Int.gcd_eq_zero_iff] at h
    exact ok.1 (by simp [form,h.1.1,h.1.2,h.2])
  obtain ⟨u,hu⟩ := dvd_trans (Int.gcd_dvd_left g l) (Int.gcd_dvd_left i j)
  obtain ⟨v,hv⟩ := dvd_trans (Int.gcd_dvd_left g l) (Int.gcd_dvd_right i j)
  obtain ⟨w,hw⟩ := Int.gcd_dvd_right g l
  have link : (i,j,l)=scale c (u,v,w) := by
    exact Prod.ext hu (Prod.ext hv hw)
  refine ⟨(u,v,w),c,?_,unscale ne (by rw [← link];exact ok),link,ne⟩
  refine ⟨(Int.gcdA i j*Int.gcdA g l,Int.gcdB i j*Int.gcdA g l,Int.gcdB g l),?_⟩
  have eq : c=(i*Int.gcdA i j+j*Int.gcdB i j)*Int.gcdA g l+l*Int.gcdB g l := by
    rw [← Int.gcd_eq_gcd_ab]
    exact Int.gcd_eq_gcd_ab g l
  change i=c*u at hu
  change j=c*v at hv
  change l=c*w at hw
  apply Int.eq_of_mul_eq_mul_left ne
  simp only [dot]
  linear_combination -eq - Int.gcdA i j*Int.gcdA g l*hu - Int.gcdB i j*Int.gcdA g l*hv -
    Int.gcdB g l*hw

/-- Eliminate both polar forms from an exact move, before choosing a plane. -/
theorem productDivisor {a x v : V} {k : ℤ} (eq : form a x=k) (ok : Exact a x v) :
    form a v ∣ 3*k*(v.1*v.2.1*v.2.2) := by
  obtain ⟨_,h,⟨u,hu⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := ok
  let i := x.1
  let j := x.2.1
  let l := x.2.2
  refine ⟨3*i*j*l-u*j*l-b*i*l-c*i*j,?_⟩
  rw [← eq]
  simp only [form,polar,i,j,l] at *
  linear_combination 3*(v.2.1*v.2.2*x.1+v.1*v.2.2*x.2.1+v.1*v.2.1*x.2.2)*h -
    x.2.1*x.2.2*hu - x.1*x.2.2*hb - x.1*x.2.1*hc

theorem primitiveDivisor {a x v : V} (p : Primitive v) (ok : Exact a x v) :
    form a v ∣ 3*polar a v x := by
  obtain ⟨l,hl⟩ := p
  obtain ⟨_,_,⟨u,hu⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := ok
  refine ⟨dot l (u,b,c),?_⟩
  simp only [dot] at hl ⊢
  linear_combination l.1*hu+l.2.1*hb+l.2.2*hc-3*polar a v x*hl

theorem level {a x v : V} {k : ℤ} (test : filterTest a k=true) (check : shiftTest a k=true)
    (eq : form a x=k) (ok : Exact a x v) (p : Primitive v) :
    form a v%27=(2*k)%27 ∨ form a v%27=(-2*k)%27 := by
  obtain ⟨h,j⟩ := necessary test eq ok
  have nz : v.1%3≠0 := by
    intro z
    obtain ⟨l,hl⟩ := p
    have d : 3∣dot l v := by
      unfold dot
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right (by omega) _)
        (dvd_mul_of_dvd_right (by omega) _)) (dvd_mul_of_dvd_right (by omega) _)
    omega
  obtain ⟨_,_,e,w,he,hw⟩ := alignment test check eq ok nz
  have lift : form a v ≡ -2*e^3*k [ZMOD 27] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-form a w-e*polar a w x,?_⟩
    have ortho := ok.2.1
    rw [hw] at ortho ⊢
    rw [← eq]
    simp only [form,polar,scale,Prod.fst_add,Prod.snd_add] at ortho ⊢
    linear_combination -3*e^2*ortho
  rcases (show e=1 ∨ e= -1 by
    have t : (e-1)*(e+1)=0 := by linear_combination he
    rcases mul_eq_zero.mp t with h|h <;> omega) with z|z
  · right
    simpa [z] using lift.eq
  · left
    simpa [z] using lift.eq

/-- Project joint local constraints on a base point and a primitive direction
    to a list of allowed denominator residues. -/
def vectors (m : ℕ) (f : V → Bool) :=
  (residues m).all fun i => (residues m).all fun j => (residues m).all fun l => f (i,j,l)

def reduceV (m : ℕ) (v : V) : V := (v.1%m,v.2.1%m,v.2.2%m)

theorem atV {m : ℕ} (hm : 0<m) {f : V → Bool} (h : vectors m f=true) (v : V) :
    f (reduceV m v)=true :=
  List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ (memResidues m hm v.1))
    _ (memResidues m hm v.2.1)) _ (memResidues m hm v.2.2)

def project (a : V) (k : ℤ) (m : ℕ) (p : ℤ) (r : List ℤ) := vectors m fun x =>
  if form a x%m ≠ k%m then true else
    vectors m fun v =>
      let D := form a v
      if D%m ∈ r then true else
        decide (polar a x v%m ≠ 0 ∨
          ¬ ((Int.gcd D m : ℤ)∣3*polar a v x) ∨
          (p∣v.1 ∧ p∣v.2.1 ∧ p∣v.2.2))

theorem projected {a x v : V} {k p : ℤ} {m : ℕ} {r : List ℤ}
    (hm : 0<m) (hp : 1<p) (pm : p∣(m:ℤ)) (test : project a k m p r=true)
    (eq : form a x=k) (ok : Exact a x v) (pr : Primitive v) : form a v%m ∈ r := by
  have red (y : V) : form a (reduceV m y) ≡ form a y [ZMOD m] :=
    (((Int.ModEq.refl a.1).mul ((Int.mod_modEq _ _).pow 3)).add
      ((Int.ModEq.refl a.2.1).mul ((Int.mod_modEq _ _).pow 3))).add
        ((Int.ModEq.refl a.2.2).mul ((Int.mod_modEq _ _).pow 3))
  have pol (y z : V) : polar a (reduceV m y) (reduceV m z) ≡ polar a y z [ZMOD m] := by
    have term (b i j : ℤ) := ((Int.ModEq.refl b).mul ((Int.mod_modEq i m).pow 2)).mul
      (Int.mod_modEq j m)
    exact ((term _ _ _).add (term _ _ _)).add (term _ _ _)
  have row := atV hm test x
  simp only [(red x).eq,eq,ne_eq,not_true_eq_false,ite_false] at row
  have cell := atV hm row v
  by_contra bad
  simp only [(red v).eq, bad,ite_false,(pol x v).eq,ok.2.1,Int.zero_emod,
    not_true_eq_false, false_or] at cell
  rcases of_decide_eq_true cell with h|⟨hi,hj,hl⟩
  · apply h
    let d : ℤ := Int.gcd (form a (reduceV m v)) m
    have dm : d∣(m:ℤ) := Int.gcd_dvd_right _ _
    have div : d∣form a v :=
      (Int.ModEq.of_dvd dm (red v)).dvd_iff.mp (Int.gcd_dvd_left _ _)
    exact (Int.ModEq.of_dvd dm ((pol v x).mul_left 3)).dvd_iff.mpr
      (dvd_trans div (primitiveDivisor pr ok))
  · obtain ⟨l,hl'⟩ := pr
    have tr (t : ℤ) (h : p∣t%m) : p∣t := (Int.ModEq.of_dvd pm (Int.mod_modEq t m)).dvd_iff.mp h
    have d : p∣dot l v := dvd_add (dvd_add (dvd_mul_of_dvd_right (tr _ hi) _)
      (dvd_mul_of_dvd_right (tr _ hj) _)) (dvd_mul_of_dvd_right (tr _ hl) _)
    rw [hl'] at d
    exact (not_le.mpr hp) (Int.le_of_dvd (by decide) d)

namespace Cover

def cube (i j l : ℤ) := i^3+j^3+l^3

/-- Symmetric consequences for the direction alone. The solver supplies R. -/
structure Frame (k : ℤ) (R : ℤ → Prop) (i j l : ℤ) : Prop where
  bez : ∃ a b c : ℤ, a*i+b*j+c*l=1
  nz : cube i j l≠0
  mixed : ¬ ((0<i ∧ 0<j ∧ 0<l) ∨ (i<0 ∧ j<0 ∧ l<0))
  div : cube i j l ∣ 3*k*(i*j*l)
  tests : R (cube i j l)

variable {k i j l : ℤ} {R : ℤ → Prop}

theorem Frame.swap (f : Frame k R i j l) : Frame k R j i l := by
  obtain ⟨a,b,c,h⟩ := f.bez
  have e : cube j i l=cube i j l := by unfold cube; ring
  exact ⟨⟨b,a,c,by omega⟩,by rw [e];exact f.nz,by have := f.mixed; omega,
    by rw [e,mul_comm j i];exact f.div,by rw [e];exact f.tests⟩

theorem Frame.rot (f : Frame k R i j l) : Frame k R j l i := by
  obtain ⟨a,b,c,h⟩ := f.bez
  have e : cube j l i=cube i j l := by unfold cube; ring
  exact ⟨⟨b,c,a,by omega⟩,by rw [e];exact f.nz,by have := f.mixed; omega,
    by rw [e,show j*l*i=i*j*l by ring];exact f.div,by rw [e];exact f.tests⟩

def Cut (k : ℤ) (R : ℤ → Prop) (r s : ℤ) :=
  ∀ u v : ℤ, Frame k R u v (r*u+s*v) → False

def fits (r s i j l : ℤ) := decide (l≠0 ∧ i= -l*r ∧ j= -l*s)
def matchesPlane (r s : ℤ) (h : V) :=
  let (a,b,c) := h
  fits r s a b c || fits r s b c a || fits r s c a b ||
  fits r s b a c || fits r s a c b || fits r s c b a

theorem missed {r s : ℤ} {h : V} (cut : Cut k R r s) (f : Frame k R i j l)
    (matchH : matchesPlane r s h=true) (eq : dot h (i,j,l)=0) : False := by
  have one {x y z a b c : ℤ} (fr : Frame k R x y z) (m : fits r s a b c=true)
      (e : a*x+b*y+c*z=0) : False := by
    obtain ⟨hc,ha,hb⟩ := of_decide_eq_true m
    rw [ha,hb] at e
    have hz : z=r*x+s*y := Int.eq_of_mul_eq_mul_left hc (by linear_combination e)
    rw [hz] at fr
    exact cut _ _ fr
  simp only [matchesPlane,Bool.or_eq_true] at matchH
  simp only [dot] at eq
  rcases matchH with (((((m|m)|m)|m)|m)|m)
  · exact one f m eq
  · exact one f.rot m (by linear_combination eq)
  · exact one f.rot.rot m (by linear_combination eq)
  · exact one f.swap m (by linear_combination eq)
  · exact one f.swap.rot m (by linear_combination eq)
  · exact one f.swap.rot.rot m (by linear_combination eq)

def Excluded (k : ℤ) (hs : List V) :=
  ∀ x v, form (1,1,1) x=k → Exact (1,1,1) x v → ∀ h ∈ hs, dot h v≠0

theorem excluded {hs : List V} {cuts : List (ℤ × ℤ)} (hk : k≠0)
    (tests : ∀ x v, form (1,1,1) x=k → Exact (1,1,1) x v → Primitive v →
      R (form (1,1,1) v))
    (proofs : ∀ rs ∈ cuts, Cut k R rs.1 rs.2)
    (coverage : hs.all (fun h => cuts.any (fun rs => matchesPlane rs.1 rs.2 h))=true) :
    Excluded k hs := by
  intro x v eq ok h hh hp
  obtain ⟨w,c,prim,good,link,hc⟩ := primitiveMove ok
  have e : dot h w=0 := by
    rw [link,show dot h (scale c w)=c*dot h w by unfold dot scale; ring] at hp
    exact (mul_eq_zero.mp hp).resolve_left hc
  obtain ⟨rs,mem,m⟩ := List.any_eq_true.mp (List.all_eq_true.mp coverage h hh)
  apply missed (proofs rs mem) _ m e
  have den (z : V) : form (1,1,1) z=cube z.1 z.2.1 z.2.2 := by simp [form,cube]
  refine ⟨?_,by rw [← den];exact good.1,?_,by rw [← den];exact productDivisor eq good,
    by rw [← den];exact tests _ _ eq good prim⟩
  · obtain ⟨t,ht⟩ := prim
    exact ⟨t.1,t.2.1,t.2.2,ht⟩
  · have ortho := good.2.1
    simp only [polar,one_mul] at ortho
    have vanishes (u t z : ℤ) (hu : 0<u) (ht : 0<t) (hz : 0<z)
        (e : x.1^2*u+x.2.1^2*t+x.2.2^2*z=0) : False := by
      have bound (b a : ℤ) (p : 0<a) := mul_le_mul_of_nonneg_left (show 1≤a by omega) (sq_nonneg b)
      have small : x.1^2+x.2.1^2+x.2.2^2≤0 := by
        linarith only [e,bound x.1 u hu,bound x.2.1 t ht,bound x.2.2 z hz]
      have h1 : x.1=0 := by nlinarith [sq_nonneg x.2.1,sq_nonneg x.2.2]
      have h2 : x.2.1=0 := by nlinarith [sq_nonneg x.1,sq_nonneg x.2.2]
      have h3 : x.2.2=0 := by nlinarith [sq_nonneg x.1,sq_nonneg x.2.1]
      exact hk (by rw [← eq];simp [form,h1,h2,h3])
    rintro (⟨a,b,d⟩|⟨a,b,d⟩)
    · exact vanishes _ _ _ a b d ortho
    · exact vanishes _ _ _ (neg_pos.mpr a) (neg_pos.mpr b) (neg_pos.mpr d)
        (by linear_combination -ortho)

variable {r s : ℤ}

theorem Frame.pair (f : Frame k R i j (r*i+s*j)) :
    ∃ a b : ℤ, a*i+b*j=1 := by
  obtain ⟨a,b,c,h⟩ := f.bez
  exact ⟨a+c*r,b+c*s,by linear_combination h⟩

/-- A homogeneous elimination identity bounds a binary factor of the
    denominator by a fixed multiple of the level. -/
theorem eliminate {q C : ℤ} {n : ℕ} (f : Frame k R i j (r*i+s*j))
    (factor : q ∣ cube i j (r*i+s*j))
    (identity : ∀ a b : ℤ, ∃ U V : ℤ, C*(a*i+b*j)^n=q*U+i*j*(r*i+s*j)*V) :
    q ∣ 3*k*C := by
  obtain ⟨a,b,h⟩ := f.pair
  obtain ⟨u,v,e⟩ := identity a b
  rw [h,one_pow,mul_one] at e
  obtain ⟨t,ht⟩ := dvd_trans factor f.div
  refine ⟨3*k*u+t*v,?_⟩
  linear_combination 3*k*e+v*ht

/-- Either keep the cubic or use a quadratic factor. -/
def value (r s : ℤ) (q : Option V) (u v : ℤ) :=
  match q with
  | none => cube u v (r*u+s*v)
  | some (a,b,c) => a*u^2+b*u*v+c*v^2

def projectPair (r s : ℤ) (q : Option V) (m : ℕ) (p : ℤ) (ds qs : List ℤ) :=
  (residues m).all fun u => (residues m).all fun v =>
    decide ((p∣u ∧ p∣v) ∨ (ds≠[] ∧ cube u v (r*u+s*v)%m ∉ ds) ∨ value r s q u v%m ∈ qs)

theorem projectedPair {m : ℕ} {p : ℤ} {ds qs : List ℤ} {q : Option V}
    (f : Frame k R i j (r*i+s*j)) (hm : 0<m) (hp : 1<p) (pm : p∣(m:ℤ))
    (allowed : ds=[] ∨ cube i j (r*i+s*j)%m ∈ ds) (test : projectPair r s q m p ds qs=true) :
    value r s q i j%m ∈ qs := by
  have x := Int.mod_modEq i m
  have y := Int.mod_modEq j m
  have z := (x.mul_left r).add (y.mul_left s)
  have d := ((x.pow 3).add (y.pow 3)).add (z.pow 3)
  have cell := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp test _
    (memResidues m hm i)) _ (memResidues m hm j))
  rcases cell with ⟨u,v⟩|⟨ne,no⟩|h
  · obtain ⟨a,b,e⟩ := f.pair
    have div : p∣a*i+b*j := dvd_add
      (dvd_mul_of_dvd_right ((Int.ModEq.of_dvd pm x).dvd_iff.mp u) _)
      (dvd_mul_of_dvd_right ((Int.ModEq.of_dvd pm y).dvd_iff.mp v) _)
    rw [e] at div
    exact ((not_le.mpr hp) (Int.le_of_dvd (by decide) div)).elim
  · apply False.elim
    apply no
    unfold cube
    rw [d.eq]
    exact allowed.resolve_left ne
  · have link : value r s q (i%m) (j%m) ≡ value r s q i j [ZMOD m] := by
      rcases q with _|⟨a,b,c⟩
      · exact d
      · exact (((x.pow 2).mul_left a).add ((x.mul_left b).mul y)).add ((y.pow 2).mul_left c)
    rwa [← link.eq]

/-- Cover both signs of both factors by testing only through the square root. -/
def pairs (M : ℤ) (B : ℕ) (ok : ℤ → Bool) :=
  (List.range B).all fun n =>
    let d := (n:ℤ)+1
    if d∣M then !(ok d || ok (-d) || ok (M/d) || ok (-(M/d))) else true

theorem noneLeft {M q : ℤ} {B : ℕ} {ok : ℤ → Bool}
    (pos : 0<M) (bd : M<((B:ℤ)+1)^2) (test : pairs M B ok=true)
    (div : q∣M) (pass : ok q=true) : False := by
  obtain ⟨t,ht⟩ := div
  have mid : |q| * |t|=M := by rw [← abs_mul,← ht,abs_of_pos pos]
  have hq : 0 < |q| := abs_pos.mpr (by intro h; rw [h,zero_mul] at ht; omega)
  have ht' : 0 < |t| := abs_pos.mpr (by intro h; rw [h,mul_zero] at ht; omega)
  have row (d b : ℤ) (e : d*b=M) (hd : 0<d) (le : d≤B) :
      ok d=false ∧ ok (-d)=false ∧ ok b=false ∧ ok (-b)=false := by
    have cell := List.all_eq_true.mp test (d-1).toNat (List.mem_range.mpr (by omega))
    have div : d∣M := ⟨b,e.symm⟩
    have val : M/d=b := by rw [← e,Int.mul_ediv_cancel_left _ hd.ne']
    simp only [show ((d-1).toNat:ℤ)+1=d by omega,ite_eq_left div,val] at cell
    simpa [and_assoc] using cell
  have no : ok (|q|)=false ∧ ok (- |q|)=false := by
    by_cases small : |q|≤B
    · exact ⟨(row _ _ mid hq small).1,(row _ _ mid hq small).2.1⟩
    have le : |t|≤B := by
      by_contra! h
      nlinarith [mul_le_mul (show (B:ℤ)+1 ≤ |q| by omega) (show (B:ℤ)+1 ≤ |t| by omega)
        (by omega) hq.le]
    exact (row _ _ ((mul_comm _ _).trans mid) ht' le).2.2
  rcases le_total 0 q with h|h
  · have := no.1
    simp [abs_of_nonneg h,pass] at this
  · have := no.2
    simp [abs_of_nonpos h,pass] at this

def box (r s : ℤ) (q : Option V) (b : ℕ) (d : ℤ) :=
  (residues (2*b+1)).all fun x => (residues (2*b+1)).all fun y =>
    let u := x-b
    let v := y-b
    let w := r*u+s*v
    decide (value r s q u v≠d ∨ cube u v w=0 ∨
      (0<u ∧ 0<v ∧ 0<w) ∨ (u<0 ∧ v<0 ∧ w<0))

theorem outside {q : Option V} {d : ℤ} {b : ℕ} (f : Frame k R i j (r*i+s*j))
    (bound : i^2+j^2 ≤ 4*value r s q i j) (size : 4*d<((b:ℤ)+1)^2)
    (test : box r s q b d=true) : value r s q i j≠d := by
  intro eq
  rw [eq] at bound
  have mem (x : ℤ) (small : x^2≤4*d) : x+b ∈ residues (2*b+1) := by
    have h : -(b:ℤ)≤x ∧ x≤b := by
      constructor
      · by_contra! h
        nlinarith [sq_nonneg (x+b+1)]
      · by_contra! h
        nlinarith [sq_nonneg (x-b-1)]
    exact List.mem_map.mpr ⟨(x+b).toNat,List.mem_range.mpr (by omega),Int.toNat_of_nonneg (by omega)⟩
  have bad := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp test _
    (mem i (by nlinarith [sq_nonneg j]))) _ (mem j (by nlinarith [sq_nonneg i])))
  simp only [add_sub_cancel_right] at bad
  exact f.mixed ((bad.resolve_left (not_not.mpr eq)).resolve_left f.nz)

/-- Every surviving normal in the specified search must be on the list.
    In particular an empty list excludes all these integral tangent moves. -/
def Remaining (k : ℤ) (B : ℕ) (left : List V) :=
  ∀ x v, form (1,1,1) x=k → Exact (1,1,1) x v → ∀ h ∈ axes B, dot h v=0 → h ∈ left

theorem cover {B : ℕ} {left hs : List V} (test : filterTest (1,1,1) k=true)
    (part : (axes B).all (fun h => decide (3∣sum h → h ∈ hs ∨ h ∈ left))=true)
    (blocked : Excluded k hs) : Remaining k B left := by
  intro x v eq ok h mem orth
  have split := of_decide_eq_true (List.all_eq_true.mp part _ mem)
  exact (split (normal test eq ok h orth)).resolve_left (fun bad => blocked x v eq ok h bad orth)

/-- If the level is divisible by m but not by m³, the base cannot vanish
    modulo m. Compress coordinates to cubes using the tangent identity. -/
def cubeProject (m : ℕ) (k : ℤ) (cs ds : List ℤ) :=
  let each := fun (f : ℤ → ℤ → ℤ → Bool) =>
    cs.all fun a => cs.all fun b => cs.all fun c => f a b c
  each fun a b c =>
    if (a+b+c)%m≠k%m ∨ (a=0 ∧ b=0 ∧ c=0) then true else
      each fun u v w =>
        let i := a^2*u
        let j := b^2*v
        let l := c^2*w
        decide ((i+j+l)^3%m=27*i*j*l%m → (u+v+w)%m ∈ ds)

theorem cubeProjected {x v : V} {k : ℤ} {m : ℕ} {cs ds : List ℤ}
    (hm : 0<m) (nk : ¬ (m:ℤ)^3∣k)
    (classes : (residues m).all (fun t => decide (t^3%m ∈ cs ∧ (t^3%m=0 → t=0)))=true)
    (test : cubeProject m k cs ds=true)
    (eq : form (1,1,1) x=k) (ok : Exact (1,1,1) x v) :
    form (1,1,1) v%m ∈ ds := by
  have cls (t : ℤ) : t^3%m ∈ cs ∧ (t^3%m=0 → (m:ℤ)∣t) := by
    have h := of_decide_eq_true (List.all_eq_true.mp classes _ (memResidues m hm t))
    rw [((Int.mod_modEq t m).pow 3).eq] at h
    exact ⟨h.1,fun e => Int.dvd_of_emod_eq_zero (h.2 e)⟩
  have row := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp test _
    (cls x.1).1) _ (cls x.2.1).1) _ (cls x.2.2).1
  have sum (t : V) : (t.1^3%m+t.2.1^3%m+t.2.2^3%m)%m=form (1,1,1) t%m := by
    simp only [form,one_mul]
    exact (((Int.mod_modEq _ m).add (Int.mod_modEq _ m)).add (Int.mod_modEq _ m)).eq
  have nz : ¬(x.1^3%m=0 ∧ x.2.1^3%m=0 ∧ x.2.2^3%m=0) := by
    rintro ⟨a,b,c⟩
    apply nk
    rw [← eq]
    simp only [form,one_mul]
    exact dvd_add (dvd_add (pow_dvd_pow_of_dvd ((cls _).2 a) 3)
      (pow_dvd_pow_of_dvd ((cls _).2 b) 3)) (pow_dvd_pow_of_dvd ((cls _).2 c) 3)
  simp only [sum x,eq,ne_eq,not_true_eq_false,nz,or_self,ite_false] at row
  have cell := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp row _
    (cls v.1).1) _ (cls v.2.1).1) _ (cls v.2.2).1)
  rw [← sum]
  apply cell
  have term (t u : ℤ) : (t^3%m)^2*(u^3%m) ≡ (t^2*u)^3 [ZMOD m] := by
    rw [show (t^2*u)^3=(t^3)^2*u^3 by ring]
    exact ((Int.mod_modEq _ m).pow 2).mul (Int.mod_modEq _ m)
  have i := term x.1 v.1
  have j := term x.2.1 v.2.1
  have l := term x.2.2 v.2.2
  rw [(((i.add j).add l).pow 3).eq,((((i.mul_left 27).mul j).mul l)).eq]
  have sumZero (a b c : ℤ) (h : a+b+c=0) :
      (a^3+b^3+c^3)^3=27*a^3*b^3*c^3 := by
    rw [show c= -a-b by omega]
    ring
  have tang := ok.2.1
  simp only [polar,one_mul] at tang
  rw [sumZero _ _ _ tang]

/-- A power test for a diagonal binary factor. No primality assumption is needed. -/
theorem powerBlock {k i j s : ℤ} {R : ℤ → Prop} {m n : ℕ}
    (f : Frame k R i j (0*i+s*j)) (hm : 1<(m:ℤ))
    (units : (residues m).all (fun t => decide ((t^3)^n%m=if t=0 then 0 else 1))=true)
    (bad : (-(1+s^3))^n%m≠0 ∧ (-(1+s^3))^n%m≠1) :
    value 0 s none i j%m≠0 := by
  intro zero
  have lift (x : ℤ) : (x^3)^n%m=if x%m=0 then 0 else 1 := by
    have h := of_decide_eq_true (List.all_eq_true.mp units _ (memResidues m (by omega) x))
    rwa [(((Int.mod_modEq x m).pow 3).pow n).eq] at h
  have e : i^3 ≡ -(1+s^3)*j^3 [ZMOD m] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show -(1+s^3)*j^3-i^3= -value 0 s none i j by simp only [value,cube];ring]
    exact Int.dvd_neg.mpr (Int.dvd_of_emod_eq_zero zero)
  have he := (e.pow n).eq
  rw [mul_pow,lift,Int.mul_emod,lift] at he
  split_ifs at he with hi hj hj
  · obtain ⟨a,b,h⟩ := f.pair
    have d : (m:ℤ)∣a*i+b*j := dvd_add (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hi) _)
      (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hj) _)
    rw [h] at d
    exact (not_le.mpr hm) (Int.le_of_dvd (by decide) d)
  · exact bad.1 (by simpa using he.symm)
  · simp at he
  · exact bad.2 (by simpa using he.symm)

end Cover
end Adynatos.Tangent
