import Jump
import Mathlib.Algebra.Order.Ring.Abs

namespace Adynatos.Tangent
set_option maxHeartbeats 3200000
abbrev V := ℤ × ℤ × ℤ

def form (a x : V) := a.1*x.1^3 + a.2.1*x.2.1^3 + a.2.2*x.2.2^3
def polar (a x v : V) :=
  a.1*x.1^2*v.1 + a.2.1*x.2.1^2*v.2.1 + a.2.2*x.2.2^2*v.2.2
def scale (s : ℤ) (x : V) : V := (s*x.1,s*x.2.1,s*x.2.2)

def Exact (a x v : V) :=
  let D := form a v
  let N := 3*polar a v x
  D≠0 ∧ polar a x v=0 ∧ D∣N*v.1 ∧ D∣N*v.2.1 ∧ D∣N*v.2.2

/-- At a double root the remaining intersection parameter is -N/D.
    Check each coordinate of the displacement separately. -/
theorem move {a x v : V} (ok : Exact a x v) :
    ∃ y : V, scale (form a v) y = scale (form a v) x - scale (3*polar a v x) v ∧
      form a y = form a x := by
  let D := form a v
  let B := polar a v x
  obtain ⟨hd,h,⟨u,hu⟩,⟨w,hw⟩,⟨t,ht⟩⟩ := ok
  let y : V := (x.1-u,x.2.1-w,x.2.2-t)
  have link : scale D y = scale D x - scale (3*B) v := by
    change 3*B*v.1=D*u at hu
    change 3*B*v.2.1=D*w at hw
    change 3*B*v.2.2=D*t at ht
    simp [scale,y,mul_sub,hu,hw,ht]
  refine ⟨y,link,?_⟩
  apply Int.eq_of_mul_eq_mul_left (pow_ne_zero 3 hd)
  change D^3*form a y = D^3*form a x
  rw [show D^3*form a y=form a (scale D y) by unfold form scale; ring,link]
  have e : B=polar a v x := rfl
  have f : D=form a v := rfl
  simp only [scale,form,polar,Prod.fst_sub,Prod.snd_sub] at h e f ⊢
  linear_combination -9*D^2*B*h - 27*D*B^2*e + 27*B^3*f

/-- A direction field given by the gradient crossed with an integer vector. -/
def direction (a x h : V) : V :=
  let i := a.1*x.1^2
  let j := a.2.1*x.2.1^2
  let l := a.2.2*x.2.2^2
  (j*h.2.2-l*h.2.1,l*h.1-i*h.2.2,i*h.2.1-j*h.1)

theorem tangent (a x h : V) : polar a x (direction a x h)=0 := by
  unfold polar direction
  dsimp only
  ring

/-- Check the complete table of base points and directions modulo three.
    Cubes lift to modulus nine, as do terms carrying an explicit factor three. -/
def triples (test : V → Bool) :=
  [0,1,2].all fun i => [0,1,2].all fun j => [0,1,2].all fun l => test (i,j,l)

def filterTest (a : V) (k : ℤ) := triples fun x =>
  if form a x % 9 ≠ k % 9 then true else
    triples fun v =>
      let N := 3*polar a v x
      decide ((polar a x v % 3=0 ∧
        (form a v % 9=0 → N*v.1%9=0 ∧ N*v.2.1%9=0 ∧ N*v.2.2%9=0)) →
        v.1=v.2.1 ∧ v.2.1=v.2.2)

private def red (x : V) : V := (x.1%3,x.2.1%3,x.2.2%3)

private theorem useTest {test : V → Bool} (h : triples test=true) (x : V) :
    test (red x)=true := by
  have mem (n : ℤ) : n%3 ∈ ([0,1,2] : List ℤ) := by simp; omega
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ (mem x.1))
    _ (mem x.2.1)) _ (mem x.2.2)

private theorem cubeRed (x : ℤ) : (x%3)^3 ≡ x^3 [ZMOD 9] := by
  apply Int.modEq_iff_dvd.mpr
  let q := x/3
  have hx : x=x%3+3*q := (Int.emod_add_mul_ediv x 3).symm
  refine ⟨(x%3)^2*q+3*(x%3)*q^2+3*q^3,?_⟩
  linear_combination (x^2+x*(x%3+3*q)+(x%3+3*q)^2)*hx

private theorem formRed (a x : V) : form a (red x) ≡ form a x [ZMOD 9] :=
  (((Int.ModEq.refl a.1).mul (cubeRed x.1)).add
    ((Int.ModEq.refl a.2.1).mul (cubeRed x.2.1))).add
      ((Int.ModEq.refl a.2.2).mul (cubeRed x.2.2))

private theorem polarRed (a x v : V) : polar a (red x) (red v) ≡ polar a x v [ZMOD 3] := by
  have term (b i j : ℤ) := ((Int.ModEq.refl b).mul ((Int.mod_modEq i 3).pow 2)).mul
    (Int.mod_modEq j 3)
  exact ((term _ _ _).add (term _ _ _)).add (term _ _ _)

theorem necessary {a x v : V} {k : ℤ} (test : filterTest a k=true) (eq : form a x=k)
    (ok : Exact a x v) : v.1%3=v.2.1%3 ∧ v.2.1%3=v.2.2%3 := by
  have row := useTest test x
  simp only [(formRed a x).eq,eq,ne_eq,not_true_eq_false,ite_false] at row
  have accept := useTest row v
  obtain ⟨_,h,di,dj,dl⟩ := ok
  apply of_decide_eq_true accept
  refine ⟨by rw [(polarRed a x v).eq,h]; rfl,?_⟩
  intro hd
  rw [(formRed a v).eq] at hd
  have nine := Int.dvd_iff_emod_eq_zero.mpr hd
  have coord (t : ℤ) (ht : form a v ∣ 3*polar a v x*t) :
      3*polar a (red v) (red x)*(t%3)%9=0 := by
    have hc := (polarRed a v x).mul (Int.mod_modEq t 3)
    obtain ⟨q,hq⟩ := hc.dvd
    obtain ⟨b,hb⟩ := dvd_trans nine ht
    apply Int.dvd_iff_emod_eq_zero.mp
    refine ⟨b-q,?_⟩
    linear_combination hb-3*hq
  exact ⟨coord _ di,coord _ dj,coord _ dl⟩

def dot (u v : V) := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2
def sum (h : V) := h.1+h.2.1+h.2.2

theorem plane (a x h : V) : dot h (direction a x h)=0 := by
  unfold dot direction
  dsimp only
  ring

theorem unscale {a x v : V} {c : ℤ} (hc : c≠0)
    (ok : Exact a x (scale c v)) : Exact a x v := by
  obtain ⟨hd,h,di,dj,dl⟩ := ok
  have den : form a (scale c v)=c^3*form a v := by unfold form scale; ring
  have num : polar a (scale c v) x=c^2*polar a v x := by unfold polar scale; ring
  rw [den] at hd
  rw [show polar a x (scale c v)=c*polar a x v by unfold polar scale; ring] at h
  have cancel (t : ℤ)
      (p : form a (scale c v) ∣ 3*polar a (scale c v) x*(c*t)) :
      form a v ∣ 3*polar a v x*t := by
    rw [den,num,show 3*(c^2*polar a v x)*(c*t)=c^3*(3*polar a v x*t) by ring] at p
    exact Int.dvd_of_mul_dvd_mul_left (pow_ne_zero 3 hc) p
  exact ⟨right_ne_zero_of_mul hd,(mul_eq_zero.mp h).resolve_left hc,
    cancel _ di,cancel _ dj,cancel _ dl⟩

/-- Remove all common powers of three, with no bound on direction size. -/
theorem normalize {a x v : V} {k : ℤ} (test : filterTest a k=true) (eq : form a x=k)
    (ok : Exact a x v) : ∃ w c, Exact a x w ∧ v=scale c w ∧ w.1%3≠0 := by
  by_contra bad
  apply Adynatos.descent (fun n => ∃ w c, Exact a x w ∧ v=scale c w ∧ |form a w|=n)
  · exact ⟨_,abs_pos.mpr ok.1,v,1,ok,by simp [scale],rfl⟩
  rintro n hn ⟨w,c,good,fixed,hw⟩
  obtain ⟨i,j⟩ := necessary test eq good
  have zero : w.1%3=0 := by
    by_contra nz
    exact bad ⟨w,c,good,fixed,nz⟩
  let z : V := (w.1/3,w.2.1/3,w.2.2/3)
  have back : scale 3 z=w := by
    ext <;> simp only [scale,z] <;> omega
  have sub : Exact a x z := unscale (c:=3) (by decide) (by rw [back];exact good)
  have size : |27*form a z|=n := by
    rw [← hw,← show form a (scale 3 z)=27*form a z by unfold form scale; ring,back]
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<27)] at size
  refine ⟨_,abs_pos.mpr sub.1,by omega,z,c*3,sub,?_,rfl⟩
  rw [fixed,← back]
  simp [scale,mul_assoc]

theorem normal {a x v : V} {k : ℤ} (test : filterTest a k=true) (eq : form a x=k)
    (ok : Exact a x v) (h : V) (perp : dot h v=0) : 3 ∣ sum h := by
  obtain ⟨w,c,good,fixed,nz⟩ := normalize test eq ok
  have ne : c≠0 := by
    intro e
    exact ok.1 (by simp [fixed,e,scale,form])
  rw [fixed,show dot h (scale c w)=c*dot h w by unfold dot scale; ring] at perp
  have zero := (mul_eq_zero.mp perp).resolve_left ne
  obtain ⟨i,j⟩ := necessary test eq good
  have congr : dot h w ≡ sum h*w.1 [ZMOD 3] := by
    unfold dot sum
    rw [add_mul,add_mul]
    exact ((Int.ModEq.refl _).add ((Int.ModEq.refl _).mul
      (show w.2.1 ≡ w.1 [ZMOD 3] from i.symm))).add
      ((Int.ModEq.refl _).mul (show w.2.2 ≡ w.1 [ZMOD 3] from (i.trans j).symm))
  have e := congr.eq
  rw [zero,Int.mul_emod] at e
  rcases (show w.1%3=1 ∨ w.1%3=2 by omega) with hh|hh <;> rw [hh] at e <;> omega

/-- Conditions for an exact displacement class, checked on residue vectors. -/
def shiftTest (a : V) (k : ℤ) := triples fun x =>
  if form a x % 9 ≠ k % 9 then true else
    [1,2].all fun t : ℤ =>
      decide (3∣k ∧ form a (t,t,t)%9=3*t ∧
        ((t=x.1 ∧ t=x.2.1 ∧ t=x.2.2) ∨ (t+x.1=3 ∧ t+x.2.1=3 ∧ t+x.2.2=3)))

private theorem delta {D B k w u : ℤ} (dk : 3∣k) (db : 9∣B+k)
    (nz : w%3≠0) (hd : D%9=3*(w%3)) (link : D*u= -(3*B)*w) :
    u ≡ k [ZMOD 9] := by
  obtain ⟨r,hr⟩ := dk
  obtain ⟨s,hs⟩ := db
  have h : 27∣D*(k-u) := by
    have d : 9∣D-3*w := by omega
    obtain ⟨q,hq⟩ := d
    refine ⟨r*q+s*w,?_⟩
    linear_combination k*hq + 9*q*hr + 3*w*hs - link
  obtain ⟨p,hp⟩ := h
  apply Int.modEq_iff_dvd.mpr
  -- Invert D/3 modulo nine, using (e+3q)(e-3q) = 1-9q² for e = ±1.
  obtain ⟨e,q,he,hq⟩ : ∃ e q : ℤ, e^2=1 ∧ D=3*e+9*q := by
    rcases (show w%3=1 ∨ w%3=2 by omega) with h|h
    · exact ⟨1,D/9,by decide,by omega⟩
    · exact ⟨-1,D/9+1,by decide,by omega⟩
  refine ⟨p*(e-3*q)+q^2*(k-u),?_⟩
  apply Int.eq_of_mul_eq_mul_left (by decide : (3:ℤ)≠0)
  linear_combination (e-3*q)*hp - (e-3*q)*(k-u)*hq - 3*(k-u)*he

def Shift (x y : V) (k : ℤ) :=
  y.1-x.1 ≡ k [ZMOD 9] ∧ y.2.1-x.2.1 ≡ k [ZMOD 9] ∧ y.2.2-x.2.2 ≡ k [ZMOD 9]

theorem alignment {a x w : V} {k : ℤ} (test : filterTest a k=true)
    (check : shiftTest a k=true) (eq : form a x=k) (good : Exact a x w) (nz : w.1%3≠0) :
    3∣k ∧ form a w%9=3*(w.1%3) ∧ ∃ e : ℤ, ∃ z : V, e^2=1 ∧ w=scale e x+scale 3 z := by
  obtain ⟨i,j⟩ := necessary test eq good
  have row := useTest check x
  simp only [(formRed a x).eq,eq,ne_eq,not_true_eq_false,ite_false] at row
  have mem : w.1%3 ∈ ([1,2] : List ℤ) := by simp; omega
  obtain ⟨dk,hd,hx⟩ := of_decide_eq_true (List.all_eq_true.mp row _ mem)
  have den : form a w%9=3*(w.1%3) := by
    rw [← (formRed a w).eq]
    simpa only [red,← j,← i] using hd
  -- The mixed term vanishes by tangency. The square of w ± x contributes a factor nine.
  refine ⟨dk,den,?_⟩
  · simp only [red] at hx
    rcases hx with h|h
    · refine ⟨1,((w.1-x.1)/3,(w.2.1-x.2.1)/3,(w.2.2-x.2.2)/3),by decide,?_⟩
      ext <;> simp only [scale,Prod.fst_add,Prod.snd_add] <;> omega
    · refine ⟨-1,((w.1+x.1)/3,(w.2.1+x.2.1)/3,(w.2.2+x.2.2)/3),by decide,?_⟩
      ext <;> simp only [scale,Prod.fst_add,Prod.snd_add] <;> omega

theorem shiftedMove {a x v : V} {k : ℤ} (test : filterTest a k=true)
    (check : shiftTest a k=true) (eq : form a x=k) (ok : Exact a x v) :
    ∃ y, scale (form a v) y = scale (form a v) x - scale (3*polar a v x) v ∧
      form a y=form a x ∧ Shift x y k := by
  obtain ⟨w,c,good,fixed,nz⟩ := normalize test eq ok
  obtain ⟨i,j⟩ := necessary test eq good
  obtain ⟨y,link,same⟩ := move good
  have hl := congrArg Prod.fst link
  have hm := congrArg (fun t : V => t.2.1) link
  have hn := congrArg (fun t : V => t.2.2) link
  simp only [scale,Prod.fst_sub,Prod.snd_sub] at hl hm hn
  refine ⟨y,?_,same,?_⟩
  · rw [fixed,show form a (scale c w)=c^3*form a w by unfold form scale; ring,
        show polar a (scale c w) x=c^2*polar a w x by unfold polar scale; ring]
    ext <;> simp only [scale,Prod.fst_sub,Prod.snd_sub]
    · linear_combination c^3*hl
    · linear_combination c^3*hm
    · linear_combination c^3*hn
  obtain ⟨dk,den,e,z,he,hz⟩ := alignment test check eq good nz
  have db : 9∣polar a w x+k := by
    refine ⟨polar a z x,?_⟩
    have ortho := good.2.1
    rw [hz] at ortho ⊢
    rw [← eq]
    simp only [form,polar,scale,Prod.fst_add,Prod.snd_add] at ortho ⊢
    linear_combination 2*e*ortho - (a.1*x.1^3+a.2.1*x.2.1^3+a.2.2*x.2.2^3)*he
  exact ⟨delta dk db nz den (by linear_combination hl),
    delta dk db (by omega : w.2.1%3≠0) (by rw [den,← i]) (by linear_combination hm),
    delta dk db (by omega : w.2.2%3≠0) (by rw [den,← j,← i]) (by linear_combination hn)⟩

def axes (B : ℕ) : List V :=
  let axis := (List.range (2*B+1)).map fun i => (i:ℤ)-B
  (axis.flatMap fun i => axis.flatMap fun j => axis.map fun l => (i,j,l)).filter fun h =>
    decide ((0<h.1 ∨ (h.1=0 ∧ (0<h.2.1 ∨ (h.2.1=0 ∧ 0<h.2.2)))) ∧
      Nat.gcd (Int.gcd h.1 h.2.1) h.2.2.natAbs=1)

def feasible (a x v : V) (m : ℤ) :=
  ∃ t : V, let D := form a v
           let N := 3*polar a v x
           D*t.1 ≡ N*v.1 [ZMOD m] ∧ D*t.2.1 ≡ N*v.2.1 [ZMOD m] ∧
             D*t.2.2 ≡ N*v.2.2 [ZMOD m]

def obstruction (a x v : V) (m : ℤ) :=
  let g : ℤ := Int.gcd (form a v) m
  let N := 3*polar a v x
  decide (¬(g∣N*v.1 ∧ g∣N*v.2.1 ∧ g∣N*v.2.2))

theorem reject {a x v : V} {m : ℤ} (test : obstruction a x v m=true) :
    ¬ feasible a x v m := by
  rintro ⟨t,h1,h2,h3⟩
  have transfer {b c : ℤ} (h : form a v*b ≡ c [ZMOD m]) :
      (Int.gcd (form a v) m:ℤ)∣c :=
    (Int.ModEq.of_dvd (Int.gcd_dvd_right _ _) h).dvd_iff.mp
      (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) b)
  exact of_decide_eq_true test ⟨transfer h1,transfer h2,transfer h3⟩

/-- The first two conclusions concern every integer solution. The last gives
    a single modular counterexample to covering the level by the listed maps. -/
def Limits (a : V) (k : ℤ) (B : ℕ) :=
  (∀ x v, form a x=k → Exact a x v →
     (∃ y, scale (form a v) y = scale (form a v) x - scale (3*polar a v x) v ∧
       form a y=form a x ∧ Shift x y k) ∧ (∀ h, dot h v=0 → 3∣sum h) ∧ v.1%3=v.2.1%3 ∧ v.2.1%3=v.2.2%3) ∧
  (∀ x h, form a x=k → Exact a x (direction a x h) → 3∣sum h) ∧
  ∃ m : ℤ, ∃ x : V, 1<m ∧ form a x ≡ k [ZMOD m] ∧
    ∀ h ∈ axes B, polar a x (direction a x h)=0 ∧ ¬ feasible a x (direction a x h) m

theorem limits {a x : V} {k m : ℤ} {B : ℕ}
    (test : filterTest a k=true) (check : shiftTest a k=true) (hm : 1<m) (base : form a x ≡ k [ZMOD m])
    (all : (axes B).all (fun h => obstruction a x (direction a x h) m)=true) :
    Limits a k B := by
  exact ⟨fun _ _ eq ok => ⟨shiftedMove test check eq ok,normal test eq ok,necessary test eq ok⟩,
    fun _ h eq ok => normal test eq ok h (plane _ _ h),
    m,x,hm,base,fun h hh => ⟨tangent a x h,reject (List.all_eq_true.mp all h hh)⟩⟩

def height (x : V) := max |x.1| (max |x.2.1| |x.2.2|)

/-- An explicit integral image witnesses all three exact divisions. -/
def ExampleStep (a : V) (k : ℤ) (x h y : V) :=
  let v := direction a x h
  form a x=k ∧ form a v≠0 ∧ polar a x v=0 ∧
  scale (form a v) y = scale (form a v) x - scale (3*polar a v x) v ∧
  form a y=k ∧ height y < height x

instance (a : V) (k : ℤ) (x h y : V) : Decidable (ExampleStep a k x h y) := by
  unfold ExampleStep
  dsimp only
  infer_instance

end Adynatos.Tangent
