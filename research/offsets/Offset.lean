import FactorWindow
import Coherent
import BinaryLocal
open Adynatos.Forced
namespace Adynatos.Offset

set_option maxHeartbeats 2600000

/-- An arbitrarily large modulus with an invertible power map, acting
as 1 in an independently chosen finite system of residue tests. -/
theorem freshOne {n : ℕ} (pn : n.Prime) (large : 2<n) (M B : ℕ) (pos : 0<M) :
    ∃ r : ℕ, B<r ∧ PowerMap n r ∧ r ≡ 1 [MOD M] := by
  let color (p : ℕ) : Fin M := ⟨p%M,Nat.mod_lt _ pos⟩
  have infinite : ∃ a : Fin M, ∀ T : ℕ,
      ∃ p, T<p ∧ p.Prime ∧ PowerMap n p ∧ color p=a := by
    by_contra! h
    choose b hb using h
    obtain ⟨p,hp,prime,pm⟩ := fresh pn large (Finset.univ.sup b)
    have le : b (color p) ≤ Finset.univ.sup b := Finset.le_sup (Finset.mem_univ _)
    exact hb (color p) p (by omega) prime pm rfl
  obtain ⟨a,seq⟩ := infinite
  obtain ⟨u,hu,pu,_,eu⟩ := seq M
  have co : u.Coprime M := pu.coprime_iff_not_dvd.mpr fun d => hu.not_ge (Nat.le_of_dvd pos d)
  have build (i : ℕ) : ∃ r : ℕ, B<r ∧ PowerMap n r ∧ r ≡ u^(i+1) [MOD M] := by
    induction i with
    | zero =>
      obtain ⟨r,h,_,pm,e⟩ := seq B
      exact ⟨r,h,pm,by rw [pow_one];exact congrArg Fin.val (e.trans eu.symm)⟩
    | succ i ih =>
      obtain ⟨r,h,pm,e⟩ := ih
      obtain ⟨p,hp,pr,map,f⟩ := seq r
      have cp := pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hp)
      refine ⟨r*p,lt_of_lt_of_le h (Nat.le_mul_of_pos_right _ pr.pos),join cp.symm pm map,?_⟩
      rw [pow_succ _ (i+1)]
      exact e.mul (show p ≡ u [MOD M] from congrArg Fin.val (f.trans eu.symm))
  obtain ⟨r,hr,pm,e⟩ := build (M.totient-1)
  rw [Nat.sub_add_cancel (Nat.totient_pos.mpr pos)] at e
  exact ⟨r,hr,pm,e.trans (Nat.ModEq.pow_totient co)⟩

abbrev Pair := ℤ × ℤ
def test (a : ℤ) (m : ℕ) (v : Pair) : Prop := v.1^3+v.2^3 ≡ a [ZMOD m]
def obs (v : Pair) (i : Bool) : ℤ := if i then v.1 else v.2

theorem compatible {a : ℤ} (h : BinaryLocal.Good a) : ∃ v, Godel.Model (test a) obs v := by
  apply Godel.coherent
  intro j
  obtain ⟨x,y,hxy⟩ := BinaryLocal.allModuli h j.factorial j.factorial_pos
  exact ⟨(x,y),fun m hm le => hxy.of_dvd (Int.ofNat_dvd.mpr (Nat.dvd_factorial hm le))⟩

/-- The selected coordinate can have either sign. Every integer pair
on its slice has a nonzero pair sum with the indicated sign. -/
def orientation (j : ℤ) := if j<0 then (1:ℤ) else -1
def width (j : ℤ) := max (-j) (j+1)

theorem quotient {k t j : ℤ} {r : ℕ} (map : PowerMap 3 r)
    (ht : 0≤t) (lt : t<r) (low : 0<k) (big : 4*k<(r:ℤ)^3)
    {x y z : ℤ} (hz : z=t+j*r) (far : k < |z|)
    (dv : (r:ℤ) ∣ k-z^3) (eq : x^3+y^3+z^3=k) :
    ∃ m : ℕ, 0<m ∧ (m:ℤ)^3≤4*width j^3 ∧ x+y=orientation j*m*r := by
  have far3 : k < |z|^3 := far.trans_le (le_self_pow₀ (by omega) (by decide))
  have neg : x+y<0 ↔ 0≤j := by
    have nonneg : 0 ≤ x^2-x*y+y^2 := by nlinarith [sq_nonneg (x-y)]
    have id : (x+y)*(x^2-x*y+y^2)=k-z^3 := by linear_combination eq
    by_cases h : 0≤j
    · have hp : 0≤z := hz ▸ (by positivity : 0≤t+j*r)
      rw [abs_of_nonneg hp] at far3
      exact iff_of_true (by by_contra! h'; have := mul_nonneg h' nonneg; omega) h
    · have hn : z≤0 := by
        have := mul_le_mul_of_nonneg_right (show j≤ -1 by omega) (by positivity : (0:ℤ)≤r)
        omega
      rw [abs_of_nonpos hn,neg_pow,show (-1:ℤ)^3= -1 by decide] at far3
      exact iff_of_false (fun h' => by have := mul_nonpos_of_nonpos_of_nonneg h'.le nonneg; omega) h
  have nz : k-z^3 ≠ 0 := by
    intro e
    rw [←abs_pow,show z^3=k by omega,abs_of_pos low] at far3
    omega
  have nonzero : x+y≠0 := by
    intro e
    have : x^3+y^3=0 := by rw [show x= -y by omega]; ring
    omega
  have bd : Bound 3 4 := bound (m:=1) (by decide) (fun u v => 3*(u-v)^2)
    (by intros;positivity) (by intros;ring)
  obtain ⟨q,hq⟩ := (size (show Odd 3 by decide) map bd
    (show x^3+y^3=k-z^3 by omega) nz dv).1
  have rp : (0:ℤ)<r := by omega
  have nq : q≠0 := by intro e;rw [e,mul_zero] at hq;omega
  refine ⟨q.natAbs,Int.natAbs_pos.mpr nq,?_,?_⟩
  · have w : |z|≤width j*r := by
      unfold width
      apply abs_le.mpr
      have l := mul_le_mul_of_nonneg_right (le_max_left (-j) (j+1)) rp.le
      have u := mul_le_mul_of_nonneg_right (le_max_right (-j) (j+1)) rp.le
      constructor <;> nlinarith
    have h := pow_le_pow_left₀ (abs_nonneg z) w 3
    rw [mul_pow] at h
    have b := bd x y
    rw [hq,abs_mul,abs_of_pos rp,mul_pow,show x^3+y^3=k-z^3 by omega] at b
    have a := abs_sub k (z^3)
    rw [abs_of_pos low,abs_pow] at a
    rw [Int.natCast_natAbs]
    by_contra! bad
    have h' := mul_le_mul_of_nonneg_left (show 4*width j^3+1≤|q|^3 by omega)
      (by positivity : (0:ℤ)≤(r:ℤ)^3)
    nlinarith
  · rw [Int.natCast_natAbs,hq]
    unfold orientation
    split
    · have hq' : 0≤q := by
        by_contra! h
        have := mul_neg_of_pos_of_neg rp h
        omega
      rw [abs_of_nonneg hq'];ring
    · have hq' : q≤0 := by
        by_contra! h
        have := mul_pos rp h
        omega
      rw [abs_of_nonpos hq'];ring

private theorem cube9 {x y : ℤ} (h : x ≡ y [ZMOD 9]) : x^3 ≡ y^3 [ZMOD 27] := by
  obtain ⟨q,hq⟩ := h.dvd
  exact Int.modEq_iff_dvd.mpr ⟨q*x^2+9*q^2*x+27*q^3,by rw [show y=x+9*q by omega];ring⟩

private theorem residue (x : ℤ) :
    ∃ a : ℤ, -1 ≤ a ∧ a≤1 ∧ x ≡ a [ZMOD 3] ∧ x^3 ≡ a [ZMOD 9] := by
  let a := (x+1)%3-1
  have ha : x ≡ a [ZMOD 3] := by unfold a Int.ModEq; omega
  obtain ⟨q,hq⟩ := ha.symm.dvd
  have e : a^3=a := by
    rcases (show a= -1 ∨ a=0 ∨ a=1 by unfold a;omega) with h|h|h <;> rw [h] <;> decide
  refine ⟨a,by unfold a;omega,by unfold a;omega,ha,Int.modEq_iff_dvd.mpr ?_⟩
  refine ⟨-(a^2*q+3*a*q^2+3*q^3),?_⟩
  rw [show x=a+3*q by omega]
  linear_combination -e

theorem necessary {x y z k : ℤ} (classK : k%9=3 ∨ k%9=6) (eq : x^3+y^3+z^3=k) :
    4*(k-z^3) ≡ (x+y)^3 [ZMOD 27] := by
  obtain ⟨a,al,ah,ha,ua⟩ := residue x
  obtain ⟨b,bl,bh,hb,ub⟩ := residue y
  obtain ⟨c,cl,ch,_,uc⟩ := residue z
  have h := (ua.add ub).add uc
  rw [eq] at h
  unfold Int.ModEq at h
  have e : a=b := by omega
  rw [e] at ha
  obtain ⟨q,hq⟩ := (hb.trans ha.symm).dvd
  refine Int.modEq_iff_dvd.mpr ⟨-(x+y)*q^2,?_⟩
  rw [←eq,show x=y+3*q by omega]
  ring

/-- Each extra small modulus tests the pair after fixing its sum.
This test is only called on a quotient surviving the first filter. -/
def rejects (q : ℕ) (k z d : ℤ) : Bool :=
  (List.range q).all fun x => decide (((x:ℤ)^3+(d-x)^3+z^3-k)%q ≠ 0)

theorem rejects_sound {q : ℕ} (pos : 0<q) {k base x y z u d : ℤ}
    (h : rejects q base u d) (hk : k ≡ base [ZMOD q]) (fz : z ≡ u [ZMOD q]) (fd : x+y ≡ d [ZMOD q]) :
    x^3+y^3+z^3≠k := by
  intro eq
  let i := (x%q).toNat
  have lo := Int.emod_nonneg x (by omega : (q:ℤ)≠0)
  have hi := Int.emod_lt_of_pos x (by omega : (q:ℤ)>0)
  have small : i<q := by unfold i;omega
  have xx : x ≡ i [ZMOD q] := by
    rw [show (i:ℤ)=x%q by unfold i;omega]
    exact (Int.mod_modEq _ _).symm
  have yy : y ≡ d-i [ZMOD q] := by simpa using fd.sub xx
  have comb := (((xx.pow 3).add (yy.pow 3)).add (fz.pow 3)).sub hk
  rw [eq,sub_self] at comb
  have bad := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr small))
  exact bad (by simpa [Int.ModEq] using comb.symm)

structure Shift where
  j : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

/-- A plan partitions the residue of the initial root. Its leaves
select a shift and provide the two pairs needed for local solubility. -/
inductive Plan where
  | use (w : Shift)
  | split (q : ℕ) (next : ℕ → Plan)

def node (l : List Plan) : Plan := .split l.length fun i =>
  l[i]?.getD (.use ⟨0,0,0,0,0⟩)

def verify (k M L a : ℤ) (w : Shift) : Bool :=
  let z := a+w.j
  let N := k-z^3
  let b := width w.j
  decide (L ∣ M ∧ 63 ∣ L ∧ ¬3 ∣ w.a ∧ ¬7 ∣ w.c ∧
    (N-w.a^3-w.b^3)%9=0 ∧ (N-w.c^3-w.d^3)%7=0) &&
  (List.range (2*b).toNat).all fun i =>
    let m : ℤ := i+1
    let d := orientation w.j*m
    decide (4*b^3<m^3) || decide ((d^3-4*N)%27≠0) ||
    ([7,13,5,2] : List ℕ).any fun q => decide ((q:ℤ) ∣ L) && rejects q k z d

def check (k M L a : ℤ) : Plan → Bool
  | .use w => verify k M L a w
  | .split q next => decide (0<q) &&
      (List.range q).all fun i => check k M (L*q) (a+L*i) (next i)

theorem select {k M L a t : ℤ} {plan : Plan} (h : check k M L a plan)
    (ht : t ≡ a [ZMOD L]) :
    ∃ b l w, t ≡ b [ZMOD l] ∧ verify k M l b w := by
  induction plan generalizing L a with
  | use w => exact ⟨a,L,w,ht,h⟩
  | split q next ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    obtain ⟨n,hn⟩ := ht.symm.dvd
    have pos : 0<(q:ℤ) := by exact_mod_cast h.1
    have lo := Int.emod_nonneg n pos.ne'
    have hi := Int.emod_lt_of_pos n pos
    let i := (n%q).toNat
    apply ih i (h.2 i (List.mem_range.mpr (by unfold i;omega)))
    have eq := Int.emod_add_mul_ediv n q
    apply Int.ModEq.symm
    refine Int.modEq_iff_dvd.mpr ⟨n/q,?_⟩
    rw [show (i:ℤ)=n%q by unfold i;omega]
    linear_combination hn - L*eq

def Separation (k z : ℤ) := (∃ v, Godel.Model (test (k-z^3)) obs v) ∧
  (∀ x y : ℤ, x^3+y^3+z^3≠k)

theorem verify_sound {k base a L M t : ℤ} {r : ℕ} (map : PowerMap 3 r)
    (cl : k%9=3 ∨ k%9=6) (low : 0<k) (big : 4*k<(r:ℤ)^3)
    (ht : 0≤t) (lt : t<r) (rt : t ≡ a [ZMOD L]) (one : (r:ℤ) ≡ 1 [ZMOD M])
    (same : k ≡ base [ZMOD 3*M])
    {w : Shift} (h : verify base M L a w) {z : ℤ} (hz : z=t+w.j*r) (far : k < |z|)
    (dv : (r:ℤ) ∣ k-z^3) : Separation k z := by
  unfold verify at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨lm,L63,ua,uc,e9,e7⟩,all⟩ := h
  have nine : 9 ∣ L := dvd_trans (by decide : (9:ℤ) ∣ 63) L63
  have seven : 7 ∣ L := dvd_trans (by decide : (7:ℤ) ∣ 63) L63
  have red := one.of_dvd lm
  have fz : z ≡ a+w.j [ZMOD L] := by
    rw [hz];simpa using rt.add (red.mul_left w.j)
  have kl := same.of_dvd (dvd_mul_of_dvd_right lm 3)
  have fN := kl.sub (fz.pow 3)
  constructor
  · apply compatible
    refine ⟨⟨w.a,w.b,?_,ua⟩,⟨w.c,w.d,?_,uc⟩⟩
    · exact Int.ModEq.trans (Int.modEq_iff_dvd.mpr (by omega)) (fN.of_dvd nine).symm
    · exact Int.ModEq.trans (Int.modEq_iff_dvd.mpr (by omega)) (fN.of_dvd seven).symm
  intro x y eq
  obtain ⟨m,mp,mb,sm⟩ := quotient map ht lt low big hz far dv eq
  have bound : (m:ℤ)≤2*width w.j := by
    by_contra! bad
    have le := pow_le_pow_left₀ (by unfold width;omega : 0≤2*width w.j) bad.le 3
    have pos : 0<width w.j^3 := pow_pos (by unfold width;omega) _
    nlinarith
  have hit := all (m-1) (List.mem_range.mpr (by omega))
  have fd : x+y ≡ orientation w.j*m [ZMOD L] := by
    rw [sm];simpa only [mul_one] using red.mul_left (orientation w.j*m)
  simp only [show ((m-1:ℕ):ℤ)+1=m by omega,Bool.or_eq_true,decide_eq_true_eq,
             List.any_eq_true,Bool.and_eq_true] at hit
  rcases hit with ((bad|bad)|⟨q,hq,dq,rej⟩)
  · omega
  · have c := (((cube9 (fd.of_dvd nine)).symm.trans (necessary cl eq).symm).trans
      (((same.of_dvd (show 27 ∣ 3*M from mul_dvd_mul_left 3 (dvd_trans nine lm))).sub
        (cube9 (fz.of_dvd nine))).mul_left 4))
    exact bad (Int.emod_eq_zero_of_dvd c.symm.dvd)
  · have pos : 0<q := by simp at hq;omega
    exact rejects_sound pos rej (kl.of_dvd dq) (fz.of_dvd dq) (fd.of_dvd dq) eq

def Unbounded (k : ℤ) := ∀ B : ℕ, ∃ z : ℤ, B < |z| ∧ Separation k z

def Progression (base : ℤ) (M : ℕ) :=
  ∀ k : ℕ, (k:ℤ) ≡ base [ZMOD 3*M] → Unbounded k

theorem unbounded {base : ℤ} {M : ℕ} (hm : 0<M) (dm : 3 ∣ M)
    (cl0 : base%9=3 ∨ base%9=6)
    (plan : Plan) (ok : check base M 1 0 plan) : Progression base M := by
  intro k same
  have reduced : (k:ℤ) ≡ base [ZMOD 9] := same.of_dvd
    (mul_dvd_mul_left 3 (by exact_mod_cast dm : (3:ℤ) ∣ M))
  unfold Int.ModEq at reduced
  have cl : (k:ℤ)%9=3 ∨ (k:ℤ)%9=6 := by omega
  have low : 0<k := by omega
  have nc (z : ℤ) : z^3≠k := by
    obtain ⟨a,al,ah,_,e⟩ := residue z
    unfold Int.ModEq at e
    omega
  intro B
  obtain ⟨r,hr,map,one⟩ := freshOne (n:=3) (by decide) (by decide) M
    (4*k+(k+B)^3) hm
  obtain ⟨v,hv⟩ := map.root k
  let t := v%r
  have bound : t<r := Nat.mod_lt _ (by omega)
  have th : (t:ℤ)^3 ≡ k [ZMOD r] := by
    rw [←Nat.cast_pow,Int.natCast_modEq_iff]
    exact ((Nat.mod_modEq v r).pow 3).trans hv
  obtain ⟨a,L,w,rt,hw⟩ := select (t:=t) ok (by simp [Int.ModEq])
  let z : ℤ := t+w.j*r
  have dv : (r:ℤ) ∣ (k:ℤ)-z^3 := by
    have same : z ≡ t [ZMOD r] := Int.modEq_iff_dvd.mpr ⟨-w.j,by unfold z;ring⟩
    exact ((same.pow 3).trans th).dvd
  have far : (k:ℤ)+B < |z| := by
    have nz : (k:ℤ)-z^3≠0 := sub_ne_zero.mpr (nc z).symm
    have le := Int.le_of_dvd (abs_pos.mpr nz) (by simpa using dv : (r:ℤ) ∣ |(k:ℤ)-z^3|)
    have hi := abs_sub (k:ℤ) (z^3)
    rw [abs_of_nonneg (by positivity : 0≤(k:ℤ)),abs_pow] at hi
    by_contra! h
    have w := pow_le_pow_left₀ (abs_nonneg z) h 3
    have b : 4*(k:ℤ)+((k:ℤ)+B)^3<r := by exact_mod_cast hr
    omega
  have big : 4*(k:ℤ)<(r:ℤ)^3 := by
    exact_mod_cast (show 4*k<r^3 from lt_of_lt_of_le (by omega) (Nat.le_self_pow (by decide) r))
  have ro : (r:ℤ) ≡ 1 [ZMOD M] := by exact_mod_cast Int.natCast_modEq_iff.mpr one
  exact ⟨z,by omega,verify_sound map cl (by omega) big (by positivity) (by omega)
    rt ro same hw rfl (by omega) dv⟩

end Adynatos.Offset
