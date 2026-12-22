import PureLift
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Int.Basic

namespace Adynatos.Pure
set_option maxHeartbeats 1500000

def val (x : T ℤ) (t : ℝ) : ℝ := x.a+t*x.b+t^2*x.c

variable {d m : ℤ} {t : ℝ}

lemma valMul (ht : t^3 = d) (x y : T ℤ) :
    val (mul d x y) t = val x t * val y t := by
  simp only [val,mul]
  push_cast
  rw [← ht]; ring

def Stable (d : ℤ) (u : T ℤ) (P : T ℤ → Prop) : Prop :=
  ∀ y, P y → P (mul d y u)

variable {P : T ℤ → Prop}

private lemma unitStep {u : T ℤ} (un : N d u = 1) (b : Stable d u P)
    (ht : t^3 = d) (x : T ℤ) (hx : N d x = m) (hc : P x) (n : ℕ) :
    ∃ y, N d y = m ∧ P y ∧ val y t = val x t * val u t ^ n := by
  induction n with
  | zero => exact ⟨x,hx,hc,by simp⟩
  | succ n ih =>
    obtain ⟨y,hy,cy,v⟩ := ih
    refine ⟨mul d y u,by rw [mulNorm,hy,un,mul_one],?_,?_⟩
    · exact b y cy
    · rw [valMul ht,v,pow_succ,mul_assoc]

private lemma unitOrbit {u : T ℤ} (un : N d u = 1) (b : Stable d u P) (c : Stable d (adj d u) P)
    (ht : t^3 = d) (x : T ℤ) (hx : N d x = m) (hc : P x) (n : ℤ) :
    ∃ y, N d y = m ∧ P y ∧ val y t = val x t * val u t ^ n := by
  cases n with
  | ofNat n => simpa using unitStep un b ht x hx hc n
  | negSucc n =>
    have inv : val (adj d u) t = (val u t)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← valMul ht,mulAdj,un]
      simp [val,emb]
    have hn : N d (adj d u) = 1 := by rw [normAdj,un,one_pow]
    rw [Int.negSucc_eq,← Nat.cast_succ,zpow_neg,zpow_natCast,← inv_pow,← inv]
    exact unitStep hn c ht x hx hc (n+1)

private noncomputable def Q (x : T ℤ) (t : ℝ) : ℝ :=
  ((x.a-t*x.b)^2+(t*x.b-t^2*x.c)^2+(t^2*x.c-x.a)^2)/2

private lemma qnonneg (x : T ℤ) (t : ℝ) : 0 ≤ Q x t := by unfold Q; positivity
private lemma normReal (ht : t^3 = d) (x : T ℤ) :
    val x t * Q x t = N d x := by
  unfold val Q N
  push_cast
  rw [← ht]
  ring

/-- Take one representative of an unbounded unit orbit. -/
theorem balanced {u : T ℤ} (un : N d u = 1) (b : Stable d u P) (c : Stable d (adj d u) P)
    (ht : t^3 = d) (gt : 1 < val u t) {k l : ℕ} (hk : 0 < k)
    (hu : val u t ≤ (k:ℝ)*l) (hm : 0 < m)
    (x : T ℤ) (hx : N d x = m) (hc : P x) :
    ∃ y, N d y = m ∧ P y ∧
        3*((y.a:ℝ)^2 + (t*y.b)^2 + (t^2*y.c)^2) < (l:ℝ)^2+2*k*m := by
  have pos : 0 < val x t := pos_of_mul_pos_left
    (by rw [normReal ht,hx]; exact_mod_cast hm : 0 < val x t * Q x t) (qnonneg _ _)
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have up : 0 < val u t := by linarith
  obtain ⟨n,a,h⟩ := exists_mem_Ico_zpow (mul_pos kp pos) gt
  obtain ⟨y,hy,cy,e⟩ := unitOrbit un b c ht x hx hc (-n)
  rw [zpow_neg,← div_eq_mul_inv] at e
  rw [zpow_add₀ up.ne',zpow_one] at h
  have lo : 1 ≤ (k:ℝ)*val y t := by
    rw [e,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact a
  have hi : val y t < (l:ℝ) := by
    apply lt_of_mul_lt_mul_left _ kp.le
    rw [e,← mul_div_assoc,div_lt_iff₀ (by positivity),mul_comm ((k:ℝ)*l)]
    exact h.trans_le (mul_le_mul_of_nonneg_left hu (by positivity))
  have v0 : 0 < val y t := by rw [e];positivity
  have hq : Q y t ≤ (k:ℝ)*m := by
    have e' := normReal ht y
    rw [hy] at e'
    calc
      _ = 1 * Q y t := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right lo (qnonneg _ _)
      _ = _ := by rw [mul_assoc,e']
  refine ⟨y,hy,cy,?_⟩
  have sq : (val y t)^2 < (l:ℝ)^2 := by nlinarith
  unfold val at sq
  unfold Q at hq
  linarith only [sq,hq]

end Adynatos.Pure

namespace Adynatos.Pure
set_option maxHeartbeats 2400000

private lemma within {x : ℤ} {n : ℕ} {t H r s : ℝ} (pos : 0 ≤ r) (ps : 0 < s) (lo : r ≤ s*t)
    (bound : H*s^2 ≤ 3*(r*(n+1))^2) (small : 3*(t*x)^2 < H) :
    ∃ i : Fin (2*n+1), (i.val:ℤ)-n = x := by
  have p : 0 ≤ t := nonneg_of_mul_nonneg_right (pos.trans lo) ps
  have h : |(x:ℝ)| < (n:ℝ)+1 := by
    by_contra! h
    have e := mul_le_mul lo h (by positivity) (by positivity)
    have f := pow_le_pow_left₀ (by positivity) e 2
    rw [mul_pow, mul_pow, sq_abs] at f
    have bad := mul_lt_mul_of_pos_right small (sq_pos_of_pos ps)
    nlinarith only [bad,bound,f]
  have hx : |x| < (n:ℤ)+1 := by exact_mod_cast h
  rw [abs_lt] at hx
  exact ⟨⟨(x+n).toNat,by omega⟩,by simp;omega⟩

/-- Exclude a complete norm residue class using a checked unit and a finite box. -/
theorem excludeOrbit {P : T ℤ → Prop} {step : ℕ} {d m : ℤ} {u : T ℤ} {r s k l a b c : ℕ}
    (hd : 0 < d) (hm : 0 < m) (un : N d u = 1) (ub : Stable d u P) (uc : Stable d (adj d u) P)
    (align : ∀ y, P y → (step:ℤ) ∣ y.c) (sp : 0 < step)
    (pos : 1 < u.a ∧ 0 ≤ u.b ∧ 0 ≤ u.c)
    (lo : (r:ℤ)^3 ≤ 1000*d) (hi : d ≤ (s:ℤ)^3) (hk : 0 < k)
    (hu : u.a+s*u.b+(s:ℤ)^2*u.c ≤ (k:ℤ)*l)
    (ha : (l:ℤ)^2+2*k*m ≤ 3*((a:ℤ)+1)^2)
    (hb : ((l:ℤ)^2+2*k*m)*10^2 ≤ 3*((r:ℤ)*(b+1))^2)
    (hc : ((l:ℤ)^2+2*k*m)*100^2 ≤ 3*((step:ℤ)*(r:ℤ)^2*(c+1))^2)
    (box : ∀ i : Fin (2*a+1), ∀ j : Fin (2*b+1), ∀ h : Fin (2*c+1),
      N d ⟨(i.val:ℤ)-a,(j.val:ℤ)-b,step*((h.val:ℤ)-c)⟩ = m → ¬P ⟨(i.val:ℤ)-a,(j.val:ℤ)-b,step*((h.val:ℤ)-c)⟩)
    (x : T ℤ) (hx : N d x = m) (cx : P x) : False := by
  let t := (d:ℝ) ^ ((↑(3:ℕ) : ℝ)⁻¹)
  have ht : t^3 = d := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have pt : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have lt : (r:ℝ) ≤ 10*t := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [mul_pow,ht]
    norm_num
    exact_mod_cast lo
  have st : t ≤ s := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [ht]
    exact_mod_cast hi
  obtain ⟨pa,pb,pc⟩ := pos
  have gt : 1 < val u t := by
    unfold val
    have h : (1:ℝ) < u.a := by exact_mod_cast pa
    exact lt_of_lt_of_le h (by
      apply le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ t*u.b))
      exact le_add_of_nonneg_right (by positivity))
  have top : val u t ≤ (k:ℝ)*l := by
    apply le_trans _ (show (u.a:ℝ)+s*u.b+(s:ℝ)^2*u.c ≤ (k:ℝ)*l by exact_mod_cast hu)
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right st (by positivity)))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pt st 2) (by positivity))
  obtain ⟨y,hy,cy,bnd⟩ := balanced un ub uc ht gt hk top hm x hx cx
  obtain ⟨z,hz⟩ := align y cy
  rw [hz,Int.cast_mul,Int.cast_natCast] at bnd
  let H := (l:ℝ)^2+2*k*m
  obtain ⟨i,ei⟩ := within (x:=y.a) (n:=a) (H:=H) (s:=1) (t:=1) (r:=1)
    (by norm_num) (by norm_num) (by norm_num)
    (by simp [H];exact_mod_cast ha)
    (by unfold H; nlinarith only [bnd,sq_nonneg (t*y.b),sq_nonneg (t^2*(step*z))])
  obtain ⟨j,ej⟩ := within (x:=y.b) (n:=b) (H:=H) (by positivity : 0 ≤ (r:ℝ))
    (by norm_num) lt (by unfold H;exact_mod_cast hb)
    (by unfold H; nlinarith only [bnd,sq_nonneg (y.a:ℝ),sq_nonneg (t^2*(step*z))])
  obtain ⟨h,eh⟩ := within (x:=z) (n:=c) (H:=H) (s:=100) (t:=step*t^2)
    (by positivity : 0 ≤ step*(r:ℝ)^2) (by norm_num)
    (by nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lt 2) (Nat.cast_nonneg (α:=ℝ) step)]) (by unfold H;exact_mod_cast hc)
    (by unfold H;nlinarith only [bnd,sq_nonneg (y.a:ℝ),sq_nonneg (t*y.b)])
  have bad := box i j h
  rw [ei,ej,eh,← hz] at bad
  exact bad hy cy
private lemma stableThird {u : T ℤ} {d : ℤ} (b : 3 ∣ u.b) (c : 3 ∣ u.c) :
    Stable d u (fun x => 3 ∣ x.c) := by
  intro y cy
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right c y.a) (dvd_mul_of_dvd_right b y.b))
        (dvd_mul_of_dvd_left cy u.a)

theorem exclude {d m : ℤ} {u : T ℤ} {r s k l a b c : ℕ}
    (hd : 0 < d) (hm : 0 < m) (un : N d u = 1) (ub : 3 ∣ u.b) (uc : 3 ∣ u.c)
    (pos : 1 < u.a ∧ 0 ≤ u.b ∧ 0 ≤ u.c)
    (lo : (r:ℤ)^3 ≤ 1000*d) (hi : d ≤ (s:ℤ)^3) (hk : 0 < k)
    (hu : u.a+s*u.b+(s:ℤ)^2*u.c ≤ (k:ℤ)*l)
    (ha : (l:ℤ)^2+2*k*m ≤ 3*((a:ℤ)+1)^2)
    (hb : ((l:ℤ)^2+2*k*m)*10^2 ≤ 3*((r:ℤ)*(b+1))^2)
    (hc : ((l:ℤ)^2+2*k*m)*100^2 ≤ 3*(3*(r:ℤ)^2*(c+1))^2)
    (box : ∀ i : Fin (2*a+1), ∀ j : Fin (2*b+1), ∀ h : Fin (2*c+1),
      N d ⟨(i.val:ℤ)-a,(j.val:ℤ)-b,3*((h.val:ℤ)-c)⟩ ≠ m)
    (x : T ℤ) (hx : N d x = m) (cx : 3 ∣ x.c) : False := by
  have nb : 3 ∣ (adj d u).b :=
    dvd_sub (dvd_mul_of_dvd_right (dvd_pow uc (by decide : 2 ≠ 0)) d) (dvd_mul_of_dvd_right ub u.a)
  have nc : 3 ∣ (adj d u).c := dvd_sub (dvd_pow ub (by decide : 2 ≠ 0)) (dvd_mul_of_dvd_right uc u.a)
  exact excludeOrbit (step:=3) (a:=a) (b:=b) (c:=c) hd hm un (stableThird ub uc)
    (stableThird nb nc) (fun _ q => q) (by decide) pos lo hi hk hu ha hb hc
    (fun i j h e _ => box i j h e) x hx cx
end Adynatos.Pure

namespace Adynatos.Pure
set_option maxHeartbeats 1600000

def covered (d : ℤ) (n : ℕ) (rows : List (ℕ × ℕ × T ℤ)) : Bool :=
  decide (∀ p : Fin (n+1), ∀ r : Fin (n+1), p.val.Prime → r.val < p.val →
    (p.val:ℤ) ∣ (r.val:ℤ)^3-d →
    rows.any (fun (q,t,w) => decide (q = p.val ∧ t = r.val ∧ N d w = p.val ∧
      (p.val:ℤ) ∣ ev w r.val)) = true)

theorem table {d : ℤ} {n : ℕ} (rows : List (ℕ × ℕ × T ℤ))
    (ok : covered d n rows = true) : Covers d n := by
  intro p hp le t h
  have : NeZero p := ⟨hp.ne_zero⟩
  have lt := ZMod.val_lt t
  have dv : (p:ℤ) ∣ (t.val:ℤ)^3-d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val,h,sub_self]
  unfold covered at ok
  have f := of_decide_eq_true ok ⟨p,by omega⟩ ⟨t.val,by omega⟩ hp lt dv
  obtain ⟨⟨q,r,w⟩,_,e⟩ := List.any_eq_true.mp f
  obtain ⟨_,_,a,b⟩ := of_decide_eq_true e
  refine ⟨w,a,?_⟩
  change (p:ℤ) ∣ ev w (t.val:ℤ) at b
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at b
  unfold ev at b
  push_cast at b
  rw [ZMod.natCast_zmod_val] at b
  exact b

private lemma primitive {d m X Y Z : ℤ} (hd : 3 ∣ d) (lo : ¬ 27 ∣ d)
    (e : X^3+d*Y^3 = m*Z^3) (cop : IsCoprime Y Z) : ¬ 3 ∣ Z := by
  intro z
  have pr : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)
  have x : 3 ∣ X := by
    apply pr.dvd_of_dvd_pow (n:=3)
    rw [show X^3 = m*Z^3 - d*Y^3 by linear_combination e]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow z (by decide : 3 ≠ 0)) _) (dvd_mul_of_dvd_left hd _)
  have c := (show IsCoprime (3:ℤ) Y from cop.symm.of_isCoprime_of_dvd_left z)
  have dv : (3:ℤ)^3 ∣ d*Y^3 := by
    rw [show d*Y^3 = m*Z^3-X^3 by linear_combination e]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd z 3) _) (pow_dvd_pow_of_dvd x 3)
  exact lo (c.pow_left.pow_right.dvd_of_dvd_mul_right dv)

theorem diagonal {d p : ℕ} {m : ℤ}
    (hd : 0 < d) (three : (3:ℤ) ∣ d) (lo : ¬ (27:ℤ) ∣ d)
    (hp : p.Prime) (nr : ∀ t : ZMod p, t^3 ≠ (d:ZMod p))
    (tab : Covers (d:ℤ) (6*d))
    (reject : ∀ C, N (d:ℤ) C = m → 3 ∣ C.c → False)
    (X Y Z : ℤ) (e : X^3+(d:ℤ)*Y^3 = m*Z^3) : Z = 0 := by
  by_contra nz
  by_cases cop : IsCoprime Y Z
  · have no := primitive three lo e cop
    let A : T ℤ := ⟨X,Y,0⟩
    have hn : N (d:ℤ) A = m*Z^3 := by simpa [N,A] using e
    obtain ⟨B,C,_,n,h⟩ := lift hd hp nr tab nz hn rfl cop
    apply reject C n
    have pr : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)
    apply (show IsCoprime (3:ℤ) (Z^3) from (pr.coprime_iff_not_dvd.mpr no).pow_right).dvd_of_dvd_mul_left
    have hc := congrArg T.c h
    simp only [A,cb,mul,sc] at hc
    exact ⟨X*(B.a^2*B.c+B.a*B.b^2+d*B.b*B.c^2)+
      Y*(B.a^2*B.b+d*B.a*B.c^2+d*B.b^2*B.c),by linear_combination -hc⟩
  · rw [Int.isCoprime_iff_nat_coprime] at cop
    obtain ⟨q,hq,y,z⟩ := Nat.Prime.not_coprime_iff_dvd.mp cop
    obtain ⟨b,rfl⟩ := Int.natCast_dvd.mpr y
    obtain ⟨c,hc⟩ := Int.natCast_dvd.mpr z
    rw [hc] at e nz
    have prime := Nat.prime_iff_prime_int.mp hq
    have dv : (q:ℤ) ∣ X := by
      apply prime.dvd_of_dvd_pow (n:=3)
      exact ⟨(q:ℤ)^2*(m*c^3-d*b^3),by linear_combination e⟩
    obtain ⟨a,rfl⟩ := dv
    have step : a^3+(d:ℤ)*b^3 = m*c^3 := by
      apply mul_left_cancel₀ (pow_ne_zero 3 prime.ne_zero)
      linear_combination e
    have decrease : c.natAbs < Z.natAbs := by
      rw [hc,Int.natAbs_mul,Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr (right_ne_zero_of_mul nz)) hq.one_lt
    exact right_ne_zero_of_mul nz (diagonal hd three lo hp nr tab reject a b c step)
termination_by Z.natAbs
decreasing_by exact decrease

section Character
variable {h : ℤ} {f : T ℤ → ZMod 3}
theorem stableCharacter (prod : ∀ a b, IsCoprime (N d (mul d a b)) h →
    f (mul d a b) = f a + f b) {u : T ℤ} (un : N d u = 1) (zero : f u = 0) :
    Stable d u (fun x => N d x = 1 ∧ f x ≠ 0) := by
  rintro x ⟨hx,nz⟩
  have n : N d (mul d x u) = 1 := by rw [mulNorm,hx,un,one_mul]
  refine ⟨n,?_⟩
  rw [prod x u (by rw [n]; exact isCoprime_one_left),zero,add_zero]
  exact nz

theorem unitFromPositive (prod : ∀ a b, IsCoprime (N d (mul d a b)) h →
    f (mul d a b) = f a + f b) (test : ∀ a, N d a = 1 → f a = 0)
    (x : T ℤ) (hx : (N d x).natAbs = 1) : f x = 0 := by
  have sq : N d (mul d x x) = 1 := by
    rw [mulNorm]
    rcases (show N d x = 1 ∨ N d x = -1 by omega) with e|e <;> rw [e] <;> decide
  have z := test _ sq
  rw [prod _ _ (by rw [sq]; exact isCoprime_one_left)] at z
  exact (show ∀ a : ZMod 3, a+a=0 → a=0 by decide) _ z

end Character
end Adynatos.Pure
