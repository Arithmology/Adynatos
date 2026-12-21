import NearSquare
import LiftDigits
import ForcedPrimes

namespace SignedCubes.SquareFamilies
open Adynatos Adynatos.Forced
set_option maxHeartbeats 4800000

def C (k t : ℤ) := t^6+20*k*t^3-8*k^2

/-- The extra square makes a norm. Its exceptional primes divide a fixed
    constant, so a single coprimality test covers the whole progression. -/
theorem primes {k t s z : ℤ} (rel : 4*(t^3+k)*(z+2*t)=3*s^2+9*t^4)
    (cop : (z^3+k).natAbs.Coprime (6*C k t).natAbs)
    (p : ℕ) (hp : p.Prime) (dv : (p:ℤ) ∣ z^3+k) : p ≡ 1 [MOD 3] := by
  by_contra diff
  have map : PowerMap 3 p := by
    by_cases small : p=2
    · subst p
      exact primeMap (e:=1) (s:=2) (by decide) (by decide)
    exact primePowerMap hp (lt_of_le_of_ne hp.two_le (Ne.symm small))
      (Nat.prime_three.coprime_iff_not_dvd.mpr fun h =>
        diff ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr h).symm)
  have no (h : (p:ℤ) ∣ 6*C k t) : False :=
    hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp dv) (Int.natCast_dvd.mp h))
  let F := 2*z^2+2*t*z-t^2
  have norm : (p:ℤ) ∣ F^2+3*s^2 := by
    have e : F^2+3*s^2=4*(z+2*t)*(z^3+k) := by
      unfold F
      linear_combination -rel
    rw [e]
    exact dvd_mul_of_dvd_right dv _
  have aux : (-(2*s))^3 ≡ (F+s)^3 [ZMOD p] := by
    rw [Int.modEq_iff_dvd,show (F+s)^3-(-(2*s))^3=(F+3*s)*(F^2+3*s^2) by ring]
    exact dvd_mul_of_dvd_right norm _
  have dl : (p:ℤ) ∣ F+3*s := by
    convert (map.cancel _ _ aux).dvd using 1
    ring
  have part : (p:ℤ) ∣ 12*s^2 := by
    have h := Int.dvd_sub norm (dvd_mul_of_dvd_left dl (F-3*s))
    rwa [show F^2+3*s^2-(F+3*s)*(F-3*s)=12*s^2 by ring] at h
  have ds : (p:ℤ) ∣ s := by
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_pow] at part
    rcases hp.dvd_mul.mp part with bad|good
    · have h : p∣(6:ℤ).natAbs^2 := dvd_trans bad (by decide)
      exact (no (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow h)) _)).elim
    exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow good)
  let A := 4*(t^3+k)*z
  let R := t^4-8*k*t
  have div : (p:ℤ) ∣ A-R := by
    have e : A-R=3*s^2 := by unfold A R; linear_combination rel
    rw [e]
    exact dvd_mul_of_dvd_right (dvd_trans ds (dvd_pow_self _ (by decide : (2:ℕ)≠0))) _
  have key : C k t ^2=(4*(t^3+k))^3*(z^3+k)-(A-R)*(A^2+A*R+R^2) := by
    unfold A R C
    ring
  have pc : (p:ℤ) ∣ C k t ^2 := by
    rw [key]
    exact Int.dvd_sub (dvd_mul_of_dvd_right dv _) (dvd_mul_of_dvd_left div _)
  rw [Int.natCast_dvd,Int.natAbs_pow] at pc
  exact no (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow pc)) _)

def coord (d G z s i : ℤ) := z+3*G*i*(2*s+4*d*G*i)

theorem progression (d G z s k i j : ℤ) (di : d∣i) (dj : d∣j) :
    ∃ h : ℤ, (coord d G z s j)^3+k-((coord d G z s i)^3+k) =
      (j-i)*(18*G*s*z^2+d*h) := by
  let u := coord d G z s j
  let v := coord d G z s i
  have step : u-v=(j-i)*(6*G*s+12*d*G^2*(i+j)) := by unfold u v coord; ring
  have left : u ≡ z [ZMOD d] := by
    symm
    rw [Int.modEq_iff_dvd]
    unfold u coord
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dj _) _
  have right : v ≡ z [ZMOD d] := by
    symm
    rw [Int.modEq_iff_dvd]
    unfold v coord
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right di _) _
  have lin : (6*G*s+12*d*G^2*(i+j)) ≡ 6*G*s [ZMOD d] := by
    symm
    rw [Int.modEq_iff_dvd,add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have r := lin.mul (((left.pow 2).add (left.mul right)).add (right.pow 2))
  rw [show 6*G*s*(z^2+z*z+z^2)=18*G*s*z^2 by ring] at r
  obtain ⟨h,hh⟩ := r.symm.dvd
  refine ⟨h,?_⟩
  change u^3+k-(v^3+k)=_
  rw [←hh,add_sub_cancel]
  linear_combination (u^2+u*v+v^2)*step

theorem transfer {a a' b : ℤ} (cop : a.natAbs.Coprime b.natAbs)
    (diff : a ≡ a' [ZMOD b]) : a'.natAbs.Coprime b.natAbs := by
  apply Nat.coprime_of_dvd'
  intro p hp da db
  have c := Int.ModEq.of_dvd (Int.natCast_dvd.mpr db) diff
  have dv := Int.natCast_dvd.mp (c.dvd_iff.mpr (Int.natCast_dvd.mpr da))
  exact cop.gcd_eq_one ▸ Nat.dvd_gcd dv db

/-- D=d*v². Using d instead of D in the height condition can lower
    the threshold by v⁶, without assuming that d is squarefree. -/
def Passes (k D z : ℤ) := ∀ d v t : ℤ, D=d*v^2 → 4≤t →
    4*|4^2*d^3*(4*k-D^3)|<3*t^2 → 3*t≤4*(4*d*z-3*t^2)^2

def Reduced (k : ℤ) := ∀ D z w : ℤ, D*(D^2+3*w^2)=4*(z^3+k) → D≠0 → Passes k D z

theorem reduced {k : ℤ} (test : (List.range 9).all (fun i => decide ((i:ℤ)^3%9≠4*k%9))=true) :
    Reduced k := by
  intro D z w eq nz d v t form ht height
  have row := List.all_eq_true.mp test (D%9).toNat (List.mem_range.mpr (by omega))
  have ne : 4*k-D^3≠0 := by
    intro bad
    apply of_decide_eq_true row
    rw [Int.toNat_of_nonneg (by omega),show 4*k=D^3 by omega]
    exact (Int.mod_modEq D 9).pow 3
  have hd : d≠0 := fun h => nz (by rw [form,h,zero_mul])
  have e : d*(v^6*d^2+3*(v*w)^2)=4*(z^3+k) := by
    rw [←eq,form]
    ring
  have cube : v^6*d^3=D^3 := by rw [form]; ring
  refine divisorGap (by decide : (0:ℤ)<3) ?_ e t ht ?_
  · rw [cube]
    exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 3 hd)) ne
  · rwa [cube]

/-- When the third coordinate is comparable to the divisor, none of the
    square reductions can violate the necessary inequality. -/
theorem blind {k D z : ℤ} (p : 1<D) (large : 8*|k|<D) (bound : z≤D^3) :
    Passes k D z := by
  intro d v t form ht height
  have pd : 0<d := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg v)
    omega
  have D3 : D≤D^3 := by
    simpa using pow_le_pow_right₀ p.le (by decide : 1≤(3:ℕ))
  have d3 : d≤d^3 := by
    simpa using pow_le_pow_right₀ (show 1≤d by omega) (by decide : 1≤(3:ℕ))
  have cap : 4*d*z≤2*|4^2*d^3*(4*k-D^3)| := by
    have h : 0≤D^3 := by omega
    have j : D^3≤2*(D^3-4*k) := by have := le_abs_self k; omega
    nlinarith only [mul_le_mul_of_nonneg_left bound pd.le,mul_le_mul_of_nonneg_right d3 h,
      mul_le_mul_of_nonneg_left j (show 0≤d^3 by positivity),neg_le_abs (4^2*d^3*(4*k-D^3)),
      mul_nonneg (show 0≤d^3 by positivity) h]
  have low : t≤3*t^2-4*d*z := by nlinarith only [ht,height,cap]
  nlinarith only [ht,low,pow_le_pow_left₀ (show 0≤t by omega) low 2]

def size (d G z s : ℤ) := z+3*G*(d+1)*(2*s+4*d*G*(d+1))

theorem limits {d G z s i D : ℤ} (hd : 1<d) (pg : 0<G) (ps : 0<s) (pz : 0<z)
    (dp : 1<D) (lower : D ≤ i) :
    D^2≤coord d G z s i ∧ (i≤D+D*d → size d G z s<D → coord d G z s i≤D^3) := by
  have pd : 0<d := by omega
  have pi : 0 < i := by omega
  have pos : 0<D := by omega
  unfold coord
  constructor
  · have l : D ≤ 3*G*i := by nlinarith only [lower,pi,mul_le_mul_of_nonneg_right (show 1≤G by omega) pi.le]
    have r : D ≤ 2*s+4*d*G*i := by
      have u : 1≤4*d*G := by nlinarith only [mul_pos pd pg]
      nlinarith only [mul_le_mul_of_nonneg_right u pi.le,lower,ps]
    nlinarith only [pz,mul_le_mul l r pos.le (by positivity)]
  intro upper cap
  have lim : i≤(d+1)*D := by linarith only [upper]
  have l := mul_le_mul_of_nonneg_left lim (show 0≤3*G by positivity)
  have r : 2*s+4*d*G*i≤(2*s+4*d*G*(d+1))*D := by
    nlinarith only [mul_le_mul_of_nonneg_left lim (show 0≤4*d*G by positivity),
      mul_le_mul_of_nonneg_left dp.le ps.le]
  have h := mul_le_mul l r (by positivity) (by positivity)
  have g := mul_le_mul_of_nonneg_right cap.le (sq_nonneg D)
  unfold size at g
  nlinarith only [g,h,mul_le_mul_of_nonneg_left (show 1≤D^2 by nlinarith only [dp]) pz.le]


theorem necessary {k : ℤ} (rule : Reduced k) (x y z : ℤ)
    (eq : x^3+y^3+z^3=k) (ne : x+y≠0) : Passes k (x+y) (-z) :=
  rule (x+y) (-z) (x-y) (by linear_combination 4*eq) ne

/-- Exclude the whole parameter range, including indices not selected by lifting. -/
def Excludes (k d r base : ℤ) := ∀ v J Z Q w : ℤ, 4*(d*v^2)≤J →
  4*d*Z=3*(base+d*J)^2+r → Z^3+k=(d*v^2)*Q → 4*Q-(d*v^2)^2≠3*w^2

theorem exclude {k d r base : ℤ}
    (gap : ∀ a b c : ℤ, 0≤a → 0≤b →
      3*c^2=(3*(base+d*(a+4*d*b))^2+r)^3+16*d^3*(4*k-(d*b)^3) → False) :
    Excludes k d r base := by
  intro v J Z Q w bound law fac square
  apply gap (J-4*(d*v^2)) (v^2) (4*d^2*v*w) (by omega) (sq_nonneg _)
  rw [show J-4*(d*v^2)+4*d*v^2=J by ring,←law]
  linear_combination -64*d^3*fac - 16*d^3*(d*v^2)*square

/-- All sizes can exceed B at once. Both families pass the same congruences.
    Only one passes the earlier restriction. Neither gives an exact square. -/
def FamiliesAt (k M w : ℤ) := ∀ outside : Bool,
  ∀ B : ℕ, ∃ d z q : ℤ, B<d ∧ B<z ∧ B<q ∧ 1<d ∧ d^2<q ∧
    z^3+k=d*q ∧ d.natAbs.Coprime q.natAbs ∧
    (∀ p : ℕ, p.Prime → (p:ℤ) ∣ d*q → p ≡ 1 [MOD 3]) ∧
    (∀ p : ℕ, p.Prime → (p:ℤ) ∣ d → (p:ℤ) ∣ q-3) ∧
    (4*q-d^2 ≡ 3*w^2 [ZMOD 3*M]) ∧
    (if outside then Passes k d z else ¬ Passes k d z) ∧ ∀ y : ℤ, 4*q-d^2≠3*y^2

def Families (k M : ℤ) := ∃ w, FamiliesAt k M w

theorem grow {k M d G t s z q w inv mu base h : ℤ}
    (blocked : Excludes k d (4*d*z-3*s^2) base) (start : s=base+d*h) (ph : 0≤h)
    (pm : 0<M) (hd : 1<d) (pg : 0<G) (ps : 0<s) (pz : 0<z)
    (id : d=t^3+k) (rel : 4*d*(z+2*t)=3*s^2+9*t^4)
    (origin : z^3+k=d*q) (safe : (z^3+k).natAbs.Coprime (6*C k t).natAbs)
    (step : 6*C k t ∣ G) (period : 3*M ∣ G)
    (cop : d.natAbs.Coprime (3*M).natAbs)
    (unit : d∣1-18*G*s*z^2*inv) (cancel : d*mu ≡ 1 [ZMOD 3*M])
    (localSq : 4*q-d^2 ≡ 3*w^2 [ZMOD 3*M]) : FamiliesAt k M w := by
  intro outside B
  have pd : 0<d := by omega
  have mpos : 0<3*M := by omega
  let W := size d G z s
  let L := B+W.natAbs+8*k.natAbs
  obtain ⟨n,large,mod⟩ := largePower (by omega : 1<d.natAbs) cop
    (by omega : 0<(3*M).natAbs) L
  rw [Int.natAbs_of_nonneg pd.le,Int.natAbs_of_nonneg mpos.le] at mod
  let v := d^n
  let D := d*v^2
  have pv : 0<v := by unfold v; positivity
  have high : (B:ℤ)+W.natAbs+8*k.natAbs<v := by
    have h := (show (L:ℤ)<(d.natAbs:ℤ)^n by exact_mod_cast large)
    rw [Int.natAbs_of_nonneg pd.le] at h
    simpa [L] using h
  rw [Int.natCast_natAbs k] at high
  have gt : v<D := by
    unfold D
    nlinarith only [mul_le_mul_of_nonneg_right (show 2≤d by omega) (sq_nonneg v),
      mul_nonneg (show 0≤v-1 by omega) pv.le,pv]
  have dp : 1<D := by omega
  have hdv : D=d^(2*n+1) := by unfold D v; rw [pow_succ' d (2*n),Nat.mul_comm 2 n,pow_mul]
  have dD : d∣D := dvd_mul_right _ _
  let r := 4*d*z-3*s^2
  let T := 4*|4^2*D^3*(4*k-D^3)|
  let R := 4*(v^2*r)^2
  let F := fun i => (coord d G z s i)^3+k
  have zero : d∣F 0 := by simpa [F,coord] using (show d∣z^3+k from ⟨_,origin⟩)
  let H := if outside then D else 5+T+R+D^3+|k|
  obtain ⟨i,hi,cap,_,a,he⟩ := liftDigits hd unit zero (progression d G z s k)
    (3*D) (dvd_mul_of_dvd_right dD _) (2*n+1) H
  rw [pow_succ d (2*n+1),←hdv] at he
  let S := s+4*d*G*i
  let Z := coord d G z s i
  let Q := 3+d*a
  have fac : Z^3+k=D*Q := by
    change Z^3+k-3*D=D*d*a at he
    unfold Q
    linear_combination he
  have posD : 0<D := by omega
  have rt : 0≤R := by unfold R; positivity
  have tt : 0≤T := by unfold T; positivity
  have cube : D≤D^3 := by
    have h := pow_le_pow_right₀ (show 1≤D by omega) (by decide : 1≤(3:ℕ))
    simpa using h
  have ab := abs_nonneg k
  have lower : D ≤ i := by unfold H at hi; split at hi <;> omega
  have ip : 0 < i := by omega
  have hs : i≤S := by
    unfold S
    have := mul_le_mul_of_nonneg_right (show 1≤4*d*G by nlinarith only [mul_pos pd pg]) ip.le
    linarith only [this,ps]
  have hz : i≤Z := by
    unfold Z coord
    have h := mul_le_mul_of_nonneg_right (show 1≤3*G by omega) ip.le
    have j := mul_le_mul_of_nonneg_left (show 1≤2*s+4*d*G*i by omega)
      (show 0≤3*G*i by positivity)
    linarith only [h,j,pz]
  obtain ⟨zz,lim⟩ := limits hd pg ps pz dp lower
  have big : D^2<Q := by
    apply lt_of_mul_lt_mul_left _ posD.le
    rw [←fac,←pow_succ']
    change D^3 < Z^3+k
    have u : D+1≤Z := by nlinarith only [dp,zz]
    have h := pow_le_pow_left₀ (show 0≤D+1 by omega) u 3
    have m : |k|<D := by omega
    nlinarith only [h,dp,neg_le_abs k,m,sq_nonneg D]
  have db : D≤D^2 := by nlinarith only [dp]
  have cq : D.natAbs.Coprime Q.natAbs := by
    rw [hdv,Int.natAbs_pow]
    apply Nat.Coprime.pow_left
    apply Nat.coprime_of_dvd'
    intro p _ left right
    have h := Int.dvd_sub (Int.natCast_dvd.mpr right)
      (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr left) a)
    rw [show Q-d*a=3 by unfold Q; ring] at h
    have right' := Int.natCast_dvd.mp (dvd_mul_of_dvd_left h M)
    exact (Nat.dvd_gcd left right').trans (by rw [cop.gcd_eq_one])
  have shift : z ≡ Z [ZMOD G] := by
    rw [Int.modEq_iff_dvd]
    unfold Z coord
    rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have law : 4*d*Z=3*S^2+r := by unfold Z coord S r; ring
  have eqn : 4*(t^3+k)*(Z+2*t)=3*S^2+9*t^4 := by
    rw [←id]
    unfold r at law
    linear_combination law+rel
  refine ⟨D,Z,Q,by omega,by omega,by omega,dp,big,fac,cq,?_,?_,?_,?_,?_⟩
  · have c := transfer safe (((shift.of_dvd step).pow 3).add_right k)
    intro p hp dq
    exact primes eqn c p hp (by rwa [fac])
  · intro p hp h
    rw [hdv,Int.natCast_dvd,Int.natAbs_pow] at h
    rw [show Q-3=d*a by unfold Q; ring]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow h)) _
  · have same : D ≡ d [ZMOD 3*M] := by
      simpa only [one_pow,mul_one] using (mod.pow 2).mul_left d
    have h := ((shift.of_dvd period).pow 3).add_right k
    rw [origin,fac] at h
    have h' := (h.trans (same.mul_right Q)).mul_left mu
    have eq (u : ℤ) : mu*(d*u) ≡ u [ZMOD 3*M] := by
      rw [←mul_assoc,mul_comm mu]
      simpa only [one_mul] using cancel.mul_right u
    have sameQ := (eq q).symm.trans (h'.trans (eq Q))
    exact ((sameQ.symm.mul_left 4).sub (same.pow 2)).trans localSq
  · split
    · next h =>
      have cap' : i≤D+D*d := by
        rw [pow_succ d (2*n+1),←hdv] at cap
        simpa [H,h] using cap
      exact blind dp (by omega) (lim cap' (show W<D by omega))
    · next h =>
      simp only [H,ite_eq_right h] at hi
      intro passed
      have highS : S ≤ v*S := le_mul_of_one_le_left (by omega) (by omega)
      have limS : S≤3*(v*S)^2 := by nlinarith only [highS,show 4≤S by omega]
      have bound := passed D 1 (v*S) (by ring) (by omega) ((show T<S by omega).trans_le limS)
      rw [show 4*D*Z-3*(v*S)^2=v^2*r by unfold D; linear_combination v^2*law] at bound
      omega
  · intro y
    have mul := le_mul_of_one_le_left ip.le (show 1≤G by omega)
    apply blocked v (h+4*G*i) Z Q y _ _ fac
    · change 4*D≤h+4*G*i
      linarith only [lower,mul,ph]
    · rw [show base+d*(h+4*G*i)=S by unfold S; rw [start]; ring]
      exact law

/-- Both signs of the original equation obey the global restriction.
    For the displayed sign K the same split passes every indicated local test. -/
def Result (k K M : ℤ) (limit : ℕ) :=
  Reduced k ∧ Reduced (-k) ∧ (K=k ∨ K= -k) ∧ 0<M ∧
  (∀ m : ℕ, 0<m → m≤limit → (m:ℤ) ∣ M) ∧ Families K M

theorem finish {k K M : ℤ} {limit : ℕ} (a : Reduced k) (b : Reduced (-k))
    (sign : K=k ∨ K= -k) (pos : 0<M)
    (mods : (List.range limit).all (fun i => decide (((i:ℤ)+1) ∣ M))=true)
    (proof : Families K M) : Result k K M limit := by
  refine ⟨a,b,sign,pos,?_,proof⟩
  intro m pm cap
  have row := List.all_eq_true.mp mods (m-1) (List.mem_range.mpr (by omega))
  rw [show ((m-1:ℕ):ℤ)+1=m by omega] at row
  exact of_decide_eq_true row

end SignedCubes.SquareFamilies
