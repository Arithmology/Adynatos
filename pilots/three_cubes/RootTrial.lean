import GapRules
import ExactTrial

namespace SignedCubes.RootTrial
set_option maxHeartbeats 2600000

/-- Conditions on s and one divisor. Neither test uses the missing root a. -/
def Passes (K s b : ℤ) :=
  (∀ p R : ℤ, 0<p → 0≤R → s^3-K=3*b*(p*(b+2*s)-R) → b+2*s≤p^2+R) ∧
  (∀ n U V d e : ℤ, 0<n → 0<U → 0<V → 0<d → 0<e →
    s^3-K=3*n*U*V → d*b=e*U → 0<e*(U-V)+2*d*s →
    V<n^2*d^5+n*d^2*(e*(U-V)+2*d*s))

theorem necessary {K s a b c : ℤ} (split : Split K s a b c) : Passes K s b := by
  obtain ⟨hs,ha,hb,rfl,eq⟩ := split
  constructor
  · intro p R hp hr rep
    have root : a*(a+b+2*s)=p*(b+2*s)-R := by
      apply mul_left_cancel₀ (show 3*b≠0 by positivity)
      linear_combination rep-eq
    by_contra! h
    exact rounded a p (R+1) (b+2*s) ha hp (by omega) (by omega) (by omega)
      (by linear_combination root)
  · intro n U V d e hn hu hv hd he rep ratio pos
    have root : d*a*e*(a+b+2*s)=n*d^2*V := by
      apply mul_left_cancel₀ (show 3*b≠0 by positivity)
      linear_combination d*e*(rep-eq)-3*d*n*V*ratio
    by_contra! h
    apply factored a d e n (e*(U-V)+2*d*s) V ha hd he hn pos hv
    · linarith only [h]
    · linear_combination root-a*e*ratio

def Result (k : ℤ) :=
  (∀ K s a b c : ℤ, (K=k ∨ K= -k) → Split K s a b c → Passes K s b) ∧
  (HasSolution k ↔ ∃ K s a b c, (K=k ∨ K= -k) ∧ Split K s a b c ∧ Passes K s b)

theorem result {k : ℤ} (plan : Pilot k) : Result k := by
  refine ⟨fun _ _ _ _ _ _ sp => necessary sp,?_,?_⟩
  · intro start
    obtain ⟨K,x,y,u,sg,h⟩ := normalize plan start
    exact ⟨K,x+y-u,u-x,u-y,x+y,sg,splitCone h,necessary (splitCone h)⟩
  · rintro ⟨K,s,a,b,c,sg,sp,_⟩
    exact unsplit sg sp

/-- Both signs have exact factorizations at the same totals. -/
def target (k : ℤ) (neg : Bool) := if neg then -k else k
def total (k t : ℤ) := 4*k^3*t^4
def W (k t : ℤ) := 2*k^2*t^3
def U (k t : ℤ) (neg : Bool) := 2*W k t^2+(if neg then 2*W k t else 0)+1
def V (k t : ℤ) (neg : Bool) := 2*W k t^2-(if neg then 2*W k t-1 else 1)

theorem sizes {n k t d : ℤ} (neg : Bool) (hn : 0<n) (hk : k=3*n)
    (hd : 0<d) (ht : d^3≤t) :
    let s := total k t
    32<s ∧ n*d^3≤s ∧ t≤s ∧ 4*n*d^3*s≤V k t neg ∧
    V k t neg≤U k t neg ∧ U k t neg-V k t neg≤s := by
  let s := total k t
  let w := W k t
  have dt : 0<d^3 := by positivity
  have pt : 0<t := by omega
  have kk : 3≤k := by omega
  have kt : 3≤k*t := by nlinarith
  have ww : 18*t≤w := by
    have := mul_le_mul_of_nonneg_right (show 9≤(k*t)^2 by nlinarith) pt.le
    unfold w W
    nlinarith only [this]
  have sw : 6*w≤s := by
    have := mul_le_mul_of_nonneg_right kt (show 0≤2*w by omega)
    unfold s total w W at *
    nlinarith only [this]
  have ns : n*d^3≤s := by
    have nt := mul_le_mul_of_nonneg_left ht hn.le
    have wt : k*t≤w := by
      unfold w W
      nlinarith only [kt,show 0≤(k*t)^2*(t-1) from mul_nonneg (sq_nonneg _) (by omega),
        sq_nonneg (k*t-1)]
    rw [hk,mul_assoc] at wt
    omega
  have main : (4*n*d^3+1)*s≤2*w^2 := by
    have high : 4*n*d^3+1≤2*k*t^2 := by
      have h : d^3≤t^2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left h hn.le,hn,
        mul_le_mul_of_nonneg_left dt hn.le,hk,show k*t^2=3*n*t^2 by rw [hk]]
    refine (mul_le_mul_of_nonneg_right high (show 0≤s by omega)).trans_eq ?_
    unfold s w total W
    ring
  change 32<s ∧ _
  refine ⟨by omega,ns,by change t≤s;omega,?_⟩
  rw [add_mul,one_mul] at main
  change 4*n*d^3*s≤V k t neg ∧ _ ∧ U k t neg-V k t neg≤s
  cases neg <;> simp only [U,V,Bool.false_eq_true,ite_false,ite_true] <;> unfold w at * <;> omega

def Cut (K s b : ℤ) :=
  ExactTrial.Branch K 32 s b ∧ 0<s^3-K ∧ 3*b ∣ s^3-K ∧ s^3-K<3*b*b*(b+b+2*s) ∧
  ¬ Passes K s b ∧ ∀ a : ℤ, 0<a → s^3-K≠3*a*b*(a+b+2*s)

theorem cut {n k t d b : ℤ} (neg : Bool) (hn : 0<n) (hk : k=3*n)
    (hd : 0<d) (ht : d^3≤t) (div : d*b=U k t neg) :
    Cut (target k neg) (total k t) b := by
  let s := total k t
  let K := target k neg
  let u := U k t neg
  let v := V k t neg
  obtain ⟨hs,ds,_,big,vu,diff⟩ := sizes neg hn hk hd ht
  change 32<s at hs
  change n*d^3≤s at ds
  change 4*n*d^3*s≤v at big
  change v≤u at vu
  change u-v≤s at diff
  change d*b=u at div
  have ps : 0<s := by omega
  have vp : 0<v := lt_of_lt_of_le (by positivity) big
  have nd : d≤n*d^3 := by
    have le : d≤d^3 := by nlinarith [mul_nonneg (show 0≤d-1 by omega) (sq_nonneg d)]
    nlinarith [mul_le_mul_of_nonneg_right (show 1≤n by omega) (show 0≤d^3 by positivity)]
  have bs : 2*s<b := by
    apply lt_of_mul_lt_mul_left _ hd.le
    nlinarith only [div,vu,big,mul_le_mul_of_nonneg_right nd ps.le,
      show 0<d*s by positivity]
  have hb : 0<b := by omega
  have id : s^3-K=3*n*u*v := by
    unfold K s u v total target U V W
    cases neg <;> simp only [Bool.false_eq_true,ite_false,ite_true,hk] <;> ring
  have prod : s^3-K=3*b*(n*d*v) := by rw [id,←div]; ring
  have reject : ¬Passes K s b := by
    intro ok
    have bad := ok.2 n u v d 1 hn (by omega) vp hd (by decide) id (by simpa using div) (by nlinarith only [vu,show 0<d*s by positivity])
    have r : 1*(u-v)+2*d*s≤3*d*s := by
      nlinarith only [diff,mul_le_mul_of_nonneg_right (show 1≤d by omega) ps.le]
    nlinarith only [bad,big,mul_le_mul_of_nonneg_left ds (show 0≤n*d^2 by positivity),
      mul_le_mul_of_nonneg_left r (show 0≤n*d^2 by positivity),
      mul_le_mul_of_nonneg_left (show 1≤d by omega) (show 0≤n*d^2*s by positivity)]
  have near := Adynatos.ExactPartition.nearest hb (show -b≤2*s by omega)
    bs (show s=0*b+s by ring)
  refine ⟨⟨0,s,by decide,by decide,by ring,by omega,bs,⟨3*(n*d*v),by linear_combination prod⟩,
    ?_,fun j => hs.trans_le ((le_abs_self s).trans (near j).1),fun j => (near j).2⟩,
    ?_,⟨_,prod⟩,?_,reject,?_⟩
  · change b≤|s^3-K|
    exact (Int.le_of_dvd (show 0<s^3-K by rw [prod]; positivity)
      (by rw [prod]; exact dvd_mul_of_dvd_left (Int.dvd_mul_left _ _) _)).trans (le_abs_self _)
  · change 0<s^3-K
    rw [prod];positivity
  · change s^3-K<3*b*b*(b+b+2*s)
    rw [prod]
    have nd2 : n*d^2≤s := le_trans
      (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (show 0≤d-1 by omega) (sq_nonneg d)]) hn.le) ds
    have h : n*d*v≤s*b := by
      nlinarith only [mul_le_mul_of_nonneg_left (vu.trans_eq div.symm) (show 0≤n*d by positivity),
        mul_le_mul_of_nonneg_right nd2 hb.le]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (show 0≤3*b by positivity))
    nlinarith only [show 0<b^3 by positivity,show 0<b^2*s by positivity]
  · intro a ha eq
    exact reject (necessary (a:=a) (c:=a+b+2*s) ⟨ps,ha,hb,rfl,by linear_combination eq⟩)

theorem unbounded {k n : ℤ} (hn : 0<n) (hk : k=3*n) (neg : Bool) (M : ℤ) :
    ∃ t d b : ℤ, M<d ∧ M<t ∧ M<b ∧ d^3≤t ∧ d*b=U k t neg ∧
      Cut (target k neg) (total k t) b := by
  let x := |M|+1
  have hx : 0<x := by unfold x; have := abs_nonneg M; omega
  have mx : M<x := by unfold x; have := le_abs_self M; omega
  let d := U k x neg
  have xd : x≤d := by
    obtain ⟨hs,_,xs,big,vu,_⟩ := sizes neg hn hk (by decide : (0:ℤ)<1) (by simpa using (show 1≤x by omega))
    exact xs.trans (le_trans (by nlinarith [show 1≤n by omega]) (big.trans vu))
  have hd : 0<d := by omega
  let t := x+d^3
  have ht : d^3≤t := by unfold t;omega
  have xt : x<t := by unfold t; have : 0<d^3 := (by positivity);omega
  have md : x ≡ t [ZMOD d] := by
    rw [Int.modEq_iff_dvd,show t-x=d^3 by unfold t;ring]
    exact dvd_pow_self _ (by decide)
  have w : W k x ≡ W k t [ZMOD d] := (Int.ModEq.refl _).mul (md.pow 3)
  have u : d ≡ U k t neg [ZMOD d] := by
    have mid : (if neg then 2*W k x else 0) ≡ (if neg then 2*W k t else 0) [ZMOD d] := by
      split
      · exact (Int.ModEq.refl _).mul w
      · exact Int.ModEq.refl _
    exact (((Int.ModEq.refl _).mul (w.pow 2)).add mid).add (Int.ModEq.refl _)
  obtain ⟨b,div⟩ := u.dvd_iff.mp (dvd_refl _)
  have tb : t≤b := by
    obtain ⟨hs,_,ts,big,vu,_⟩ := sizes neg hn hk hd ht
    apply le_of_mul_le_mul_left _ hd
    have ds : d≤4*n*d^3 := by
      have h : d≤d^3 := by nlinarith [mul_nonneg (show 0≤d-1 by omega) (sq_nonneg d)]
      nlinarith [mul_le_mul_of_nonneg_right (show 1≤n by omega) (show 0≤d^3 by positivity)]
    exact (mul_le_mul ds ts (by omega) (by positivity)).trans (big.trans (vu.trans_eq div))
  exact ⟨t,d,b,by omega,by omega,by omega,ht,div.symm,cut neg hn hk hd ht div.symm⟩

/-- When the putative root is large enough, both new tests are automatic. -/
theorem automatic {K s b T : ℤ} (hb : 0<b) (hs : 0<s) (ht : 0<T)
    (sq : b+2*s≤T^2) (high : 3*b*(b+2*s)*T≤s^3-K) : Passes K s b := by
  let B := b+2*s
  have pos : 0<B := by unfold B;omega
  constructor
  · intro p R hp hr rep
    have le : T≤p := by
      apply le_of_mul_le_mul_left _ (show 0<3*b*(b+2*s) by positivity)
      nlinarith only [rep,high,mul_nonneg hb.le hr]
    exact (sq.trans (pow_le_pow_left₀ ht.le le 2)).trans (by omega)
  · intro n u v d e hn hu hv hd he rep ratio r
    have ve : e*v<d*B := by unfold B; nlinarith only [ratio,r]
    have vb : v<d*B := by
      nlinarith only [ve,mul_le_mul_of_nonneg_right (show 1≤e by omega) hv.le]
    have le : T≤n*d^2 := by
      apply le_of_mul_le_mul_left _ (show 0<3*b*B by positivity)
      have ub : u≤d*b := by nlinarith only [ratio,mul_le_mul_of_nonneg_right (show 1≤e by omega) hu.le]
      have h := mul_le_mul ub vb.le hv.le (show 0≤d*b by positivity)
      unfold B at *
      nlinarith only [rep,high,mul_le_mul_of_nonneg_left h hn.le]
    have pow : B≤(n*d^2)^2 := sq.trans (pow_le_pow_left₀ ht.le le 2)
    nlinarith only [vb,mul_le_mul_of_nonneg_left pow hd.le,
      mul_pos (show 0<n*d^2 by positivity) r]

/-- For q ≥ 1 the centered interval implies b ≤ 2s. -/
theorem limitation {K s b : ℤ} (small : K≤1000) (hb : 0<b)
    (hs : 65536≤s) (bs : b≤2*s) : Passes K s b := by
  let T := s/64
  have ht : 0<T := by unfold T;omega
  have low : s≤128*T := by unfold T;omega
  have high : 64*T≤s := by unfold T;omega
  have ps : 0≤s := by omega
  apply automatic hb (by omega) ht
  · have := pow_le_pow_left₀ ps low 2
    nlinarith only [this,mul_le_mul_of_nonneg_right hs ps,bs]
  · have h := mul_le_mul bs (show b+2*s≤4*s by omega) (by omega) (by omega)
    have one : 65536^3≤s^3 := pow_le_pow_left₀ (by decide) hs 3
    nlinarith only [one,small,mul_le_mul_of_nonneg_right h ht.le,
      mul_le_mul_of_nonneg_left high (sq_nonneg s)]

def Trial (k : ℤ) :=
  Result k ∧
  (∀ K s b : ℤ, (K=k ∨ K= -k) → 0<b → 65536≤s → b≤2*s → Passes K s b) ∧
  (∀ (neg : Bool) (t d b : ℤ), 0<d → d^3≤t → d*b=U k t neg →
    Cut (target k neg) (total k t) b) ∧
  (∀ (neg : Bool) (M : ℤ), ∃ t d b : ℤ, M<d ∧ M<t ∧ M<b ∧ d^3≤t ∧
    d*b=U k t neg ∧ Cut (target k neg) (total k t) b)

theorem trial {k n : ℤ} (plan : Pilot k) (hn : 0<n) (hk : k=3*n) : Trial k :=
  ⟨result plan,fun _ _ _ sg => limitation (by have := plan.1; omega),
    fun neg _ _ _ => cut neg hn hk,unbounded hn hk⟩

end SignedCubes.RootTrial
