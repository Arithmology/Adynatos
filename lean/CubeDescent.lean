import Forced
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.IntervalCases

namespace Adynatos.CubeDescent
set_option maxHeartbeats 3200000

/-- Lift a root of h²-h+1 modulo u to a representation of u.
    The reduced residue r gives a smaller modulus (r²-r+1)/u. -/
private theorem liftRoot {u h : ℤ} (pos : 0 < u) (dv : u ∣ h^2-h+1) :
    ∃ p q : ℤ, p^2-p*q+q^2=u ∧ p ≡ h*q [ZMOD u] := by
  by_cases one : u=1
  · exact ⟨1,0,by omega,by simp [one,Int.ModEq]⟩
  let r := h % u
  have hr : r ≡ h [ZMOD u] := Int.mod_modEq _ _
  obtain ⟨m,hm⟩ := (((hr.pow 2).sub hr).add (Int.ModEq.refl 1)).dvd_iff.mpr dv
  change r^2-r+1=u*m at hm
  have mp : 0 < m := pos_of_mul_pos_right (by nlinarith [sq_nonneg (2*r-1)] : 0<u*m) pos.le
  have lt : m<u := by
    have rr : 0≤r ∧ r<u := ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩
    apply lt_of_mul_lt_mul_left _ pos.le
    nlinarith only [hm, rr.1, show 1 < u by omega, pow_le_pow_left₀ rr.1 (show r≤u-1 by omega) 2]
  obtain ⟨p,q,hp,hq⟩ := liftRoot mp (show m ∣ r^2-r+1 from ⟨u,by rw [hm,mul_comm]⟩)
  obtain ⟨t,ht⟩ := hq.symm.dvd
  refine ⟨r*t+u*q,t,?_,?_⟩
  · have aux : m*t^2+(2*r-1)*t*q+u*q^2=1 := by
      apply Int.eq_of_mul_eq_mul_left mp.ne'
      rw [show p=r*q+m*t by omega] at hp
      linear_combination hp - q^2*hm
    linear_combination u*aux + t^2*hm
  · apply Int.ModEq.trans _ (hr.mul_right t)
    exact Int.modEq_iff_dvd.mpr ⟨-q,by ring⟩
termination_by u.toNat

private theorem normCop {a b : ℤ} (cop : IsCoprime a b) :
    IsCoprime (a^2-a*b+b^2) b := by
  rw [show a^2-a*b+b^2=a^2+(b-a)*b by ring]
  exact cop.pow_left.add_mul_right_left _

/-- Two vectors of equal norm n whose determinant is divisible by 3n
    agree up to sign. -/
private theorem parallel {a b e f n : ℤ} (pos : 0<n)
    (ha : a^2-a*b+b^2=n) (he : e^2-e*f+f^2=n) (dv : 3*n ∣ a*f-b*e) :
    (a=e ∧ b=f) ∨ (a= -e ∧ b= -f) := by
  have eq : (2*a*e-a*f-b*e+2*b*f)^2+3*(a*f-b*e)^2=4*n^2 := by
    linear_combination 4*(e^2-e*f+f^2)*ha + 4*n*he
  have zero : a*f-b*e=0 := by
    by_contra nz
    have big := Int.le_of_dvd (abs_pos.mpr nz) (by rwa [dvd_abs] : 3*n ∣ |a*f-b*e|)
    have le := pow_le_pow_left₀ (by omega : 0≤3*n) big 2
    rw [sq_abs] at le
    nlinarith only [eq,le,sq_pos_of_pos pos,sq_nonneg (2*a*e-a*f-b*e+2*b*f)]
  have same {x y : ℤ} (h : x^2-x*y+y^2=n) (h' : 2*a*x-a*y-b*x+2*b*y=2*n) :
      a=x ∧ b=y := by
    have aux : (2*(a-x)-(b-y))^2+3*(b-y)^2=0 := by linear_combination 4*ha + 4*h - 4*h'
    have hy : (b-y)^2=0 := by nlinarith only [aux,sq_nonneg (2*(a-x)-(b-y)),sq_nonneg (b-y)]
    rw [hy,mul_zero,add_zero,sq_eq_zero_iff] at aux
    rw [sq_eq_zero_iff] at hy
    omega
  have split : (2*a*e-a*f-b*e+2*b*f-2*n)*(2*a*e-a*f-b*e+2*b*f+2*n)=0 := by
    linear_combination eq - 3*(a*f-b*e)*zero
  rcases mul_eq_zero.mp split with h|h
  · exact Or.inl (same he (by omega))
  · exact Or.inr (same (by linear_combination he) (by linear_combination -h))

/-- A primitive cube norm, oriented so the second coordinate is a
    multiple of three, is the cube of an integral pair. -/
theorem cubeNorm {a b u : ℤ} (cop : IsCoprime a b) (db : 3 ∣ b)
    (pos : 0 < u) (norm : a^2-a*b+b^2=u^3) :
    ∃ p q : ℤ, a=p^3-3*p*q^2+q^3 ∧ b=3*p*q*(p-q) := by
  have nc := normCop cop
  rw [norm] at nc
  have ⟨i,j,bez⟩ := nc
  let h := a*j
  have ha : a ≡ h*b [ZMOD u^3] :=
    Int.modEq_iff_dvd.mpr ⟨-a*i,by unfold h; linear_combination a*bez⟩
  have root : u^3 ∣ h^2-h+1 := by
    apply (nc.pow_right (n:=2)).dvd_of_dvd_mul_right
    rw [show (h^2-h+1)*b^2=(h*b)^2-(h*b)*b+b^2 by ring]
    exact (((ha.pow 2).sub (ha.mul_right b)).add (Int.ModEq.refl _)).dvd_iff.mp
      (by rw [norm])
  obtain ⟨p,q,pq,rel⟩ := liftRoot pos (dvd_trans (dvd_pow_self u (by decide : 3≠0)) root)
  let e := p^3-3*p*q^2+q^3
  let f := 3*p*q*(p-q)
  have he : e^2-e*f+f^2=u^3 := by unfold e f; rw [←pq]; ring
  have hf : h*f ≡ e [ZMOD u^3] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show e-h*f=(p-h*q)^3+(h^2-h+1)*((h+1)*q-3*p)*q^2 by unfold e f; ring]
    exact dvd_add (pow_dvd_pow_of_dvd rel.symm.dvd 3)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left root _) _)
  have dv : 3*u^3 ∣ a*f-b*e := by
    apply (nc.of_isCoprime_of_dvd_right db).symm.mul_dvd
    · have df : 3 ∣ f := ⟨p*q*(p-q),by unfold f;ring⟩
      exact dvd_sub (dvd_mul_of_dvd_right df _) (dvd_mul_of_dvd_left db _)
    · apply Int.modEq_iff_dvd.mp
      apply Int.ModEq.trans _ (ha.symm.mul_right f)
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hf.symm.mul_left b
  rcases parallel (by positivity) norm he dv with h|h
  · exact ⟨p,q,h⟩
  · exact ⟨-p,-q,by rw [h.1]; unfold e; ring,by rw [h.2]; unfold f; ring⟩

private theorem cubes {a b k z p : ℤ} (cop : IsCoprime a b) (nz : k≠0)
    (dk : k ∣ p^2) (dp : p ∣ a) (eq : a*b=k*z^3) :
    ∃ t u : ℤ, a=k*t^3 ∧ b=u^3 ∧ z=t*u := by
  have kp := ((cop.of_isCoprime_of_dvd_left dp).pow_left (m:=2)).of_isCoprime_of_dvd_left dk
  have div := kp.dvd_of_dvd_mul_right (y:=a) (by rw [eq]; exact dvd_mul_right _ _)
  obtain ⟨w,rfl⟩ := div
  rw [mul_assoc] at eq
  have h := Int.eq_of_mul_eq_mul_left nz eq
  obtain ⟨⟨t,ht⟩,⟨u,hu⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd cop.of_mul_left_right
    (by decide : Odd 3) h
  refine ⟨t,u,by rw [ht],hu,(Odd.pow_inj (by decide : Odd 3)).mp ?_⟩
  rw [mul_pow,←h,ht,hu]

private theorem allocate {k p a b c v : ℤ} (dk : k ∣ p^2)
    (nz : k≠0) (cop : IsCoprime a b) (sum : a+b=c) (dp : p ∣ c)
    (eq : c*(a*b)=k*v^3) :
    ∃ x y z : ℤ, z ∣ v ∧ x^3+y^3=k*z^3 := by
  have ca : IsCoprime c a := by rw [←sum,add_comm]; simpa using cop.symm.add_mul_left_left 1
  have cb : IsCoprime c b := by rw [←sum]; simpa using cop.add_mul_left_left 1
  have cab := ca.mul_right cb
  obtain ⟨z,u,hz,hu,rfl⟩ := cubes cab nz dk dp eq
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd cop (by decide : Odd 3) hu
  exact ⟨x,y,z,dvd_mul_right _ _,by rw [←hx,←hy,sum,hz]⟩

/-- Assign the whole coefficient to one of three coprime factors.
    Rotating the linear relation puts that factor on the right. -/
private theorem descend {k p a b v : ℤ} (hp : Prime p) (dk : k ∣ p^2)
    (nz : k≠0) (pk : p ∣ k) (cop : IsCoprime a b) (eq : (a+b)*(a*b)=k*v^3) :
    ∃ x y z : ℤ, z ∣ v ∧ x^3+y^3=k*z^3 := by
  have dvd : p ∣ (a+b)*(a*b) := by rw [eq]; exact dvd_mul_of_dvd_left pk _
  rcases hp.dvd_or_dvd dvd with ds|d
  · exact allocate dk nz cop rfl ds eq
  rcases hp.dvd_or_dvd d with da|db
  · refine allocate dk nz (a:= -(a+b)) (b:=b) ?_ (by ring) (dvd_neg.mpr da) ?_
    · simpa using (cop.add_mul_left_left 1).neg_left
    · linear_combination eq
  · refine allocate dk nz (a:= -(a+b)) (b:=a) ?_ (by ring) (dvd_neg.mpr db) ?_
    · rw [add_comm]; simpa using (cop.symm.add_mul_left_left 1).neg_left
    · linear_combination eq

private theorem parameters {a b u : ℤ} (cop : IsCoprime a b) (db : 3 ∣ b)
    (pos : 0 < u) (norm : a^2-a*b+b^2=u^3) :
    ∃ p q : ℤ, IsCoprime p q ∧ IsCoprime 3 (p+q) ∧
      a=p^3-3*p*q^2+q^3 ∧ b=3*p*q*(p-q) := by
  obtain ⟨p,q,rfl,rfl⟩ := cubeNorm cop db pos norm
  refine ⟨p,q,?_,?_,rfl,rfl⟩
  · have c := cop.symm.of_isCoprime_of_dvd_left (show p ∣ 3*p*q*(p-q) from
      ⟨3*q*(p-q),by ring⟩)
    rw [show p^3-3*p*q^2+q^3=q^3+p*(p^2-3*q^2) by ring] at c
    exact c.of_add_mul_left_right.of_isCoprime_of_dvd_right (dvd_pow_self _ (by decide : 3≠0))
  · have c := cop.symm.of_isCoprime_of_dvd_left db
    rw [show p^3-3*p*q^2+q^3=(p+q)^3+3*(-p^2*q-2*p*q^2) by ring] at c
    exact c.of_add_mul_left_right.of_isCoprime_of_dvd_right (dvd_pow_self _ (by decide : 3≠0))

private theorem casesModNine {k x y z : ℤ} (hk : k%9=2 ∨ k%9=4 ∨ k%9=5 ∨ k%9=7)
    (cop : IsCoprime x y) (eq : x^3+y^3=k*z^3) :
    (3 ∣ x+y ∧ 3 ∣ z) ∨ (3 ∣ x-y ∧ ¬3 ∣ x+y) := by
  have units : ¬ (3 ∣ x ∧ 3 ∣ y) := fun h =>
    (by decide : ¬ IsUnit (3:ℤ)) (cop.isUnit_of_dvd' h.1 h.2)
  have f (t : ℤ) : t^3 ≡ (if t%3=0 then 0 else if t%3=1 then 1 else -1) [ZMOD 9] := by
    have e := (Int.mod_modEq t 9).pow 3
    have b : t%9<9 := Int.emod_lt_of_pos _ (by decide)
    have a : 0≤t%9 := Int.emod_nonneg _ (by decide)
    apply e.symm.trans
    have he : t%3=t%9%3 := by omega
    rw [he]
    interval_cases t%9 <;> decide
  have h := ((f x).add (f y)).symm
  rw [eq] at h
  replace h := h.trans ((Int.mod_modEq k 9).symm.mul (f z))
  unfold Int.ModEq at h
  split_ifs at h <;> rcases hk with h'|h'|h'|h' <;> rw [h'] at h <;> omega

private theorem smaller {k p x y z : ℤ} (hp : Prime p) (pk : p ∣ k) (dk : k ∣ p^2)
    (big : 2<k) (hk : k%9=2 ∨ k%9=4 ∨ k%9=5 ∨ k%9=7)
    (cop : IsCoprime x y) (dp : p ∣ x+y) (eq : x^3+y^3=k*z^3) (nz : z≠0) :
    ∃ a b c : ℤ, |c| < |z| ∧ c≠0 ∧ a^3+b^3=k*c^3 := by
  have kn : k ≠ 0 := by omega
  have s : IsCoprime x (x+y) := by simpa using cop.mul_add_left_right 1
  have sp : IsCoprime p 3 := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have d := ((hp.dvd_prime_iff_associated (by decide : Prime (3:ℤ))).mp h).symm.dvd
    have : 3 ∣ k := dvd_trans d pk
    omega)
  have decrease {t w : ℤ} (hz : z=t*w) (bigw : 1<w)
      (next : ∃ a b c : ℤ, c ∣ t ∧ a^3+b^3=k*c^3) :
      ∃ a b c : ℤ, |c| < |z| ∧ c≠0 ∧ a^3+b^3=k*c^3 := by
    obtain ⟨a,b,c,dc,he⟩ := next
    have tp : 0 < |t| := abs_pos.mpr (by rintro rfl; simp [hz] at nz)
    have h := Int.le_of_dvd tp (by simpa using dc : |c| ∣ |t|)
    exact ⟨a,b,c,by rw [hz,abs_mul,abs_of_pos (show 0<w by omega)]; nlinarith,by rintro rfl; simp at dc; simp [dc] at tp,he⟩
  rcases casesModNine hk cop eq with ⟨ds,dz⟩|⟨diff,nd⟩
  · have ⟨r,hr⟩ := ds
    obtain ⟨v,rfl⟩ := dz
    let m := x^2-3*r*x+3*r^2
    have mr : IsCoprime m r := by
      unfold m
      rw [show x^2-3*r*x+3*r^2=x^2+r*(3*r-3*x) by ring]
      exact (s.of_isCoprime_of_dvd_right (show r ∣ x+y from ⟨3,by omega⟩)).pow_left.add_mul_left_left _
    have mt : IsCoprime 3 m := by
      unfold m
      rw [show x^2-3*r*x+3*r^2=x^2+3*(r^2-r*x) by ring]
      exact (s.of_isCoprime_of_dvd_right ds).symm.pow_right.add_mul_left_right _
    have prod : r*m=3*k*v^3 := by
      unfold m
      rw [show y=3*r-x by omega] at eq
      linarith only [show x^3+(3*r-x)^3=k*(3*v)^3 from eq]
    obtain ⟨w,hw⟩ := mt.dvd_of_dvd_mul_right (show 3 ∣ r*m from ⟨k*v^3,by rw [prod];ring⟩)
    have dw : p ∣ w := sp.dvd_of_dvd_mul_left (sp.dvd_of_dvd_mul_left (by rwa [←hw,←hr]))
    obtain ⟨t,u,ht,hu,hv⟩ := cubes (mr.symm.of_isCoprime_of_dvd_left
      (show w ∣ r from ⟨3,by omega⟩)) kn dk dw (z:=v) (by rw [hw] at prod; linarith)
    have up : 0 < u := by
      have mp : 0<m := by
        have vn : v ≠ 0 := by intro e; simp [e] at nz
        have ne : m ≠ 0 := by intro e; simp [e,kn,vn] at prod
        unfold m at ne ⊢
        exact lt_of_le_of_ne (by nlinarith [sq_nonneg (2*x-3*r),sq_nonneg r]) (Ne.symm ne)
      by_contra! h
      nlinarith only [hu,mp,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) h]
    have cr : IsCoprime (x-r) r := by
      simpa [sub_eq_add_neg] using (s.of_isCoprime_of_dvd_right
        (show r ∣ x+y from ⟨3,by omega⟩)).add_mul_right_left (-1)
    obtain ⟨a,b,c,_,_,h⟩ := parameters cr ⟨w,hw⟩ up (by unfold m at hu; linear_combination hu)
    apply decrease (t:=t) (w:=3*u) (by rw [hv];ring) (by omega)
    refine descend hp dk kn pk (a:=a-b) (b:=b) ?_ ?_
    · simpa [sub_eq_add_neg] using c.add_mul_right_left (-1)
    · rw [ht] at hw
      linarith only [h,hw]
  · have cs : IsCoprime (x+y) (x^2-x*y+y^2) := by
      rw [show x^2-x*y+y^2=3*x^2+(x+y)*(y-2*x) by ring]
      exact (((show Prime (3:ℤ) by decide).coprime_iff_not_dvd.mpr nd).symm.mul_right
        s.symm.pow_right).add_mul_left_right _
    obtain ⟨t,u,ht,hu,hz⟩ := cubes cs kn dk dp (z:=z) (by linear_combination eq)
    have up : 1 < u := by
      have tn : t ≠ 0 := by intro e; simp [e] at hz; contradiction
      have d : 2 < |x+y| := by
        apply big.trans_le
        apply Int.le_of_dvd (abs_pos.mpr (by rw [ht]; exact mul_ne_zero kn (pow_ne_zero _ tn)))
        rw [dvd_abs,ht];exact dvd_mul_right _ _
      have g : 4 < (x+y)^2 := by nlinarith [sq_abs (x+y)]
      by_contra! le
      have := (Odd.strictMono_pow (by decide : Odd 3)).monotone le
      nlinarith only [this,hu,g,sq_nonneg (x-y)]
    have cr : IsCoprime x (x-y) := by simpa [sub_eq_add_neg] using cop.neg_right.mul_add_left_right 1
    obtain ⟨a,b,c,d,ha,hb⟩ := parameters cr diff (by omega : 0<u) (by linear_combination hu)
    apply decrease hz up
    refine descend hp dk kn pk (a:=a+b) (b:=a-2*b) ?_ ?_
    · have h : IsCoprime (a+b) b := by simpa using c.add_mul_left_left 1
      rw [show a-2*b= -(3*b)+(a+b)*1 by ring]
      exact (d.symm.mul_right h).neg_right.add_mul_left_right _
    · linear_combination ht - 2*ha + hb

/-- If a common prime divides both summands, it must also divide the
    denominator, since its cube cannot divide the coefficient. -/
private theorem reduce {k p x y z : ℤ} (hp : Prime p) (dk : k ∣ p^2)
    (cop : ¬IsCoprime x y) (eq : x^3+y^3=k*z^3) (nz : z≠0) :
    ∃ a b c : ℤ, |c| < |z| ∧ c≠0 ∧ a^3+b^3=k*c^3 := by
  rw [Int.isCoprime_iff_nat_coprime] at cop
  obtain ⟨l,hl,lx,ly⟩ := Nat.Prime.not_coprime_iff_dvd.mp cop
  have lp := Nat.prime_iff_prime_int.mp hl
  obtain ⟨a,rfl⟩ := Int.natCast_dvd.mpr lx
  obtain ⟨b,rfl⟩ := Int.natCast_dvd.mpr ly
  rw [mul_pow,mul_pow,←mul_add] at eq
  have dz : (l:ℤ) ∣ z := by
    by_contra neg
    have d : (l:ℤ)^3 ∣ k := (lp.coprime_iff_not_dvd.mpr neg).pow_left.pow_right.dvd_of_dvd_mul_right
      (eq ▸ dvd_mul_right _ _)
    have dl := dvd_trans d dk
    have same := (lp.dvd_prime_iff_associated hp).mp (lp.dvd_of_dvd_pow
      ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans dl))
    have no := (pow_dvd_pow_iff lp.ne_zero lp.not_isUnit).mp
      (dvd_trans dl (pow_dvd_pow_of_dvd same.symm.dvd 2))
    omega
  obtain ⟨c,rfl⟩ := dz
  have nc : c ≠ 0 := right_ne_zero_of_mul nz
  refine ⟨a,b,c,?_,nc,?_⟩
  · rw [abs_mul,Int.abs_natCast]
    have big : 1<(l:ℤ) := by exact_mod_cast hl.one_lt
    nlinarith [abs_pos.mpr nc]
  · apply Int.eq_of_mul_eq_mul_left (pow_ne_zero 3 lp.ne_zero)
    linear_combination eq

/-- A power map forces the prime into the linear factor. The two
    residue branches then descend on the absolute denominator. -/
theorem zero {k : ℤ} {p : ℕ} (hp : p.Prime) (pk : (p:ℤ) ∣ k) (dk : k ∣ (p:ℤ)^2)
    (big : 2<k) (hk : k%9=2 ∨ k%9=4 ∨ k%9=5 ∨ k%9=7)
    (map : Forced.PowerMap 3 p) (x y z : ℤ) (eq : x^3+y^3=k*z^3) : z=0 := by
  by_contra nz
  have step : ∃ a b c : ℤ, |c| < |z| ∧ c≠0 ∧ a^3+b^3=k*c^3 := by
    have prime := Nat.prime_iff_prime_int.mp hp
    by_cases cop : IsCoprime x y
    · have h : (-y)^3 ≡ x^3 [ZMOD p] := by
        rw [Int.modEq_iff_dvd,show x^3-(-y)^3=k*z^3 by linear_combination eq]
        exact dvd_mul_of_dvd_left pk _
      exact smaller prime pk dk big hk cop (by simpa using (map.cancel _ _ h).dvd) eq nz
    exact reduce prime dk cop eq nz
  obtain ⟨a,b,c,lt,nc,h⟩ := step
  exact nc (zero hp pk dk big hk map a b c h)
termination_by z.natAbs
decreasing_by
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at lt
  exact_mod_cast lt

end Adynatos.CubeDescent
