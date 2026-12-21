import Offset
import Outside
import Residual
import LocalForms
import SquareFamilies

namespace Adynatos.Forced

/-- All moduli with surjective nth powers must miss the whole cofactor.
No restrictions on how the modulus was selected. -/
theorem absorbs {n r : ℕ} {d q : ℤ} (hn : 1<n)
    (support : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ q → p ≡ 1 [MOD n])
    (root : ∀ k : ℕ, ∃ w : ℕ, w^n ≡ k [MOD r]) (dv : (r:ℤ) ∣ d*q) :
    (r:ℤ) ∣ d := by
  have cop : r.Coprime q.natAbs := by
    apply Nat.coprime_of_dvd'
    intro p hp pr pq
    let _ : Fact p.Prime := ⟨hp⟩
    have nd := (Nat.modEq_iff_dvd' hp.one_lt.le).mp (support p hp (Int.natCast_dvd.mpr pq)).symm
    have lt := hp.one_lt
    have pos : 0 < p-1 := by omega
    have all : ∀ x : (ZMod p)ˣ, x^((p-1)/n)=1 := by
      intro x
      obtain ⟨b,hb⟩ := root (x:ZMod p).val
      have eq : (b:ZMod p)^n = x := by
        rw [←Nat.cast_pow]
        exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (hb.of_dvd pr)).trans
          (ZMod.natCast_zmod_val _)
      have nz : (b:ZMod p)≠0 := by
        intro h
        rw [h,zero_pow (by omega)] at eq
        exact x.ne_zero eq.symm
      apply Units.ext
      change (x:ZMod p)^((p-1)/n)=1
      rw [←eq,←pow_mul,Nat.mul_div_cancel' nd,ZMod.pow_card_sub_one_eq_one nz]
    have div := (FiniteField.forall_pow_eq_one_iff _ _).mp all
    rw [ZMod.card] at div
    exact False.elim ((Nat.not_le_of_lt (Nat.div_lt_self pos hn))
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd pos nd) (by omega)) div))
  rw [Int.natCast_dvd,Int.natAbs_mul] at dv
  exact Int.natCast_dvd.mpr (cop.dvd_of_dvd_mul_right dv)

end Adynatos.Forced

namespace Adynatos.Offset
open Forced LocalForms
set_option maxHeartbeats 2600000

/-- Cancel the singular factor before lifting. The correction equation
is i * (h + i) = b with unit derivative h at zero. -/
theorem squareTower {A g h u : ℤ} {V : ℕ} (big : 1<V)
    (unit : (V:ℤ) ∣ 1-h*u)
    (sq : A ≡ 3*(g*h)^2 [ZMOD 12*g^2*V]) (n : ℕ) :
    ∃ w : ℤ, A ≡ 3*w^2 [ZMOD 4*(3*((V^(n+1):ℕ):ℤ))] := by
  obtain ⟨a,ha⟩ := sq.symm.dvd
  let f := fun i : ℤ => i*(h+i)
  have lin : ∀ i j : ℤ, (V:ℤ)∣i → (V:ℤ)∣j →
      ∃ b : ℤ, f j-f i=(j-i)*(h+V*b) := by
    rintro i j ⟨c,rfl⟩ ⟨d,rfl⟩
    exact ⟨c+d,by unfold f;ring⟩
  obtain ⟨i,_,_,_,b,hb⟩ := liftDigits (by omega : 1<(V:ℤ)) unit
    (by simp [f] : (V:ℤ) ∣ f 0) lin (V*a) (dvd_mul_right _ _) n 0
  refine ⟨g*(h+2*i),Int.modEq_iff_dvd.mpr ⟨g^2*b,?_⟩⟩
  rw [Nat.cast_pow]
  unfold f at hb
  linear_combination 12*g^2*hb - ha

def Tower (N s : ℤ) (V : ℕ) : Prop :=
  ∃ v, Godel.Model (fun m t => test N m t ∧ t.1+t.2 ≡ s [ZMOD (V:ℤ)^m]) obs v

theorem tower {s q : ℤ} {V L e : ℕ} (cover : L ∣ V^e) (big : 1<V) (div : (21:ℤ) ∣ V)
    (cop : s.natAbs.Coprime q.natAbs)
    (seeds : ∀ n : ℕ, ∃ w : ℤ, 4*q-s^2 ≡ 3*w^2 [ZMOD 4*(3*((V^(n+1):ℕ):ℤ))]) :
    Tower (s*q) s L := by
  have good : BinaryLocal.Good (s*q) := by
    obtain ⟨w,hw⟩ := seeds 0
    rw [pow_one] at hw
    obtain ⟨x,y,sum,eq,seed⟩ := squareSeedPair hw
    have either (p m : ℤ) (hp : ¬ p ∣ 1) (pm : p ∣ m) (md : m ∣ 63) :
        ∃ a b : ℤ, a^3+b^3 ≡ s*q [ZMOD m] ∧ ¬ p ∣ a := by
      have dm := dvd_trans md (show (63:ℤ) ∣ 3*V by exact mul_dvd_mul_left 3 div)
      by_cases px : p ∣ x
      · refine ⟨y,x,by rw [add_comm];exact seed.of_dvd dm,?_⟩
        intro py
        have ps : p ∣ s := by rw [←sum];exact dvd_add px py
        have pq := (eq.of_dvd (dvd_trans pm dm)).dvd_iff.mp
          (dvd_add (dvd_sub (dvd_pow px (by decide : 2≠0)) (dvd_mul_of_dvd_left px _))
            (dvd_pow py (by decide : 2≠0)))
        have d := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ps) (Int.natAbs_dvd_natAbs.mpr pq)
        rw [cop.gcd_eq_one] at d
        exact hp (Int.natAbs_dvd_natAbs.mp (by simpa using d))
      exact ⟨x,y,seed.of_dvd dm,px⟩
    exact ⟨either 3 9 (by decide) (by decide) (by decide),
      either 7 7 (by decide) (by decide) (by decide)⟩
  apply Godel.coherent
  intro j
  obtain ⟨m,l,n,split,co,_,dv⟩ := partition V j.factorial j.factorial_pos
  have mp := Nat.pos_of_mul_pos_right (by rw [←split];exact j.factorial_pos : 0<m*l)
  obtain ⟨a,b,ab⟩ := BinaryLocal.allModuli good m mp
  let W := V^(n+j*e+1)
  have wp : 0<m*W := by unfold W;positivity
  have cw := co.pow_right (n+j*e+1)
  obtain ⟨w,hw⟩ := seeds (n+j*e)
  obtain ⟨x,y,sum,_,seed⟩ := squareSeedPair hw
  obtain ⟨c,_,ca,cx⟩ := combine cw wp a x 0
  obtain ⟨d,_,db,dy⟩ := combine cw wp b y 0
  have both : c^3+d^3 ≡ s*q [ZMOD (m:ℤ)*W] :=
    (Int.modEq_and_modEq_iff_modEq_mul (by simpa [W] using cw)).mp
      ⟨((ca.pow 3).add (db.pow 3)).trans ab,
       ((cx.pow 3).add (dy.pow 3)).trans (seed.of_mul_left 3)⟩
  refine ⟨(c,d),?_⟩
  intro i hi le
  have di : i ∣ m*W := by
    apply dvd_trans (Nat.dvd_factorial hi le)
    rw [split]
    exact mul_dvd_mul_left m (dvd_trans dv (pow_dvd_pow V (by omega)))
  refine ⟨both.of_dvd (by exact_mod_cast di),?_⟩
  have h := cx.add dy
  rw [sum] at h
  have high : L^i ∣ V^(n+j*e+1) := by
    apply dvd_trans (pow_dvd_pow_of_dvd cover i)
    rw [←pow_mul,mul_comm e]
    apply pow_dvd_pow
    have := Nat.mul_le_mul_right e le
    omega
  exact h.of_dvd (by exact_mod_cast high)

/-- One sum and one coherent family per split. All choices of r come
after the split, including choices made in response to its coordinates. -/
def Adaptive (k : ℤ) (L : ℕ) := ∀ B : ℕ, ∃ z s q : ℤ,
  B < |z| ∧ B < |s| ∧ B<q ∧ s^2<q ∧ s.natAbs.Coprime q.natAbs ∧
  k-z^3=s*q ∧ 0<s*(k-z^3) ∧ |s|^3≤4*|k-z^3| ∧
  (∀ r : ℕ, PowerMap 3 r → (r:ℤ) ∣ k-z^3 → r=1) ∧
  Tower (k-z^3) s (L*(k-z^3).natAbs) ∧ Outside s q L ∧ ∀ x y : ℤ, x+y=s → x^3+y^3≠k-z^3

open SignedCubes.SquareFamilies in
theorem adaptive {k K M g h u : ℤ} {V L e : ℕ}
    (sign : K=k ∨ K= -k) (big : 1<V) (small : (42:ℤ) ∣ V) (cover : L ∣ V^e) (steps : 4*g^2*V ∣ M)
    (unit : (V:ℤ) ∣ 1-h*u) (rows : FamiliesAt K M (g*h)) : Adaptive k L := by
  intro B
  obtain ⟨d,t,q,bd,bt,bq,_,large,fac,cop,support,extra,sq,_,fail⟩ := rows true B
  obtain ⟨s,z,ds,zt,f⟩ : ∃ s z : ℤ, |s|=d ∧ |z|=t ∧ k-z^3=s*q := by
    have dp : 0<d := by omega
    have tp : 0<t := by omega
    rcases sign with rfl|rfl
    · exact ⟨d,-t,abs_of_pos dp,by rw [abs_neg,abs_of_pos tp],by linear_combination fac⟩
    exact ⟨-d,t,by rw [abs_neg,abs_of_pos dp],abs_of_pos tp,by linear_combination -fac⟩
  have sqd : s^2=d^2 := by rw [←ds,sq_abs]
  have co : s.natAbs.Coprime q.natAbs := by rw [←ds,Int.natAbs_abs] at cop;exact cop
  refine ⟨z,s,q,by omega,by omega,bq,by rwa [sqd],co,f,?_⟩
  rw [f]
  have qp : 0<q := by omega
  have sp : 0<s^2 := by rw [sqd];exact pow_pos (by omega) _
  have seeds := squareTower big unit (sq.of_dvd (by
    convert mul_dvd_mul_left (3:ℤ) steps using 1;ring))
  rw [←sqd] at seeds fail
  have sup (p : ℕ) (hp : p.Prime) (pd : (p:ℤ) ∣ s*q) : p ≡ 1 [MOD 3] := by
    apply support p hp
    rw [←ds,←abs_of_pos qp,←abs_mul,←Int.natCast_natAbs,Int.dvd_natAbs]
    exact pd
  have six : (6:ℤ) ∣ V := dvd_trans (by decide : (6:ℤ) ∣ 42) small
  refine ⟨by rw [←mul_assoc,←pow_two];exact mul_pos sp qp,?_,?_,?_,?_,?_⟩
  · rw [abs_mul,ds,abs_of_pos qp,pow_succ]
    nlinarith only [mul_lt_mul_of_pos_right large (show 0<d by omega),
      mul_pos (show 0<d by omega) qp]
  · intro r pm dv
    have d := absorbs (d:=1) (by decide : 1<3) sup pm.root (by simpa using dv)
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast d)
  · let W := V*(s*q).natAbs
    have pos : 0<(s*q).natAbs :=
      Int.natAbs_pos.mpr (mul_ne_zero (by intro h;rw [h] at sp;norm_num at sp) qp.ne')
    have high : 1<W := lt_of_lt_of_le big (Nat.le_mul_of_pos_right _ pos)
    have cap : L*(s*q).natAbs ∣ W^(e+1) := by
      unfold W
      rw [mul_pow]
      exact mul_dvd_mul (dvd_trans cover (pow_dvd_pow V (by omega))) (dvd_pow_self _ (by omega))
    apply tower cap high _ co
    · intro n
      let m := 4*(3*W^(n+1))
      have posm : 0<m := by unfold m;positivity
      rw [show (4:ℤ)*(3*((W^(n+1):ℕ):ℤ))=m by unfold m;push_cast;ring]
      apply glue posm
      intro p hp dp i
      by_cases pv : p ∣ V
      · obtain ⟨w,hw⟩ := seeds i
        have di : p^i ∣ V^(i+1) :=
          dvd_trans (pow_dvd_pow_of_dvd pv i) (pow_dvd_pow V (by omega))
        exact ⟨w,((hw.of_mul_left 4).of_mul_left 3).of_dvd (by exact_mod_cast di)⟩
      have away : ¬ (p:ℤ) ∣ 6 := fun h => pv (by exact_mod_cast dvd_trans h six)
      have dn : (p:ℤ) ∣ s*q := by
        rw [show m=12*W^(n+1) by unfold m;ring] at dp
        rcases hp.dvd_mul.mp dp with d|d
        · exact (away (by exact_mod_cast hp.dvd_of_dvd_pow (dvd_trans d (by decide : 12 ∣ 6^2)))).elim
        exact Int.natCast_dvd.mpr ((hp.dvd_mul.mp (hp.dvd_of_dvd_pow d)).resolve_left pv)
      apply residual hp away (sup p hp dn) co dn _ i
      intro ps
      apply extra p hp
      rw [←ds,←Int.natCast_natAbs,Int.dvd_natAbs]
      exact ps
    · unfold W
      rw [Nat.cast_mul]
      exact dvd_mul_of_dvd_left (dvd_trans (by decide : (21:ℤ) ∣ 42) small) _
  · exact outside cover (by exact_mod_cast six) co (by rwa [sqd]) seeds fail
  intro x y sum eq
  apply fail (x-y)
  apply mul_left_cancel₀ (show s≠0 by intro h;rw [h] at ds;simp at ds;omega)
  rw [←sum]
  rw [←sum] at eq
  linear_combination -4*eq

/-- If the only possible sum is one, one prime dividing the
discriminant just once excludes the whole binary equation. -/
theorem unitObstruction {N T : ℤ} {B p : ℕ}
    (pos : 0<N) (cut : 4*N<(B:ℤ)^3)
    (divs : (List.range B).all (fun i => decide (i≤1 ∨ ¬ (i:ℤ) ∣ N))=true)
    (eq : 4*N-1=3*T) (hp : p.Prime) (dv : (p:ℤ) ∣ T) (bad : ¬ (p:ℤ)^2 ∣ T) :
    ∀ x y : ℤ, x^3+y^3 ≠ N := by
  intro x y he
  let s := x+y
  have id : 4*N=s*(s^2+3*(x-y)^2) := by unfold s;linear_combination -4*he
  have ps : 0<s := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (by positivity : 0≤s^2+3*(x-y)^2)
    omega
  have lt : s<(B:ℤ) := by
    by_contra! h
    have bd := pow_le_pow_left₀ (by omega : 0≤(B:ℤ)) h 3
    nlinarith only [bd,id,cut,mul_nonneg ps.le (sq_nonneg (x-y))]
  have ds : s ∣ N := ⟨x^2-x*y+y^2,by unfold s;linear_combination -he⟩
  have one := of_decide_eq_true (List.all_eq_true.mp divs s.toNat (List.mem_range.mpr (by omega)))
  rw [Int.toNat_of_nonneg ps.le] at one
  have h := one.resolve_right (not_not.mpr ds)
  rw [show s=1 by omega] at id
  have sq : (x-y)^2=T := by linarith
  rw [←sq] at dv bad
  exact bad (pow_dvd_pow_of_dvd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow dv) 2)

end Adynatos.Offset
