import ForcedPrimes
namespace Adynatos.Forced
set_option maxHeartbeats 3200000

/-- A nontrivial whole-factor allocation that passes the size test on
    its own linear factor, before checking which primes it must contain. -/
def Split (N : ℤ) := ∃ a b : ℕ, 1<a ∧ 1<b ∧ a.Coprime b ∧
  N.natAbs=a*b ∧ a^2≤b

theorem threePrimes {p q r : ℕ} {N : ℤ} (nz : N≠0)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (dp : p∣N.natAbs) (dq : q∣N.natAbs) (dr : r∣N.natAbs) : Split N := by
  let n := N.natAbs
  have pos : 0<n := Int.natAbs_pos.mpr nz
  have part (s : ℕ) (hs : s.Prime) (d : s∣n) :
      ∃ i m : ℕ, n=s^i*m ∧ 1<s^i ∧ (s^i).Coprime m := by
    obtain ⟨i,m,nd,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' s hs.ne_one
    have ne : i≠0 := by
      intro hi
      rw [e,hi,pow_zero,one_mul] at d
      exact nd d
    exact ⟨i,m,e,one_lt_pow₀ hs.one_lt ne,(hs.coprime_iff_not_dvd.mpr nd).pow_left i⟩
  obtain ⟨i,a,ea,pa,ca⟩ := part p hp dp
  obtain ⟨j,b,eb,pb,cb⟩ := part q hq dq
  obtain ⟨l,c,ec,pc,cc⟩ := part r hr dr
  have ab := ((Nat.coprime_primes hp hq).mpr pq).pow i j
  have ac := ((Nat.coprime_primes hp hr).mpr pr).pow i l
  have bc := ((Nat.coprime_primes hq hr).mpr qr).pow j l
  have d : p^i*q^j*r^l ∣ n := (ac.mul_left bc).mul_dvd_of_dvd_of_dvd
    (ab.mul_dvd_of_dvd_of_dvd ⟨a,ea⟩ ⟨b,eb⟩) ⟨c,ec⟩
  let t := min (min (p^i) (q^j)) (r^l)
  have bound : t*t*t≤n := (Nat.mul_le_mul (Nat.mul_le_mul
    (show t≤p^i by unfold t; omega) (show t≤q^j by unfold t; omega))
    (show t≤r^l by unfold t; omega)).trans (Nat.le_of_dvd pos d)
  have finish (x y : ℕ) (h : t=x) (e : n=x*y) (hx : 1<x) (cop : x.Coprime y) : Split N := by
    rw [h,e,mul_comm (x*x)] at bound
    have cmp : x^2≤y := by
      rw [sq]
      exact Nat.le_of_mul_le_mul_left bound (by omega)
    exact ⟨x,y,hx,(one_lt_pow₀ hx (by decide : 2≠0)).trans_le cmp,cop,e,cmp⟩
  rcases (show t=p^i ∨ t=q^j ∨ t=r^l by unfold t; omega) with h|h|h
  · exact finish _ _ h ea pa ca
  · exact finish _ _ h eb pb cb
  · exact finish _ _ h ec pc cc

/-- A centered representative of each value of a permutation power. -/
theorem center {n r : ℕ} (p : PowerMap n r) (pos : 0<r) (k : ℕ) :
    ∃ z : ℤ, 2*|z|≤r ∧ (r:ℤ) ∣ (k:ℤ)-z^n := by
  obtain ⟨w,hw⟩ := p.root k
  let z : ℤ := ((w:ℤ)+r/2)%r-r/2
  have congr : z ≡ (w:ℤ) [ZMOD r] := by
    simpa [z] using (Int.mod_modEq ((w:ℤ)+r/2) (r:ℤ)).sub_right ((r:ℤ)/2)
  have root := Int.natCast_modEq_iff.mpr hw
  rw [Nat.cast_pow] at root
  refine ⟨z,?_,((congr.pow n).trans root).dvd⟩
  have lo := Int.emod_nonneg ((w:ℤ)+r/2) (show (r:ℤ)≠0 by omega)
  have hi := Int.emod_lt_of_pos ((w:ℤ)+r/2) (show 0<(r:ℤ) by omega)
  have a : -((r:ℤ)/2)≤z ∧ z≤(r:ℤ)/2 := by unfold z; omega
  have := abs_le.mpr a
  omega

theorem fresh {n : ℕ} (prime : n.Prime) (odd : 2<n) (B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ PowerMap n p := by
  let t := (B+2).factorial
  have ht : 0<t := Nat.factorial_pos _
  have big : 2<n*t := by nlinarith
  have diff : ¬ n*t-1 ≡ 1 [MOD n] := by
    intro same
    have h := same.add_right 1
    rw [Nat.sub_add_cancel (by omega)] at h
    have dv : n∣2 := Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
    exact (Nat.le_of_dvd (by decide : 0<2) dv).not_gt odd
  obtain ⟨p,hp,d,no⟩ := outside _ (by omega) diff
  have high : B+2<p := by
    by_contra! low
    have dvd : p∣n*t := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos low) n
    have h := Nat.dvd_sub dvd d
    rw [show n*t-(n*t-1)=1 by omega] at h
    exact hp.not_dvd_one h
  refine ⟨p,by omega,hp,primePowerMap hp (by omega) (prime.coprime_iff_not_dvd.mpr ?_)⟩
  intro bad
  exact no ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr bad).symm

/-- Constraints on every solution, together with arbitrarily large excluded
    coordinates whose residual still has a nontrivial coprime split. -/
def Result (n k : ℕ) (c : ℤ) :=
  (∀ x y z : ℤ, x^n+y^n+z^n=k → ∀ r : ℕ, PowerMap n r → (r:ℤ) ∣ (k:ℤ)-z^n →
    (r:ℤ) ∣ x+y ∧ (r:ℤ)^n ≤ c*|(k:ℤ)-z^n|) ∧
  ∀ B : ℕ, ∃ z : ℤ, B< |z| ∧ Split ((k:ℤ)-z^n) ∧ ∀ x y : ℤ, x^n+y^n+z^n≠k

theorem result {n k a b : ℕ} {c : ℤ} (prime : n.Prime) (odd : Odd n) (large : 2<n)
    (pa : a.Prime) (pb : b.Prime) (ab : a≠b) (ma : PowerMap n a) (mb : PowerMap n b)
    (bd : Bound n c) (scale : 2*c=(2:ℤ)^n) (nc : ∀ z : ℤ, z^n≠k) : Result n k c := by
  have necessary (x y z : ℤ) (eq : x^n+y^n+z^n=k) (r : ℕ) (map : PowerMap n r)
      (dv : (r:ℤ) ∣ (k:ℤ)-z^n) :=
    size odd map bd (show x^n+y^n=(k:ℤ)-z^n by omega) (sub_ne_zero.mpr (nc z).symm) dv
  refine ⟨necessary,?_⟩
  intro B
  obtain ⟨p,big,pp,mp⟩ := fresh prime large (a+b+k+B^n+2^n*k)
  have left := (Nat.coprime_primes pa pb).mpr ab
  have right := ((Nat.coprime_primes pa pp).mpr (by omega)).mul_left
    ((Nat.coprime_primes pb pp).mpr (by omega))
  let r := a*b*p
  have high : a+b+k+B^n+2^n*k<r :=
    big.trans_le (Nat.le_mul_of_pos_left p (Nat.mul_pos pa.pos pb.pos))
  have map : PowerMap n r := join right (join left ma mb) mp
  obtain ⟨z,lim,dv⟩ := center map (by omega) k
  have nz : (k:ℤ)-z^n≠0 := sub_ne_zero.mpr (nc z).symm
  have upper : |(k:ℤ)-z^n|≤k+|z|^n := by
    simpa only [abs_pow,abs_of_nonneg (by positivity : (0:ℤ)≤k)] using abs_sub (k:ℤ) (z^n)
  have low := Int.le_of_dvd (abs_pos.mpr nz) (by simpa using dv : (r:ℤ) ∣ |(k:ℤ)-z^n|)
  have distant : B< |z| := by
    by_contra! h
    have v := pow_le_pow_left₀ (abs_nonneg z) h n
    have w : (k:ℤ)+(B:ℤ)^n<r := by exact_mod_cast (show k+B^n<r by omega)
    omega
  have div := Int.natCast_dvd.mp dv
  have d := dvd_trans (dvd_mul_right (a*b) p) div
  refine ⟨z,distant,threePrimes nz pa pb pp ab (by omega) (by omega)
    (dvd_trans (dvd_mul_right a b) d) (dvd_trans (dvd_mul_left b a) d)
    (dvd_trans (dvd_mul_left p (a*b)) div),?_⟩
  intro x y eq
  have h := (necessary x y z eq r map dv).2
  have height : (2:ℤ)^n*k<(r:ℤ)^n := by
    exact_mod_cast (show 2^n*k<r^n from lt_of_lt_of_le (by omega) (Nat.le_self_pow prime.ne_zero r))
  have centre := pow_le_pow_left₀ (by positivity : 0≤2*|z|) lim n
  rw [mul_pow] at centre
  have total := mul_le_mul_of_nonneg_left upper (by positivity : (0:ℤ)≤2^n)
  rw [mul_add] at total
  have bound' := mul_le_mul_of_nonneg_left h (by decide : (0:ℤ)≤2)
  rw [←mul_assoc 2 c,scale] at bound'
  omega

theorem notPower {n k l : ℕ} (lo : l^n<k) (hi : k<(l+1)^n) : ∀ z : ℤ, z^n≠k := by
  intro z eq
  have h := congrArg Int.natAbs eq
  rw [Int.natAbs_pow,Int.natAbs_natCast] at h
  rcases le_or_gt z.natAbs l with small|large
  · exact lo.not_ge (h ▸ Nat.pow_le_pow_left small n : k≤l^n)
  · exact hi.not_ge (h ▸ Nat.pow_le_pow_left large n : (l+1)^n≤k)

end Adynatos.Forced
