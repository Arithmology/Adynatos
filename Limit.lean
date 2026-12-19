import Product
namespace SignedCubes
open Adynatos
set_option maxHeartbeats 3200000

theorem divisorSurvives {a m : ℤ} {p e : ℕ} (ha : 0<a) (hm : 0<m)
    (prime : Nat.Prime p) (cop : ¬ (p:ℤ) ∣ a) (div : a ∣ m*(p:ℤ)^e) : a ≤ m := by
  rw [← Int.toNat_of_nonneg ha.le] at cop div ⊢
  rw [← Int.toNat_of_nonneg hm.le] at div ⊢
  have hn : ¬p ∣ a.toNat := by exact_mod_cast cop
  have hd : a.toNat ∣ m.toNat * p^e := by exact_mod_cast div
  have h := (Nat.coprime_comm.mp (prime.coprime_iff_not_dvd.mpr hn)).pow_right e
  have hh := Nat.le_of_dvd (show 0<m.toNat by omega) (h.dvd_of_dvd_mul_right hd)
  omega

/-- The factor distribution test alone admits arbitrarily large projected values. -/
def ProjectionOpen (k : ℤ) := ∀ j : ℤ, 1≤j →
  let s := k*(2*j)^2
  ∃ N : ℤ, j≤s ∧ 204<s ∧ 0<N ∧ s^3-k=3*N ∧ Distributed s N

theorem projection {k n : ℤ} (hk : k=3*n) (hn : 18≤n) : ProjectionOpen k := by
  intro j hj
  let s := k*(2*j)^2
  let a := k*(2*j)^3-1
  let b := k*(2*j)^3+1
  have kp : 54≤k := by omega
  have js : j≤j^2 := by nlinarith
  have ls : 216*j≤s := by
    unfold s
    nlinarith only [js,mul_le_mul_of_nonneg_right kp (sq_nonneg j)]
  have sa : s≤a := by
    have hh := mul_le_mul_of_nonneg_left (show 2≤2*j by omega) (show 0≤s by omega)
    unfold s a at *
    nlinarith only [hh,ls,hj]
  have ba : b=a+2 := by unfold a b;ring
  have pos : 0<a := by omega
  have pb : 0<b := by omega
  refine ⟨n*a*b,show j≤s by omega,show 204<s by omega,by positivity,?_,?_⟩
  · dsimp only [a,b]
    rw [hk]
    ring
  change Distributed s (n*a*b)
  intro p e m prime hm fac
  have ma : s≤m := by
    by_cases h : (p:ℤ) ∣ a
    · have nb : ¬ (p:ℤ) ∣ b := by
        intro hb
        have h2 := Int.dvd_sub hb h
        rw [show b-a=2 by omega] at h2
        have hh : p ∣ 2 := by exact_mod_cast h2
        have he := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp hh
        rw [he] at h
        have ha : a=2*(4*k*j^3)-1 := by unfold a;ring
        norm_num at h
        omega
      apply le_trans (show s≤b by omega)
      apply divisorSurvives pb hm prime nb (e:=e)
      rw [←fac]
      exact Int.dvd_mul_left _ _
    · apply le_trans sa
      apply divisorSurvives pos hm prime h (e:=e)
      rw [←fac]
      exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_left n a)
  exact ⟨by nlinarith,by omega⟩

def Point (d K u w : ℤ) : Prop :=
  (3*d)*w^2+(d^3-4*K)=4*u^3 ∧ d ∣ u^3+K

/-- An integral normalization transports both the equation and the divisibility. -/
theorem descentStep {d K u w s t r j v : ℤ} (h : Point d K u w)
    (nr : r≠0) (cop : d.gcd (r^6) = 1)
    (hf : F (3*d) u w s t = r^3) (hp : Q (3*d) u w s t = r^2*j)
    (hw : W (3*d) u w s t = r^3*v) : Point d K j v := by
  refine ⟨unscale (covariant h.1 s t) nr hf hp hw,?_⟩
  have pq : r^2*j ≡ u*s^2 [ZMOD d] := by
    rw [←hp]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-3*(w*s*t+u^2*t^2),?_⟩
    unfold Q
    ring
  have ff : r^3 ≡ -s^3 [ZMOD d] := by
    rw [←hf]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-9*(u*s*t^2+d*w*t^3),?_⟩
    unfold F
    ring
  have md := (pq.pow 3).add ((Int.ModEq.refl K).mul (ff.pow 2))
  rw [show (r^2*j)^3+K*(r^3)^2=r^6*(j^3+K) by ring,
      show (u*s^2)^3+K*(-s^3)^2=(u^3+K)*s^6 by ring] at md
  exact Int.dvd_of_dvd_mul_right_of_gcd_one
    (md.dvd_iff.mpr (Int.dvd_mul_of_dvd_left h.2)) cop

/-- Among all points over a fixed parameter, either the minimum is already in
    the size range, or no direction in range has an integral normalized image
    with scale coprime to the parameter. -/
def DescentRule : Prop :=
  ∀ d K : ℤ, (∃ u w, 0<u ∧ Point d K u w) →
    ∃ u w, 0<u ∧ Point d K u w ∧
    (3*u^2≤3*d*(d^3-4*K) ∨
      ∀ s t : ℤ, 0<Q (3*d) u w s t →
        3*(Q (3*d) u w s t)^2 ≤ 3*d*(d^3-4*K) →
        ∀ r j v : ℤ, r≠0 → d.gcd (r^6)=1 → F (3*d) u w s t = r^3 →
          Q (3*d) u w s t = r^2*j → W (3*d) u w s t ≠ r^3*v)

theorem descentRule : DescentRule := by
  intro d K start
  obtain ⟨u,w,hu,h,least⟩ := leastHeight (Point d K) start
  refine ⟨u,w,hu,h,?_⟩
  by_cases small : 3*u^2 ≤ 3*d*(d^3-4*K)
  · exact Or.inl small
  right
  intro s t pos bound r j v nr cop hf hp hw
  have hj : 0<j := by
    rw [hp] at pos
    exact pos_of_mul_pos_right pos (sq_nonneg r)
  have lower := least j v hj (descentStep h nr cop hf hp hw)
  have he : 1≤r^2 := by have := sq_pos_of_ne_zero nr;omega
  have ub : u≤Q (3*d) u w s t := by
    rw [hp]
    nlinarith only [mul_le_mul_of_nonneg_right he hj.le,lower]
  nlinarith only [small,bound,mul_self_le_mul_self hu.le ub]

end SignedCubes
