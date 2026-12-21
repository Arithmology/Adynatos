import Scope
import Observer

namespace Godel
open Adynatos.LocalForms
set_option maxHeartbeats 1500000

/-- Agreement on every positive divisor of M. Taking M to be a product
covers any finite collection of observed moduli. -/
def DenseFailure (k : ℤ) : Prop :=
  ∀ old : ℕ → Triple, Model (cubicTest k) coords old →
  ∀ M : ℕ, 0 < M → ∃ w, Model (ordered k) coords w ∧
    (∀ m : ℕ, 0 < m → m ∣ M → agrees coords m (w m) (old m)) ∧ ¬ Lifts coords w

private theorem fixedAway {a b : ℤ} {D : ℕ} (p : 0 < D)
    (h : ∀ m : ℕ, 0 < m → m.Coprime D → a ≡ b [ZMOD (m:ℤ)]) : a=b := by
  by_contra bad
  let r := (b-a).natAbs
  have pos : 0 < r := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm bad))
  have co : (D*r+1).Coprime D := Nat.Coprime.of_dvd_right (dvd_mul_right D r)
    (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _))
  have dv : D*r+1 ∣ r := Int.natCast_dvd.mp (h _ (by omega) co).dvd
  have := Nat.le_of_dvd pos dv
  have := Nat.le_mul_of_pos_left r p
  omega

private theorem keep {k : ℤ} {u : ℕ} {a b c : ℤ} (w : Triple)
    (ra : a ≡ w.1 [ZMOD (u:ℤ)]) (rb : b ≡ w.2.1 [ZMOD (u:ℤ)])
    (rc : c ≡ w.2.2 [ZMOD (u:ℤ)]) (ok : cubicTest k u w) :
    a^3+b^3+c^3 ≡ k [ZMOD (u:ℤ)] :=
  (((ra.pow 3).add (rb.pow 3)).add (rc.pow 3)).trans ok

/-- Off the finite prime support of M*d use a nonintegral rational
point. On that support retain the old residues. -/
theorem patch {k : ℤ} (d : ℕ) (x y z : ℤ) (hd : 0 < d) (bad : ¬ (d:ℤ) ∣ x)
    (eq : x^3+y^3+z^3=k*(d:ℤ)^3) : DenseFailure k := by
  intro old model M hM
  let D := M*d
  have pd : 0<D := Nat.mul_pos hM hd
  let P (m : ℕ) (w : Triple) := ordered k m w ∧
    (m ∣ M → agrees coords m w (old m)) ∧
    (m.Coprime D → (d:ℤ)*w.1 ≡ x [ZMOD (m:ℤ)])
  have families : ∃ w, Model P coords w := by
    apply coherent
    intro j
    let N := M*j.factorial
    have hn : 0<N := Nat.mul_pos hM j.factorial_pos
    obtain ⟨u,v,e,split,ud,_,vd⟩ := partition D N hn
    have uv := (Nat.Coprime.of_dvd_left vd (ud.symm.pow_left e)).symm
    have hv : 0<v := Nat.pos_of_mul_pos_left (split ▸ hn : 0<u*v)
    have cop : u.Coprime d := Nat.Coprime.of_dvd_right (dvd_mul_left d M) ud
    have mv : M ∣ v := by
      have mu : M.Coprime u := Nat.Coprime.of_dvd_left (dvd_mul_right M d) ud.symm
      exact mu.dvd_of_dvd_mul_left (split ▸ (show M ∣ N from dvd_mul_right _ _))
    let q := u.gcdB d
    have inverse : q*(d:ℤ) ≡ 1 [ZMOD (u:ℤ)] := inv cop
    have scaled : cubicTest k u (q*x,q*y,q*z) := by
      change (q*x)^3+(q*y)^3+(q*z)^3 ≡ k [ZMOD (u:ℤ)]
      rw [show (q*x)^3+(q*y)^3+(q*z)^3 = q^3*(x^3+y^3+z^3) by ring,eq,
          show q^3*(k*(d:ℤ)^3) = k*(q*(d:ℤ))^3 by ring]
      simpa only [one_pow,mul_one] using (inverse.pow 3).mul_left k
    have hn' : 0<u*v := split ▸ hn
    obtain ⟨b,hb,bu,bv⟩ := combine uv hn' (q*y) (old v).2.1 j
    obtain ⟨a,ha,au,av⟩ := combine uv hn' (q*x) (old v).1 b
    obtain ⟨c,hc,cu,cv⟩ := combine uv hn' (-(q*z)) (-(old v).2.2) a
    have cu' : -c ≡ q*z [ZMOD (u:ℤ)] := by simpa using cu.neg
    have cv' : -c ≡ (old v).2.2 [ZMOD (v:ℤ)] := by simpa using cv.neg
    have both : a^3+b^3+(-c)^3 ≡ k [ZMOD (N:ℤ)] := by
      rw [split,Nat.cast_mul]
      have h : (u:ℤ).natAbs.Coprime (v:ℤ).natAbs := by simpa using uv
      exact (Int.modEq_and_modEq_iff_modEq_mul h).mp
        ⟨keep _ au bu cu' scaled,keep _ av bv cv' (model.1 v hv)⟩
    refine ⟨(a,b,-c),?_⟩
    intro m hm mj
    have mn : m ∣ N := dvd_mul_of_dvd_right (Nat.dvd_factorial hm mj) M
    refine ⟨⟨by dsimp;omega,ha,by dsimp;omega,both.of_dvd (Int.ofNat_dvd.mpr mn)⟩,?_,?_⟩
    · intro mm i
      have dv := dvd_trans mm mv
      have same : agrees coords v (a,b,-c) (old v) := by
        intro t
        rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl
        · exact av
        · exact bv
        · exact cv'
      exact ((same i).of_dvd (Int.ofNat_dvd.mpr dv)).trans (model.2 m v hm hv dv i)
    · intro md
      have mu : m ∣ u := (Nat.Coprime.of_dvd_right vd (md.pow_right e)).dvd_of_dvd_mul_right
        (split ▸ mn)
      have key : (d:ℤ)*a ≡ x [ZMOD (u:ℤ)] := by
        have h := au.mul_left (d:ℤ)
        rw [show (d:ℤ)*(q*x) = q*(d:ℤ)*x by ring] at h
        simpa using h.trans (inverse.mul_right x)
      exact key.of_dvd (Int.ofNat_dvd.mpr mu)
  obtain ⟨w,hw⟩ := families
  refine ⟨w,⟨fun m hm => (hw.1 m hm).1,hw.2⟩,fun m hm => (hw.1 m hm).2.1,?_⟩
  rintro ⟨p,hp⟩
  apply bad
  refine ⟨p.1,Eq.symm (fixedAway pd ?_)⟩
  intro m hm co
  have a : (w m).1 ≡ p.1 [ZMOD (m:ℤ)] := hp m hm 0
  exact (a.symm.mul_left (d:ℤ)).trans ((hw.1 m hm).2.2 co)

def ObserverResult (k : ℤ) := Imitable (cubicTest k) coords ∧
  (Recognizes (cubicTest k) coords ↔ ¬ Actual k)

theorem observer {k : ℤ} (h : DenseFailure k) : ObserverResult k := by
  have dense : Dense (cubicTest k) coords := by
    intro v hv M hm
    obtain ⟨w,hw,agree,fail⟩ := h v hv M hm
    exact ⟨w,⟨fun m p => (hw.1 m p).2.2.2,hw.2⟩,agree,fail⟩
  have sim := imitate dense
  exact ⟨sim,(criterion sim).trans (not_congr (cubeLift k))⟩

end Godel
