import LocalForms

namespace Adynatos.Refutation.Product
open Adynatos.LocalForms

/-- Only the equalities in a band are weakened to congruences.
All of the comparisons concern the same three integers. -/
def Survives (q d n : ℤ) (S R : ℤ → ℤ) :=
  ∀ ms : List ℕ, (∀ m ∈ ms, 0<m) → ∀ L : ℕ,
    ∃ h u v : ℤ, (L:ℤ)<h ∧ (L:ℤ)<u ∧ u≤v ∧
      d*u<(n+1)*h ∧ n*h<d*v ∧ q*u^2*(S h+2*u)≤R h ∧
      ∀ m ∈ ms, q*u*v*(S h+u+v) ≡ R h [ZMOD (m:ℤ)] ∧
        (q*u*(S h+u))^2+4*q*u*R h ≡ (q*u*(S h+u+2*v))^2 [ZMOD (m:ℤ)]

private theorem raiseResidue {m : ℕ} (hm : 0<m) (a L : ℤ) :
    ∃ x : ℤ, L<x ∧ x ≡ a [ZMOD (m:ℤ)] := by
  obtain ⟨x,h,e,_⟩ := combine (Nat.coprime_one_right m) (by simpa) a a L
  exact ⟨x,h,e⟩

/-- Lift the smaller factor first, then the parameter and finally the larger
factor. All lifts preserve a single congruence modulo the product. -/
theorem survivesBand {q d n : ℤ} {S R : ℤ → ℤ} (hd : 0<d)
    (stable : ∀ {m a b : ℤ}, a ≡ b [ZMOD m] →
      S a ≡ S b [ZMOD m] ∧ R a ≡ R b [ZMOD m])
    (eventual : ∀ u : ℤ, 0<u → ∃ B : ℤ, ∀ h : ℤ, B<h →
      d*u<(n+1)*h ∧ q*u^2*(S h+2*u)≤R h)
    (passes : ∀ m : ℕ, 0<m → ∃ h u v : ℤ,
      q*u*v*(S h+u+v) ≡ R h [ZMOD (m:ℤ)]) :
    Survives q d n S R := by
  intro ms positive L
  have pm := productPos ms positive
  obtain ⟨a,b,c,ok⟩ := passes ms.prod pm
  obtain ⟨u,hu,ub⟩ := raiseResidue pm b L
  obtain ⟨B,hB⟩ := eventual u (by omega)
  obtain ⟨h,hh,ha⟩ := raiseResidue pm a (max B L)
  obtain ⟨hi,low⟩ := hB h (by omega)
  obtain ⟨v,hv,vc⟩ := raiseResidue pm c (max u (n*h))
  have larger := mul_le_mul_of_nonneg_right (show 1≤d by omega) (show 0≤v by omega)
  refine ⟨h,u,v,by omega,hu,by omega,hi,by omega,low,?_⟩
  intro m mem
  obtain ⟨s,r⟩ := stable ha
  have left := ((ub.mul_left q).mul vc).mul ((s.add ub).add vc)
  have e := (left.trans (ok.trans r.symm)).of_dvd (Int.ofNat_dvd.mpr (List.dvd_prod mem))
  refine ⟨e,?_⟩
  have sq := (Int.ModEq.refl ((q*u*(S h+u))^2)).add (e.symm.mul_left (4*q*u))
  convert sq using 1
  ring

end Adynatos.Refutation.Product
