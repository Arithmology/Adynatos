import LocalForms

namespace Adynatos.LocalForms

/-- Two affine sections with coprime slopes suffice. Their constant
terms may differ. The resulting local triples need not lift globally. -/
theorem affinePatches {F : ℤ → ℤ → ℤ → ℤ} (resp : Respects F)
    {d e : ℕ} (de : d.Coprime e)
    (a b : ℤ) (x y z u v w : ℤ → ℤ)
    (left : ∀ t, F (x t) (y t) (z t) = (d:ℤ)*t-a)
    (right : ∀ t, F (u t) (v t) (w t) = (e:ℤ)*t-b)
    (ms : List ℕ) (pos : ∀ m ∈ ms, 0<m) (L : ℤ) :
    ∃ i j k : ℤ, L<i ∧ i<j ∧ j<k ∧ ∀ m ∈ ms, F i j k ≡ 0 [ZMOD m] := by
  obtain ⟨p,q,n,mul,pd,hn,qd⟩ := partition d ms.prod (productPos ms pos)
  have qe : q.Coprime e := by
    by_contra bad
    exact AdynatosClaim_coprime_left d e q n de hn qd bad
  have pq : p.Coprime q := by
    by_contra bad
    exact AdynatosClaim_coprime_right p d q n pd hn qd bad
  have hp := productPos ms pos
  rw [mul] at hp
  let s := p.gcdB d * a
  let t := q.gcdB e * b
  have l : F (x s) (y s) (z s) ≡ 0 [ZMOD p] := by
    rw [left, show (d:ℤ)*s-a=p.gcdB d * (d:ℤ) * a-a by dsimp [s];ring]
    simpa using ((inv pd).mul_right a).sub_right a
  have r : F (u t) (v t) (w t) ≡ 0 [ZMOD q] := by
    rw [right, show (e:ℤ)*t-b=q.gcdB e * (e:ℤ) * b-b by dsimp [t];ring]
    simpa using ((inv qe).mul_right b).sub_right b
  obtain ⟨i,hi,i₁,i₂⟩ := combine pq hp (x s) (u t) L
  obtain ⟨j,hj,j₁,j₂⟩ := combine pq hp (y s) (v t) i
  obtain ⟨k,hk,k₁,k₂⟩ := combine pq hp (z s) (w t) j
  have joint : F i j k ≡ 0 [ZMOD (ms.prod:ℤ)] := by
    rw [mul,Nat.cast_mul]
    have h : (p:ℤ).natAbs.Coprime (q:ℤ).natAbs := by simpa using pq
    exact (Int.modEq_and_modEq_iff_modEq_mul h).mp
      ⟨(resp i₁ j₁ k₁).trans l,(resp i₂ j₂ k₂).trans r⟩
  exact ⟨i,j,k,hi,hj,hk,fun _ hm => joint.of_dvd (Int.ofNat_dvd.mpr (List.dvd_prod hm))⟩

end Adynatos.LocalForms
