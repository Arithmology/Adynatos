import OrderAdjustment

/-! Obtain positive norm generators of both projections, including in
suborders, and transfer a prime-power check to the ideal itself. -/
namespace Adynatos.Pure
open NumberField Ideal
open scoped nonZeroDivisors
variable {K L F : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F] [Algebra K F] [Algebra L F]
local notation "I₀" => (Ideal (𝓞 F))⁰
variable {a : 𝓞 K} {b : 𝓞 L} {d e h : ℤ} {f g : T ℤ → ZMod 3}

theorem projectedGenerator (I : I₀) (A : ProjectionRule F a d h f)
    (princ : ∀ J : Ideal (𝓞 K), J ≠ ⊥ → J.IsPrincipal)
    {n : ℕ} (size : absNorm (I:Ideal (𝓞 F)) = n)
    (adjust : Adjusts a d n) (cop : IsCoprime (n:ℤ) h) :
    ∃ z, Generated (F:=F) I a d h z ∧ N d z = n := by
  let J := relNorm (𝓞 K) (I:Ideal (𝓞 F))
  have norm : absNorm J = n := (absNorm_relNorm _ _ _).trans size
  have nz : n ≠ 0 := size ▸ absNorm_ne_zero_of_nonZeroDivisors I
  obtain ⟨x,hx⟩ := (princ J (fun he => nz (by rw [← norm,he,absNorm_bot]))).principal
  rw [hx,absNorm_span_singleton] at norm
  obtain ⟨z,⟨y,hy⟩,hz⟩ := adjust x norm
  have ny : absNorm (span {y}) = 1 := by
    apply mul_left_cancel₀ (show n ≠ 0 from nz)
    rw [mul_one,← norm,← absNorm_span_singleton,← map_mul,
      span_singleton_mul_span_singleton,← hy,absNorm_span_singleton,A.norm,hz,
      absNorm_span_singleton]
  have same : J = span {evaluate a z} := by
    rw [hy,← span_singleton_mul_span_singleton,absNorm_eq_one_iff.mp ny,Ideal.mul_top,hx]
  rw [← hz] at norm
  rcases Int.natAbs_eq_iff.mp norm with pos|neg
  · exact ⟨z,⟨pos.symm ▸ cop,same⟩,pos⟩
  have eq : N d (sc (-1) z) = n := by rw [normSc,neg]; ring
  refine ⟨sc (-1) z,⟨by rw [eq];exact cop,?_⟩,eq⟩
  change J = _
  rw [same,show evaluate a (sc (-1) z) = -evaluate a z by simp [evaluate,sc];ring,
    Ideal.span_singleton_neg]

theorem projectedPower (I : I₀) (A : ProjectionRule F a d h f)
    (B : ProjectionRule F b e h g)
    (pa : ∀ J : Ideal (𝓞 K), J ≠ ⊥ → J.IsPrincipal)
    (pb : ∀ J : Ideal (𝓞 L), J ≠ ⊥ → J.IsPrincipal)
    {p r : ℕ} (hp : p.Prime) (pos : 0 < r)
    (size : absNorm (I:Ideal (𝓞 F)) = p^r)
    (ca : Adjusts a d (p^r)) (cb : Adjusts b e (p^r))
    (cop : IsCoprime ((p^r:ℕ):ℤ) h)
    (pair : Compatible d e f g p) (higher : 2 ≤ r → Aligned d e f g p) :
    Paired (F:=F) a b d e h f g I 0 := by
  obtain ⟨x,hx,nx⟩ := projectedGenerator I A pa size ca cop
  obtain ⟨y,hy,ny⟩ := projectedGenerator I B pb size cb cop
  exact ⟨x,y,hx,hy,powerTransfer hp pos A.rules B.rules hx.1
    (by rw [nx,Nat.cast_pow]) (nx.trans ny.symm) pair higher⟩

end Adynatos.Pure
