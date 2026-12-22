import Digits
import CubicIndex

namespace Check.Principal

open NumberField Adynatos.Pure Adynatos.LocalNorm
variable {K : Type*} [Field K] [NumberField K]
variable {s t u : ℤ}

private theorem fromBasis (B : CubicBasis ℚ K s t u) (a : 𝓞 K) (ha : (a:K) = B.basis 1)
    (test : IndexTest s t u) (x : 𝓞 K) : ∃ z, evaluate a z = x := by
  have int : IsIntegral ℤ (B.basis 1) := by rw [← ha];exact a.property
  obtain ⟨i,j,k,h⟩ := integralCoordinates B int test x
  refine ⟨⟨i,j,k⟩,RingOfIntegers.ext ?_⟩
  rw [← h]
  simp [CubicBasis.vec,B.one,B.square,Algebra.smul_def,evaluate,ha]

private theorem normValue {s t u : ℚ} (B : CubicBasis ℚ K s t u)
    (a : 𝓞 K) (ha : (a:K) = B.basis 1) (z : T ℤ) :
    ((Algebra.norm ℤ (evaluate a z)):ℚ) = form s t u z.a z.b z.c := by
  rw [Algebra.coe_norm_int,← B.norm_vec]
  congr 1
  simp [CubicBasis.vec,B.one,B.square,Algebra.smul_def,evaluate,ha]

lemma normLeft (B : CubicBasis ℚ K 0 0 2) (a : 𝓞 K) (ha : (a:K) = B.basis 1)
    (z : T ℤ) : Algebra.norm ℤ (evaluate a z) = N 2 z := by
  apply Int.cast_injective (α := ℚ)
  rw [normValue B a ha]
  simp [N,form]
  ring

def fromB (z : T ℤ) : T ℤ := ⟨z.a-2*z.b+z.c,-z.b+4*z.c,z.b-z.c⟩

omit [NumberField K] in
lemma translate (w : 𝓞 K) (hw : w^3 = w^2 + 3*w + 3) (z : T ℤ) :
    evaluate (w^2-w-2) z = evaluate w (fromB z) := by
  simp only [fromB,evaluate]
  push_cast
  linear_combination z.c*(w-1)*hw

lemma normRight (B : CubicBasis ℚ K 1 (-3) 3) (w : 𝓞 K) (hw : (w:K) = B.basis 1)
    (z : T ℤ) : Algebra.norm ℤ (evaluate (w^2-w-2) z) = N 10 z := by
  apply Int.cast_injective (α := ℚ)
  rw [translate w (wRel B w hw),normValue B w hw]
  simp [N,form,fromB]
  ring

theorem unitsLeft (idx : IndexTest 0 0 2) (B : CubicBasis ℚ K 0 0 2)
    (a : 𝓞 K) (ha : (a:K) = B.basis 1) (x : (𝓞 K)ˣ) :
    ∃ z, evaluate a z = (x:𝓞 K)^2 := by
  let D : CubicBasis ℚ K ((0:ℤ):ℚ) ((0:ℤ):ℚ) ((2:ℤ):ℚ) :=
    ⟨B.basis,B.one,B.square,by simpa using B.rel⟩
  exact fromBasis D a ha idx _

theorem unitsRight (idx : IndexTest 1 (-3) 3) (B : CubicBasis ℚ K 1 (-3) 3)
    (w : 𝓞 K) (hw : (w:K) = B.basis 1) (x : (𝓞 K)ˣ) :
    ∃ z, evaluate (w^2-w-2) z = (x:𝓞 K)^2 := by
  let D : CubicBasis ℚ K ((1:ℤ):ℚ) (((-3):ℤ):ℚ) ((3:ℤ):ℚ) :=
    ⟨B.basis,B.one,B.square,by simpa using B.rel⟩
  obtain ⟨⟨i,j,k⟩,e⟩ := fromBasis D w hw idx x
  have rel := wRel B w hw
  have nz : IsUnit (form 1 (-3) 3 i j k) := by
    have H := normValue B w hw ⟨i,j,k⟩
    rw [e] at H
    have h : Algebra.norm ℤ (x:𝓞 K) = form 1 (-3) 3 i j k := by
      apply Int.cast_injective (α := ℚ)
      unfold form at H ⊢
      push_cast
      norm_num at H ⊢; exact H
    rw [← h]
    exact x.isUnit.map _
  have ok : ∀ a b c : ZMod 3, form 1 (-3) 3 a b c ≠ 0 → (b+c)*(2*a+b+c)=0 :=
    by decide +kernel
  have test := ok i j k (by
    have h : ((form 1 (-3) 3 i j k:ℤ):ZMod 3) ≠ 0 := (nz.map (Int.castRingHom (ZMod 3))).ne_zero
    unfold form at h ⊢
    push_cast at h
    exact h)
  have dvd : (3:ℤ) ∣ (j+k)*(2*i+j+k) := by
    change ((3:ℕ):ℤ) ∣ (j+k)*(2*i+j+k)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact test
  obtain ⟨r,hr⟩ := dvd
  let l := r+2*j*k+3*k^2
  let m := j^2+2*i*k+2*j*k+4*k^2+l
  let n := i^2+6*j*k+3*k^2+2*m-l
  refine ⟨⟨n,m,l⟩,?_⟩
  rw [translate w rel, ← e]
  simp only [fromB, evaluate, n, m, l]
  push_cast
  have hr' := congrArg (Int.castRingHom (𝓞 K)) hr
  simp only [map_add,map_mul,map_ofNat,Int.coe_castRingHom] at hr'
  linear_combination -(k^2*w + 2*j*k + k^2)*rel - w*hr'

end Check.Principal
