import Principal
import NormValues
import OrderProjection

namespace Check.Principal

section Five
variable {R : Type*} [CommRing R] [IsDomain R] [CharP R 5]

lemma five (a : R) (ha : a^2 = 2*a+1) (A B : ZMod 5)
    (h : let f := ZMod.castHom (dvd_refl 5) R
         f A + f B*a = 0 ∨ (f A + f B*a)^8 = 1) : B = 0 ∨ A+B = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f := ZMod.castHom (dvd_refl 5) R
  let z := f A + f B*a
  have two : (2:R) ≠ 0 := by
    have H : (5:R) = 0 := by simpa using CharP.cast_eq_zero R 5
    intro e
    apply one_ne_zero (α := R)
    linear_combination H - 2*e
  have an : 1-a ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e] at ha
    apply two
    linear_combination -ha
  have aa : a^5 = 2-a := by
    have h5 : (5:R) = 0 := by simpa using CharP.cast_eq_zero R 5
    linear_combination (a^3+2*a^2+5*a+12)*ha + (6*a+2)*h5
  have pow (x : ZMod 5) : (f x)^5 = f x := by
    rw [← map_pow, show x^5 = x from by simp]
  have fr : z^5 = f A + f B*(2-a) := by
    unfold z
    rw [add_pow_char, mul_pow, pow, pow, aa]
  have alt : z^5 = z ∨ z^5 = -z := by
    rcases h with e|e
    · left
      change z = 0 at e
      simp [e]
    have r : (z^4)^2 = (1:R)^2 := by rw [← pow_mul, one_pow];exact e
    rw [show (5:ℕ) = 4+1 from rfl, pow_succ]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp r with k|k <;> simp [k]
  rcases alt with eq|eq
  · rw [fr] at eq
    unfold z at eq
    have van : 2 * f B * (1-a) = 0 := by linear_combination eq
    have zero := (mul_eq_zero.mp ((mul_eq_zero.mp van).resolve_right an)).resolve_left two
    exact Or.inl (f.injective (by simpa using zero))
  · rw [fr] at eq
    unfold z at eq
    have van : 2 * f (A+B) = 0 := by rw [map_add]; linear_combination eq
    have zero := (mul_eq_zero.mp van).resolve_left two
    exact Or.inr (f.injective (by simpa using zero))
end Five

section Three
variable {R : Type*} [CommRing R] [CharP R 3]

lemma three (w : R) (hn : w ≠ 0) (hw : w^2 = 0) (A B : ZMod 3)
    (h : let f := ZMod.castHom (dvd_refl 3) R
         ∃ r : ZMod 3, (f A + f B*w)^2 = f r) : A*B = 0 := by
  let f := ZMod.castHom (dvd_refl 3) R
  have kill (x : ZMod 3) (e : f x * w = 0) : x = 0 := by
    by_contra xnz
    exact hn (((isUnit_iff_ne_zero.mpr xnz).map f).mul_right_eq_zero.mp e)
  obtain ⟨r,h⟩ := h
  change (f A + f B*w)^2 = f r at h
  rw [add_sq,mul_pow,hw,mul_zero,add_zero] at h
  have eq : A^2-r = 0 := by
    apply kill
    rw [map_sub,map_pow]
    linear_combination w*h - 2*f A*f B*hw
  have vanish : f (2*(A*B)) * w = 0 := by
    have HH := congrArg f eq
    rw [map_sub,map_pow,map_zero] at HH
    rw [map_mul,map_mul,map_ofNat]
    linear_combination h - HH
  exact (mul_eq_zero.mp (kill _ vanish)).resolve_left (by decide)
end Three

open Adynatos.Pure Adynatos.LocalNorm NumberField Ideal
variable {K F : Type*} [Field K] [NumberField K] [Field F] [Algebra K F]

theorem leftZero (B : CubicBasis ℚ K 0 0 2) (a : 𝓞 K) (ha : (a : K) = B.basis 1)
    (C : CubicBasis K F 0 0 5) (z : T ℤ)
    (x : F) (hx : Algebra.norm K x = (evaluate a z:K)) : left z = 0 := by
  obtain ⟨hp, _, _, e⟩ := aboveFive B a ha
  let I := span ({P a} : Set (𝓞 K))
  let f := Ideal.Quotient.mk I
  have : IsDomain (𝓞 K ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).mpr
    (Ideal.isPrime_of_prime (prime_span_singleton_iff.mpr hp))
  have pi : f (P a) = 0 := Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)
  have : CharP (𝓞 K ⧸ I) 5 := by
    apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr
    have h := congrArg f e
    rw [map_mul,pi,zero_mul,map_ofNat] at h
    simpa using h.symm
  have sq : (f a)^2 = 2*f a + 1 := by
    unfold P at pi
    simp only [map_sub,map_add,map_one,map_mul,map_ofNat,map_pow] at pi
    linear_combination -pi
  have one : f (evaluate a z) = 0 ∨ (f (evaluate a z))^8 = 1 := by
    by_cases hn : P a ∣ evaluate a z
    · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr hn))
    have H := leftPower B a ha C hn x hx
    right
    rw [← map_pow, ← map_one f]
    exact (Ideal.Quotient.eq (I := I)).mpr (mem_span_singleton.mpr H)
  unfold left plane
  apply ite_eq_left
  apply five _ sq
  dsimp only
  unfold evaluate at one
  simp only [map_add,map_intCast,map_mul,map_pow,map_ofNat,sq] at one ⊢
  rw [show (z.a:𝓞 K ⧸ I) + z.c + (z.b + 2*z.c)*f a =
    z.a + z.b*f a + z.c*(2*f a + 1) by ring]
  exact one


theorem rightZero (B : CubicBasis ℚ K 1 (-3) 3) (w : 𝓞 K) (hw : (w : K) = B.basis 1)
    (C : CubicBasis K F (↑(w*V w)) (↑(w*(-(w*V w^2)))) (↑(w*V w^2)))
    (z : T ℤ)
    (x : F) (hx : Algebra.norm K x = (evaluate (w^2-w-2) z:K)) : right z = 0 := by
  obtain ⟨hp,_,_,_⟩ := aboveThree B w hw
  have pw := wRel B w hw
  have th : (3:𝓞 K) = w^2*V w := by
    unfold V
    linear_combination (w-1)*pw
  let I := span ({w^2} : Set (𝓞 K))
  let f := Ideal.Quotient.mk I
  have sq : (f w)^2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)
  have nz : f w ≠ 0 := by
    intro bad
    have d : w^2 ∣ w := mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp bad)
    rw [pow_two] at d
    exact hp.not_isUnit (isUnit_of_dvd_one
      ((mul_dvd_mul_iff_left hp.ne_zero).mp (by rwa [mul_one])))
  have : Nontrivial (𝓞 K ⧸ I) := ⟨_,_,nz⟩
  have zero : (3:𝓞 K ⧸ I) = 0 := by
    have e := congrArg f th
    rwa [map_ofNat,map_mul,map_pow,sq,zero_mul] at e
  have : CharP (𝓞 K ⧸ I) 3 := by
    apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr
    simpa using zero
  let g := ZMod.castHom (dvd_refl 3) (𝓞 K ⧸ I)
  have one : ∃ r : ZMod 3, (f (evaluate (w^2-w-2) z))^2 = g r := by
    by_cases hn : w ∣ evaluate (w^2-w-2) z
    · refine ⟨0, ?_⟩
      rw [map_zero, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr (pow_dvd_pow_of_dvd hn 2))
    have H := rightPower B w hw C hn x hx
    refine ⟨1, ?_⟩
    rw [map_one]
    rw [← map_pow, ← map_one f]
    exact (Ideal.Quotient.eq (I := I)).mpr (mem_span_singleton.mpr H)
  unfold right
  apply three (-f w) (neg_ne_zero.mpr nz) (by rwa [neg_sq])
  dsimp only
  obtain ⟨r,one⟩ := one
  refine ⟨r, ?_⟩
  unfold evaluate at one
  have ev : f (w^2-w-2) = 1-f w := by
    rw [map_sub,map_sub,map_ofNat,map_pow,sq]
    linear_combination -zero
  have ev2 : (1-f w)^2 = 1+f w := by
    linear_combination sq - f w * zero
  rw [map_add,map_add,map_mul,map_mul,map_pow,ev,ev2] at one
  simp only [map_add,map_intCast,map_sub] at one ⊢
  convert one using 2
  ring

end Check.Principal
