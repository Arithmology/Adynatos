import Outside
import InverseIdeal
import CubicWitness

namespace Check.Principal
set_option maxHeartbeats 2400000
set_option maxRecDepth 60000
open Adynatos.LocalNorm Adynatos.ClassCoverage NumberField Ideal
open scoped nonZeroDivisors
variable {K L F : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F] [Algebra K F] [Algebra L F]
local notation "I₀" => (Ideal (𝓞 F))⁰

def inverseMarked (E : Tower K L F) (I : I₀) :=
    ∃ J, marked E J 0 ∧ ClassGroup.mk0 J = (ClassGroup.mk0 I)⁻¹

theorem candidate (E : Tower K L F) (I : I₀) (prime : (I:Ideal (𝓞 F)).IsPrime)
    {p k q n : ℕ} (hp : p.Prime) (mem : (p:𝓞 F) ∈ (I:Ideal (𝓞 F)))
    (x : 𝓞 F) (hx : x ∈ (I:Ideal (𝓞 F)))
    (norm : absNorm (span {x}) = p^k*q^n)
    (test : (¬ p ∣ q^n) ∧ q.Prime ∧ 0 < n ∧ q^n ≤ 599 ∧ ¬q ∣ 15)
    (degree : k = 1 ∨ (k = 2 ∧ ∀ g : 𝓞 F →+* ZMod p, g x ≠ 0)) : inverseMarked E I := by
  obtain ⟨cop,hq,pos,le,ex⟩ := test
  obtain ⟨J,size,eq⟩ := inverseNorm hp I prime mem x hx norm cop degree
  exact ⟨J,outside E J hq pos size le ex,eq⟩

/-- Modulo 5 a root of X³ - 2 satisfies the linear or quadratic factor.
The quadratic factor has no root in the prime field. -/
theorem above5 (E : Tower K L F) (link : Linked E) (I : I₀)
    (prime : (I:Ideal (𝓞 F)).IsPrime) (mem : (5:𝓞 F) ∈ (I:Ideal (𝓞 F))) : inverseMarked E I := by
  let A := (I:Ideal (𝓞 F))
  let a := algebraMap (𝓞 K) (𝓞 F) E.a
  have bridge : algebraMap (𝓞 F) F a = algebraMap K F (E.a:K) := rfl
  have ha := aRel E.baseA E.a E.rootA
  have cube : a^3 = 2 := by rw [← map_pow,ha,map_ofNat]
  obtain ⟨c,hc,_⟩ := link
  have cube' : c^3 = 5 := by
    apply RingOfIntegers.ext
    simp only [map_pow,map_ofNat]
    change (c:F)^3 = 5
    rw [hc,E.overA.rel]
    norm_num [map_ofNat]
  have cm : c ∈ A := prime.mem_of_pow_mem 3 (by rw [cube'];exact mem)
  have both : (a+2)*(a^2-2*a-1) ∈ A := by
    rw [show (a+2)*(a^2-2*a-1) = -(a*5) by linear_combination cube]
    exact A.neg_mem (A.mul_mem_left _ mem)
  rcases prime.mem_or_mem both with m|m
  · refine candidate E I prime (p:=5) (k:=1) (q:=457) (n:=1) (by decide)
      mem (c-(a+2)) (A.sub_mem cm m) ?_ (by decide) (Or.inl rfl)
    change absNorm _ = Int.natAbs (-2285)
    refine towerNorm E.baseA E.overA _ (d:=1) (a:= -(E.a:K)-2) (b:=1) (c:=0)
      (i:= -5) (j:= -12) (k:= -6) (by decide) ?_ ?_ (by norm_num [form])
    · simp [CubicBasis.vec,E.overA.one,Algebra.smul_def,bridge,hc,map_ofNat]
      ring
    · have h : (E.a:K)^3 = 2 := by rw [← map_pow,ha,map_ofNat]
      simp [CubicBasis.vec,E.baseA.one,E.baseA.square,Algebra.smul_def,← E.rootA,form]
      linear_combination -h
  · refine candidate E I prime (p:=5) (k:=2) (q:=311) (n:=1) (by decide)
      mem (a^2-2*a-1+(a-a^2)*c) (A.add_mem m (A.mul_mem_left _ cm)) ?_ (by decide)
      (Or.inr ⟨rfl,?_⟩)
    · change absNorm _ = Int.natAbs (-7775)
      refine towerNorm E.baseA E.overA _ (d:=1) (a:=(E.a:K)^2-2*E.a-1)
        (b:=(E.a:K)-(E.a:K)^2) (c:=0) (i:=1) (j:= -18) (k:=9) (by decide) ?_ ?_
        (by norm_num [form])
      · simp [CubicBasis.vec,E.overA.one,Algebra.smul_def,bridge,hc,map_ofNat]
      · have h : (E.a:K)^3 = 2 := by rw [← map_pow,ha,map_ofNat]
        simp [CubicBasis.vec,E.baseA.one,E.baseA.square,Algebra.smul_def,← E.rootA,form]
        linear_combination (1-6*(E.a:K)+9*(E.a:K)^2-4*(E.a:K)^3)*h
    · intro g
      have zero : g c = 0 := by
        apply (by decide : ∀ i : ZMod 5, i^3 = 0 → i = 0)
        rw [← map_pow,cube',map_ofNat]
        decide
      simp only [map_add,map_sub,map_mul,map_one,map_ofNat,map_pow,zero,mul_zero,add_zero]
      exact (by decide : ∀ i : ZMod 5, i^2-2*i-1 ≠ 0) (g a)

/-- For r = wt the element s = r²/3 is integral. Both r and s vanish
above 3. This gives a second witness when w has residue 1. -/
theorem auxiliary (E : Tower K L F) :
    ∃ t s : 𝓞 F, (t:F) = E.overW.basis 1 ∧
      let w := algebraMap (𝓞 L) (𝓞 F) E.w
      (3*s = (w*t)^2 ∧ s^3 = 9*s^2-3*s+3 ∧ w ∣ t^3) := by
  let w := algebraMap (𝓞 L) (𝓞 F) E.w
  let v := algebraMap (𝓞 L) (𝓞 F) (V E.w)
  have wv : w^2*v = 3 := by
    have e : E.w^2 * V E.w = 3 := by
      unfold V
      linear_combination -(E.w-1)*(wRel E.baseW E.w E.rootW)
    rw [← map_pow,← map_mul,e,map_ofNat]
  let z := E.overW.basis 1
  have rel : z^3 = ((w*v:𝓞 F):F)*z^2 + ((w*(w*v^2):𝓞 F):F)*z + ((w*v^2:𝓞 F):F) := by
    have h := E.overW.rel
    rw [E.overW.square] at h
    simp only [map_mul,map_neg,map_pow,mul_neg,neg_mul,sub_neg_eq_add] at h ⊢
    exact h
  let t : 𝓞 F := ⟨z,integralCubic _ _ _ z rel⟩
  have ht : t^3 = w*v*t^2 + w*(w*v^2)*t + w*v^2 := by
    apply RingOfIntegers.ext
    simp only [map_pow,map_add,map_mul] at rel ⊢
    exact rel
  let r := w*t
  have hr : r^3 = 3*r^2 + 9*r + 9 := by
    unfold r
    linear_combination w^3*ht + ((w*t)^2 + (w^2*v+3)*(w*t+1))*wv
  have h : (r:F)^3 = 3*(r:F)^2 + 9*r + 9 := by
    rw [← map_pow,hr]
    simp only [map_add,map_mul,map_ofNat,map_pow]
  let y := (r:F)^2/3
  have hy : y^3 = ((9:𝓞 F):F)*y^2 + ((-3:𝓞 F):F)*y + ((3:𝓞 F):F) := by
    simp only [map_ofNat,map_neg,y]
    linear_combination ((r:F)^3+3*(r:F)^2-9*r+9)*h/27
  let s : 𝓞 F := ⟨y,integralCubic _ _ _ y hy⟩
  refine ⟨t,s,rfl,?_,?_,⟨v*t^2+w*v^2*t+v^2,by linear_combination ht⟩⟩
  · apply RingOfIntegers.ext
    simp only [map_mul,map_ofNat,map_pow]
    change 3*y = (r:F)^2
    unfold y
    ring
  · apply RingOfIntegers.ext
    simp only [map_pow,map_add,map_mul,map_ofNat,map_sub]
    simp only [map_ofNat,map_neg] at hy
    change y^3 = 9*y^2-3*y+3
    linear_combination hy

theorem above3 (E : Tower K L F) (I : I₀)
    (prime : (I:Ideal (𝓞 F)).IsPrime) (mem : (3:𝓞 F) ∈ (I:Ideal (𝓞 F))) : inverseMarked E I := by
  let A := (I:Ideal (𝓞 F))
  let w := algebraMap (𝓞 L) (𝓞 F) E.w
  have bridge : algebraMap (𝓞 F) F w = algebraMap L F (E.w:L) := rfl
  have hw := wRel E.baseW E.w E.rootW
  have cube : w^3 = w^2 + 3*w + 3 := by
    rw [← map_pow,hw,map_add,map_add,map_pow,map_mul,map_ofNat]
  have h : (E.w:L)^3 = (E.w:L)^2 + 3*(E.w:L) + 3 := by
    rw [← map_pow,hw,map_add,map_add,map_pow,map_mul,map_ofNat]
  obtain ⟨t,s,ht,hs,eq,div⟩ := auxiliary E
  change 3*s = (w*t)^2 at hs
  have both : w^2*(w-1) ∈ A := by
    rw [show w^2*(w-1) = (w+1)*3 by linear_combination cube]
    exact A.mul_mem_left _ mem
  rcases prime.mem_or_mem both with m|m
  · have wm := prime.mem_of_pow_mem 2 m
    have tm : t ∈ A := prime.mem_of_pow_mem 3 (A.mem_of_dvd div wm)
    refine candidate E I prime (p:=3) (k:=1) (q:=2) (n:=8) (by decide)
      mem (t-w) (A.sub_mem tm wm) ?_ (by decide) (Or.inl rfl)
    change absNorm _ = Int.natAbs (-768)
    refine towerNorm E.baseW E.overW _ (d:=1) (a:= -(E.w:L)) (b:=1) (c:=0)
      (i:= -12) (j:= -8) (k:=4) (by decide) ?_ ?_ (by norm_num [form])
    · simp [CubicBasis.vec,E.overW.one,Algebra.smul_def,bridge,ht]
      ring
    · simp [CubicBasis.vec,E.baseW.one,E.baseW.square,Algebra.smul_def,← E.rootW,form,V,map_ofNat]
      linear_combination (-4-3*(E.w:L)^3+(E.w:L)^4)*h
  · have sm : s ∈ A := by
      apply prime.mem_of_pow_mem 3
      rw [eq,show 9*s^2-3*s+3 = (3*s^2-s+1)*3 by ring]
      exact A.mul_mem_left _ mem
    have rm : w*t ∈ A := prime.mem_of_pow_mem 2 (hs ▸ A.mul_mem_right s mem)
    let x := w-2*(w*t)-1+s
    have xm : x ∈ A := by
      rw [show x = (w-1)-2*(w*t)+s by unfold x;ring]
      exact A.add_mem (A.sub_mem m (A.mul_mem_left _ rm)) sm
    refine candidate E I prime (p:=3) (k:=1) (q:=11) (n:=2) (by decide)
      mem x xm ?_ (by decide) (Or.inl rfl)
    change absNorm _ = Int.natAbs 363
    refine towerNorm E.baseW E.overW _ (d:=3) (a:=3*((E.w:L)-1)) (b:= -6*E.w)
      (c:=(E.w:L)^2) (i:= -13) (j:=3) (k:=1) (by decide) ?_ ?_ (by norm_num [form])
    · have h3 := congrArg (algebraMap (𝓞 F) F) hs
      simp only [map_mul,map_pow,map_ofNat,bridge,ht] at h3
      simp [CubicBasis.vec,E.overW.one,E.overW.square,Algebra.smul_def,x,bridge,ht,map_ofNat]
      linear_combination -h3
    · simp [CubicBasis.vec,E.baseW.one,E.baseW.square,Algebra.smul_def,← E.rootW,form,V,map_ofNat]
      let z := (E.w:L)
      linear_combination (-108+108*z-117*z^3+279*z^4+336*z^5-298*z^6-197*z^7+
        96*z^8-79*z^9-65*z^10+78*z^11+8*z^12-17*z^13+3*z^14)*h

theorem exceptionalCoverage (E : Tower K L F) (link : Linked E) : exceptionalClasses E := by
  intro I prime _ mem
  have good : inverseMarked E I := mem.elim (above3 E I prime) (above5 E link I prime)
  obtain ⟨J,hj,eq⟩ := good
  exact ⟨J,hj,Or.inr eq⟩

end Check.Principal
