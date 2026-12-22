import SurfaceClass

namespace Check.Surface
open Adynatos.Pure Adynatos.LocalNorm NumberField Ideal Module
open scoped nonZeroDivisors
variable {K L F : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F] [Algebra K F] [Algebra L F]

theorem kills (E : Tower K L F) (I : ↥(nonZeroDivisors (Ideal (𝓞 F)))) (v : ZMod 3)
    (w : marked E I v) (hi : ClassGroup.mk0 I = 1) : v = 0 := by
  obtain ⟨x,y,hx,hy,rfl⟩ := w
  exact principal E I _ ⟨y,x,hy,hx,add_comm _ _⟩ hi

/-- All rational primes outside the conductor, with no bound on size. -/
theorem compatible (E : Tower K L F) (p : ℕ) (hp : p.Prime) (ex : ¬p ∣ 3) :
    Compatible 6 2 six two p := by
  by_cases small : p ≤ 388
  · exact verifyPairs _ _ paired hp ex small
  have : Fact p.Prime := ⟨hp⟩
  have nonzero (n : ℕ) (pos : 0 < n) (le : n ≤ 6) : (n:ZMod p) ≠ 0 := by
    intro e
    have := Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff n p).mp e)
    omega
  have twoNZ : ((2:ℤ):ZMod p) ≠ 0 := by simpa using nonzero 2 (by decide) (by decide)
  have sixNZ : ((6:ℤ):ZMod p) ≠ 0 := by simpa using nonzero 6 (by decide) (by decide)
  have good : (3:ZMod p) ≠ 0 := by simpa using nonzero 3 (by decide) (by decide)
  have cop : IsCoprime (p:ℤ) 3 := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact hp.coprime_iff_not_dvd.mpr ex
  have linearA := generatorsOfPrincipal E.A.basis E.a E.A.root
    (principalTwo E.A) (E.A.adjusts _) good twoNZ
  have linearB := generatorsOfPrincipal E.B.basis E.b E.B.root
    (principalSix E.B) (E.B.adjusts _) good sixNZ
  intro t ht
  obtain ⟨w,nw,ew⟩ := linearB t ht
  refine ⟨w,nw,ew,?_⟩
  intro s hs
  obtain ⟨v,nv,ev⟩ := linearA s hs
  obtain ⟨φ,fa,fb⟩ := commonRoot (m:=3) E.A.basis ⟨E.C.basis,E.C.one,E.C.square,by simpa using E.C.rel⟩ E.a E.A.root E.c E.root E.b E.link
    hs ht good twoNZ (by simpa using good)
  let A := E.A.rule twoRules
  let B := E.B.rule sixRules
  exact ⟨v,nv,ev,transferWith B A (kills E) (fieldSize E) (cover E)
    (atRoot B φ fb nw ew cop) (atRoot A φ fa nv ev cop)⟩

/-- Universal in the two norm arguments. No surface equation occurs here. -/
theorem cancellation {x y : T ℤ} (nz : N 6 x ≠ 0) (cop : IsCoprime (N 6 x) 3)
    (simple : Simple 6 x) (eq : N 6 x = N 2 y) : six x + two y = 0 := by
  apply realize
  intro K L F _ _ _ _ _ _ _ _ E
  refine transfer sixRules twoRules nz cop simple eq ?_
  intro p hp dv
  apply compatible E p hp
  intro h
  have dp : (p:ℤ) ∣ 3 := by exact_mod_cast h
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (cop.isUnit_of_dvd' dv dp)

end Check.Surface
