import PrimeTransfer
import IdealProjection

namespace Check.Principal
open Adynatos.Pure NumberField

variable {K L F : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F] [Algebra K F] [Algebra L F]

/-- Fix the embeddings. In the application b = a*c, with a³=2 and c³=5. -/
def Linked (E : Tower K L F) :=
  ∃ c : 𝓞 F, (c:F) = E.overA.basis 1 ∧
    algebraMap (𝓞 L) (𝓞 F) (E.w^2-E.w-2) = algebraMap (𝓞 K) (𝓞 F) E.a * c

def Single (d : ℤ) := ∀ p : ℕ, p.Prime → 5 < p → RootGenerators d p

private theorem nonzero {p : ℕ} [Fact p.Prime] {n : ℕ} (pos : 0 < n) (lt : n < p) :
    (n:ZMod p) ≠ 0 := by
  intro h
  exact (not_le_of_gt lt) (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff _ _).mp h))

theorem joint (E : Tower K L F) (link : Linked E)
    (size : minkowskiNormBound F < (599:ℝ)+1) (table : covered E 599)
    {p : ℕ} (hp : p.Prime) (lt : 5 < p)
    (first : RootGenerators 2 p) (second : RootGenerators 10 p) :
    Compatible 2 10 left right p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,hc,hb⟩ := link
  have small : (3:ZMod p) ≠ 0 := by simpa using nonzero (n:=3) (by decide) (by omega : 3 < p)
  have two : ((2:ℤ):ZMod p) ≠ 0 := by simpa using nonzero (n:=2) (by decide) (by omega : 2 < p)
  have five : ((5:ℤ):ZMod p) ≠ 0 := by simpa using nonzero (n:=5) (by decide) lt
  have cop : IsCoprime (p:ℤ) 15 := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    change Nat.Coprime p (3*5)
    rw [Nat.coprime_mul_iff_right]
    exact ⟨hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),
           hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) lt)⟩
  exact compatibleOfGenerators (d := 2) (m := 5) (h := 15) (n := 599)
    (leftRule E.baseA E.a E.rootA E.overA)
    (rightRule E.baseW E.w E.rootW E.overW)
    E.baseA ⟨E.overA.basis,E.overA.one,E.overA.square,by simpa using E.overA.rel⟩
    E.rootA c hc hb size table small two five cop first second

theorem sufficient (E : Tower K L F) (link : Linked E)
    (size : minkowskiNormBound F < (599:ℝ)+1) (table : covered E 599)
    (first : Single 2) (second : Single 10)
    {q x y z : ℤ} {u : T ℤ} (hq : q%9 = 8) (nu : N 10 u = q)
    (conflict : 1 + right u ≠ 0) (eq : 125*x^3 + 5*q*y^3 + 4*q*z^3 = 2) : False := by
  have small : pairedTable 2 10 left right 15 5 [(2,0,⟨-6,1,3⟩)] [(2,0,⟨-2,1,0⟩)] = true :=
    by decide +kernel
  obtain ⟨p,hp,lt,_,bad⟩ := largePrime small hq nu conflict eq
  exact bad (joint E link size table hp lt (first p hp lt) (second p hp lt))

end Check.Principal
