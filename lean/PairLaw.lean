import PairedNorm

/-! A law on arbitrary elements of two cubic orders can be used without
knowing the polynomial that produced those elements. -/
namespace Adynatos.Pure
namespace PairLaw

def Cancels (d e h : ℤ) (m : ℕ) (read : T (ZMod m) → T (ZMod m) → ZMod 3) : Prop :=
  ∀ x y, N d x ≠ 0 → IsCoprime (N d x) h → Simple d x → N d x = N e y →
    read (red m x) (red m y) = 0

/-- Two explicit integer combinations certify coprimality and primitivity
at every prime. The shared signed norm is checked before reducing it. -/
theorem exclude {d e h : ℤ} {m : ℕ} {read : T (ZMod m) → T (ZMod m) → ZMod 3}
    (law : Cancels d e h m read) (x y w : T ℤ) (u v : ℤ)
    (bound : 1 < h) (cop : u*N d x+v*h=1)
    (prim : w.a*(adj d x).a+w.b*(adj d x).b+w.c*(adj d x).c=1)
    (same : N d x = N e y)
    (conflict : N (d:ZMod m) (red m x) = N (e:ZMod m) (red m y) →
      read (red m x) (red m y) ≠ 0) : False := by
  have nz : N d x ≠ 0 := by
    intro z
    rw [z,mul_zero,zero_add] at cop
    have unit : IsUnit h := isUnit_of_dvd_one ⟨v,by rw [mul_comm,cop]⟩
    rw [Int.isUnit_iff] at unit
    omega
  have simple : Simple d x := by
    intro p hp hx
    obtain ⟨z,hz⟩ := extract hx
    rw [hz] at prim
    apply (Nat.prime_iff_prime_int.mp hp).not_isUnit
    apply isUnit_of_dvd_one
    refine ⟨w.a*z.a+w.b*z.b+w.c*z.c,?_⟩
    simp only [sc] at prim
    linear_combination -prim
  exact conflict (by rw [← redN,← redN,same])
    (law x y nz ⟨u,v,cop⟩ simple same)

end PairLaw
end Adynatos.Pure
