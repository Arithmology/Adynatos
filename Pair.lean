import SquareCube
namespace Adynatos

theorem pairReduction {a b : ℕ} {k d σ : ℤ}
    (he : σ^2=1 ∧ (a:ℤ)=3*σ*d ∧ (b:ℤ)=(σ*d)^3-4*σ*k)
    (denied : ∀ u w : ℤ, (a:ℤ)*w^2+b ≠ 4*u^3) :
    ∀ x y z : ℤ, x+y=d → x^3+y^3+z^3 ≠ k := by
  intro x y z hd eq
  apply denied (-σ*z) (x-y)
  rw [he.2.1,he.2.2,←hd]
  linear_combination 4*σ*eq + σ*((x+y)^3+4*z^3)*he.1

end Adynatos
