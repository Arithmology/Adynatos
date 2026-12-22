import NormValues

namespace Adynatos.Pure
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

def proj (y z : ℤ) : T ℤ := ⟨4*z+5*y,2*z+2*y,z+y⟩

private lemma residues (q x y z : ℤ) (hq : q%9 = 8)
    (eq : 125*x^3 + 5*q*y^3 + 4*q*z^3 = 2) :
    x%3 = 2 ∧ y%3 = 2 ∧ z%3 = 1 := by
  have check : ∀ a b c : Fin 9, (125*(a.val:ℤ)^3 + 5*8*(b.val:ℤ)^3 +
        4*8*(c.val:ℤ)^3)%9 = 2 → a.val%3=2 ∧ b.val%3=2 ∧ c.val%3=1 := by decide +kernel
  let r (a : ℤ) : Fin 9 := ⟨(a%9).toNat,by omega⟩
  have e : (125*((r x).val:ℤ)^3 + 5*8*((r y).val:ℤ)^3 +
        4*8*((r z).val:ℤ)^3)%9 = 2 := by
    have reduce (u : ℤ) : ((r u).val:ℤ) = u%9 := by dsimp [r];omega
    rw [reduce,reduce,reduce]
    have m (a : ℤ) : a%9 ≡ a [ZMOD 9] := Int.emod_emod _ _
    have c := m q
    rw [hq] at c
    have H := ((((m x).pow 3).mul_left 125).add ((c.mul_left 5).mul ((m y).pow 3))).add
      ((c.mul_left 4).mul ((m z).pow 3))
    rw [eq] at H
    exact H
  have h := check _ _ _ e
  dsimp [r] at h
  omega

theorem projection {q x y z : ℤ} {u : T ℤ} (hq : q%9 = 8) (nu : N 10 u = q)
    (eq : 125*x^3 + 5*q*y^3 + 4*q*z^3 = 2) :
    let a : T ℤ := ⟨5*x,-1,0⟩
    let b := mul 10 (sc (-1) u) (proj y z)
    Simple 2 a ∧ N 2 a = N 10 b ∧ N 2 a ≠ 0 ∧ IsCoprime (N 2 a) 15 ∧
      left a = 1 ∧ right b = right u := by
  obtain ⟨hx,hy,hz⟩ := residues q x y z hq eq
  let a : T ℤ := ⟨5*x,-1,0⟩
  let b := mul 10 (sc (-1) u) (proj y z)
  have simple : Simple 2 a := by
    intro p hp h
    have : Fact p.Prime := ⟨hp⟩
    have c := congrArg T.c h
    simp [red,adj,a,emb] at c
  have norm : N 2 a = 125*x^3-2 := by simp [a,N];ring
  have same : N 2 a = N 10 b := by
    unfold b
    rw [norm,mulNorm,normSc,nu]
    simp only [N,proj]
    linear_combination eq
  have xt : ∃ t, x = 3*t+2 := ⟨x/3,by omega⟩
  obtain ⟨t,xt⟩ := xt
  have bez : 2*N 2 a + (-450*t^3-900*t^2-600*t-133)*15 = 1 := by
    rw [norm,xt]; ring
  have cop : IsCoprime (N 2 a) 15 := ⟨_,_,bez⟩
  have nz : N 2 a ≠ 0 := by intro z;rw [z] at bez;omega
  have l : left a = 1 := by
    simp only [left,a];push_cast;rw [show (5:ZMod 5)=0 by decide,zero_mul];decide
  have r : right (proj y z) = 0 := by
    have e : ((y:ZMod 3)+z)=0 := by
      rw [← Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨(y+z)/3,by omega⟩
    simp only [right,proj];push_cast
    rw [show (2:ZMod 3)*z+2*y=(y:ZMod 3)+z by linear_combination e,add_comm (z:ZMod 3) y,sub_self,mul_zero]
  have v : right (sc (-1) u) = right u := by simp [sc,right];ring
  refine ⟨simple,same,nz,cop,l,?_⟩
  rw [rightProd _ _ (same ▸ cop),v,r,add_zero]

theorem obstruction {q x y z : ℤ} {u : T ℤ} (hq : q%9 = 8) (nu : N 10 u = q)
    (conflict : 1 + right u ≠ 0)
    (eq : 125*x^3 + 5*q*y^3 + 4*q*z^3 = 2) :
    ∃ p : ℕ, p.Prime ∧ (p:ℤ) ∣ 125*x^3-2 ∧ ¬ Compatible 2 10 left right p := by
  obtain ⟨simple,same,nz,cop,l,r⟩ := projection hq nu eq
  by_contra! h
  have all := transfer leftRules rightRules nz cop simple same (by
    intro p hp dv
    apply h p hp
    rwa [show 125*x^3-2 = N 2 ⟨5*x,-1,0⟩ by simp [N];ring])
  rw [l,r] at all
  exact conflict all
end Adynatos.Pure

namespace Adynatos.Pure
theorem largePrime {n : ℕ} {a b : Rows}
    (certified : pairedTable 2 10 left right 15 n a b) {q x y z : ℤ} {u : T ℤ} (hq : q%9 = 8) (nu : N 10 u = q)
    (conflict : 1 + right u ≠ 0)
    (eq : 125*x^3 + 5*q*y^3 + 4*q*z^3 = 2) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p:ℤ) ∣ 125*x^3-2 ∧ ¬ Compatible 2 10 left right p := by
  obtain ⟨p,hp,dv,bad⟩ := obstruction hq nu conflict eq
  refine ⟨p,hp,?_,dv,bad⟩
  by_contra! h
  apply bad (verifyPairs _ _ certified hp _ h)
  intro ex
  have cop : IsCoprime (125*x^3-2) (15:ℤ) := by
    have H := (projection hq nu eq).2.2.2.1
    rwa [show 125*x^3-2 = N 2 ⟨5*x,-1,0⟩ by simp [N];ring]
  have dp : (p:ℤ) ∣ 15 := by exact_mod_cast ex
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (cop.isUnit_of_dvd' dv dp)

end Adynatos.Pure
