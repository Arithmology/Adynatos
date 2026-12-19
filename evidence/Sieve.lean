import Reduction

namespace Adynatos
set_option maxHeartbeats 2000000

def every (N : ℕ) (f : ℕ → Bool) : Bool := (List.range N).all f

theorem atIndex {N : ℕ} {f : ℕ → Bool} (h : every N f = true)
    {i : ℕ} (hi : i < N) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem atResidue {m : ℕ} (hp : 0 < m) {f : ℤ → Bool}
    (h : every m (fun i => f i) = true) (x : ℤ) : f (x % (m:ℤ)) = true := by
  have pm : 0 < (m:ℤ) := by omega
  have hl := Int.emod_nonneg x pm.ne'
  have hu := Int.emod_lt_of_pos x pm
  have e := atIndex h (i := (x % (m:ℤ)).toNat) (by omega)
  simpa only [Int.toNat_of_nonneg hl] using e

def checkLocal (a b p f m : ℕ) : Bool :=
  let n : ℤ := m
  decide (1 < m) &&
  every m fun u => every m fun w =>
    if ((a:ℤ)*w^2+b)%n ≠ (4*(u:ℤ)^3)%n then true else
    every m fun s => every m fun t =>
      if Nat.gcd (Nat.gcd s t) m ≠ 1 then true else
      if Q a u w s t % n ≠ (p:ℤ)%n then true else
      let g := F a u w s t % n
      decide (g ≠ (f:ℤ)%n ∧ g ≠ -(f:ℤ)%n)

theorem local_sound {a b p f m : ℕ} {u w s t x y : ℤ}
    (h : (a:ℤ)*w^2+b=4*u^3) (hd : s*y-t*x=1)
    (hp : Q a u w s t = p) (hf : F a u w s t = f ∨ F a u w s t = -(f:ℤ))
    (ok : checkLocal a b p f m = true) : False := by
  unfold checkLocal at ok
  dsimp only at ok
  obtain ⟨pos, test⟩ := Bool.and_eq_true_iff.mp ok
  have hm : 1 < m := of_decide_eq_true pos
  have pm : 0 < m := by omega
  have hu := Int.mod_modEq u (m:ℤ)
  have hw := Int.mod_modEq w (m:ℤ)
  have hs := Int.mod_modEq s (m:ℤ)
  have ht := Int.mod_modEq t (m:ℤ)
  have r1 := atIndex test (i := (u%(m:ℤ)).toNat)
    (by have := Int.emod_lt_of_pos u (show 0<(m:ℤ) by omega);  omega)
  have r2 := atIndex r1 (i := (w%(m:ℤ)).toNat)
    (by have := Int.emod_lt_of_pos w (show 0<(m:ℤ) by omega);  omega)
  have hn : 1 < (m:ℤ) := by omega
  have nn : (m:ℤ) ≠ 0 := by omega
  have eq1 : ((a:ℤ)*(w%(m:ℤ))^2+b)%(m:ℤ) = (4*(u%(m:ℤ))^3)%(m:ℤ) := by
    exact ((((Int.ModEq.refl (n:=(m:ℤ)) (a:ℤ)).mul (hw.pow 2)).add (Int.ModEq.refl (b:ℤ))).trans
      ((show (a:ℤ)*w^2+b ≡ 4*u^3 [ZMOD (m:ℤ)] by rw [h]).trans
        ((Int.ModEq.refl 4).mul (hu.pow 3)).symm)).eq
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg u nn),
    Int.toNat_of_nonneg (Int.emod_nonneg w nn),eq1,ne_eq,not_true_eq_false,ite_false] at r2
  have r3 := atIndex r2 (i := (s%(m:ℤ)).toNat)
    (by have := Int.emod_lt_of_pos s (show 0<(m:ℤ) by omega); omega)
  have r4 := atIndex r3 (i := (t%(m:ℤ)).toNat)
    (by have := Int.emod_lt_of_pos t (show 0<(m:ℤ) by omega); omega)
  let g := Nat.gcd ((s%(m:ℤ)).toNat.gcd (t%(m:ℤ)).toNat) m
  have gd : (g:ℤ) ∣ (m:ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
  have gs : (g:ℤ) ∣ s := by
    apply (hs.of_dvd gd).dvd_iff.mp
    rw [← Int.toNat_of_nonneg (Int.emod_nonneg s nn)]
    exact Int.ofNat_dvd.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have gt : (g:ℤ) ∣ t := by
    apply (ht.of_dvd gd).dvd_iff.mp
    rw [← Int.toNat_of_nonneg (Int.emod_nonneg t nn)]
    exact Int.ofNat_dvd.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have gd1 : (g:ℤ) ∣ 1 := by
    rw [←hd]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left gs) (Int.dvd_mul_of_dvd_left gt)
  have hnz : g=1 := by have := Int.eq_one_of_dvd_one (by omega) gd1; omega
  unfold g at hnz
  have eq2 : Q a (u%(m:ℤ)) (w%(m:ℤ)) (s%(m:ℤ)) (t%(m:ℤ)) % (m:ℤ) = (p:ℤ)%(m:ℤ) := by
    rw [←hp]
    exact (((hu.mul (hs.pow 2)).add ((((Int.ModEq.refl (a:ℤ)).mul hw).mul hs).mul ht)).add
      (((Int.ModEq.refl (a:ℤ)).mul (hu.pow 2)).mul (ht.pow 2))).eq
  have eq3 : F a (u%(m:ℤ)) (w%(m:ℤ)) (s%(m:ℤ)) (t%(m:ℤ)) % (m:ℤ) = F a u w s t % (m:ℤ) := by
    exact (((hs.pow 3).neg.add ((((Int.ModEq.refl (3*(a:ℤ))).mul hu).mul hs).mul (ht.pow 2))).add
      (((Int.ModEq.refl ((a:ℤ)^2)).mul hw).mul (ht.pow 3))).eq
  simp only [hnz,ite_false,Int.toNat_of_nonneg (Int.emod_nonneg s nn),
    Int.toNat_of_nonneg (Int.emod_nonneg t nn),eq2,eq3,not_true_eq_false,
    decide_eq_true_eq] at r4
  rcases hf with he|he
  · exact r4.1 (congrArg (· % (m:ℤ)) he)
  · exact r4.2 (congrArg (· % (m:ℤ)) he)

end Adynatos
