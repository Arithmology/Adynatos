import RootGenerator

namespace Adynatos.Pure
open NumberField LocalNorm
variable {K : Type*} [Field K] [NumberField K]
variable {p D : ℕ} {d s t u : ℤ} {a b : 𝓞 K}

/-- A denominator-cleared change to the smaller order, after multiplication
by an element of norm one. -/
structure Change where
  unit : T ℤ
  rows : T (T ℤ)

def linear {R : Type} [CommRing R] (row : T ℤ) (i j k : R) :=
  row.a*i + row.b*j + row.c*k

def Change.apply (M : Change) (x : T ℤ) : T ℤ :=
  ⟨linear M.rows.a x.a x.b x.c,linear M.rows.b x.a x.b x.c,linear M.rows.c x.a x.b x.c⟩

def Change.accepts (M : Change) (i j k : ZMod D) : Bool :=
  decide (linear M.rows.a i j k = 0 ∧ linear M.rows.b i j k = 0 ∧ linear M.rows.c i j k = 0)

def Change.Valid (M : Change) (s t u : ℤ) (D : ℕ) (a b : 𝓞 K) : Prop :=
  form s t u M.unit.a M.unit.b M.unit.c = 1 ∧
  ∀ x, evaluate b (M.apply x) = D * (evaluate a x * evaluate a M.unit)

theorem Change.divide (M : Change) (nz : D ≠ 0) (x : T ℤ)
    (ok : M.accepts (x.a:ZMod D) x.b x.c = true)
    (eq : evaluate b (M.apply x) = D * (evaluate a x * evaluate a M.unit)) :
    ∃ z, evaluate b z = evaluate a x * evaluate a M.unit := by
  have div (r : T ℤ) (h : linear r (x.a:ZMod D) x.b x.c = 0) :
      (D:ℤ) ∣ linear r x.a x.b x.c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [linear] at h ⊢
    push_cast
    exact h
  obtain ⟨hi,hj,hk⟩ := of_decide_eq_true ok
  obtain ⟨i,ei⟩ := div _ hi
  obtain ⟨j,ej⟩ := div _ hj
  obtain ⟨k,ek⟩ := div _ hk
  refine ⟨⟨i,j,k⟩,mul_left_cancel₀ (Nat.cast_ne_zero.mpr nz : (D:𝓞 K) ≠ 0) ?_⟩
  rw [← eq]
  simp only [evaluate,Change.apply,ei,ej,ek]
  push_cast
  ring

theorem adjustByCover (ms : List Change) (nz : D ≠ 0) (cop : ¬ D ∣ p)
    (repr : ∀ x : 𝓞 K, ∃ z, evaluate a z = x)
    (source : ∀ z, Algebra.norm ℤ (evaluate a z) = form s t u z.a z.b z.c)
    (target : ∀ z, Algebra.norm ℤ (evaluate b z) = N d z)
    (valid : ∀ M ∈ ms, M.Valid s t u D a b)
    (cover : ∀ i j k : ZMod D, form (s:ZMod D) t u i j k ≠ 0 → ms.any (fun M => M.accepts i j k)) :
    Adjusts b d p := by
  intro x hx
  obtain ⟨z,rfl⟩ := repr x
  have good : form (s:ZMod D) t u (z.a:ZMod D) z.b z.c ≠ 0 := by
    have nonzero : ((Algebra.norm ℤ (evaluate a z):ℤ):ZMod D) ≠ 0 := by
      intro h
      have H := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
      rw [hx,Int.natAbs_natCast] at H
      exact cop H
    rw [source] at nonzero
    unfold form at nonzero ⊢
    push_cast at nonzero
    exact nonzero
  obtain ⟨M,mem,ok⟩ := List.any_eq_true.mp (cover _ _ _ good)
  obtain ⟨hu,he⟩ := valid M mem
  obtain ⟨y,hy⟩ := M.divide nz z ok (he z)
  refine ⟨y,⟨_,hy⟩,?_⟩
  rw [← target,hy,map_mul,source,source,hu,mul_one]

end Adynatos.Pure
