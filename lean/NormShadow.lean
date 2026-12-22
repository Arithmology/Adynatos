import CharacterPrecision

/-! A limitation certificate. If every projected residue is also attained
by a genuine equal-norm pair, no necessary test on that view can reject it.
The two representatives need not satisfy the original equation. -/
namespace Adynatos.Pure
namespace NormShadow
open CharacterPrecision

def Admissible (d e h : ℤ) (x y : T ℤ) :=
  N d x ≠ 0 ∧ IsCoprime (N d x) h ∧ Simple d x ∧ N d x = N e y

def Reached (d e h : ℤ) (m n : ℕ) (u : T (ZMod m)) (v : T (ZMod n)) :=
  ∃ x y, Admissible d e h x y ∧ red m x = u ∧ red n y = v

structure Row where
  x : T ℤ
  y : T ℤ
  coeff : T ℤ

def valid (d e h : ℤ) (w : Row) : Bool :=
  let z := adj d w.x
  decide (N d w.x ≠ 0 ∧ Nat.Coprime (N d w.x).natAbs h.natAbs ∧ N d w.x = N e w.y ∧
    w.coeff.a*z.a+w.coeff.b*z.b+w.coeff.c*z.c = 1)

def matchesAt {m n : ℕ} (u : T (ZMod m)) (v : T (ZMod n)) (w : Row) : Bool :=
  let a := red m w.x
  let b := red n w.y
  decide (a.a = u.a ∧ a.b = u.b ∧ a.c = u.c ∧ b.a = v.a ∧ b.b = v.b ∧ b.c = v.c)

variable {d e h : ℤ} {m n : ℕ} {u : T (ZMod m)} {v : T (ZMod n)}

/-- Retain an arbitrary checked condition on the very same pair of witnesses. -/
theorem checkWith (test : T ℤ → T ℤ → Bool) (rows : List Row)
    (ok : rows.all (fun w => valid d e h w && test w.x w.y))
    (hit : rows.any (matchesAt u v)) :
    ∃ x y, Admissible d e h x y ∧ test x y ∧ red m x = u ∧ red n y = v := by
  obtain ⟨w,mem,matchw⟩ := List.any_eq_true.mp hit
  obtain ⟨good,extra⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp ok w mem)
  unfold valid at good
  unfold matchesAt at matchw
  obtain ⟨nz,cop,same,bez⟩ := of_decide_eq_true good
  obtain ⟨i,j,k,r,s,t⟩ := of_decide_eq_true matchw
  refine ⟨w.x,w.y,⟨nz,Int.isCoprime_iff_nat_coprime.mpr cop,?_,same⟩,
    extra,T.ext i j k,T.ext r s t⟩
  intro p hp hx
  obtain ⟨z,hz⟩ := extract hx
  rw [hz] at bez
  apply (Nat.prime_iff_prime_int.mp hp).not_isUnit
  apply isUnit_of_dvd_one
  refine ⟨w.coeff.a*z.a+w.coeff.b*z.b+w.coeff.c*z.c,?_⟩
  simp only [sc] at bez
  linear_combination -bez

theorem check (rows : List Row) (ok : rows.all (valid d e h))
    (hit : rows.any (matchesAt u v)) : Reached d e h m n u v := by
  obtain ⟨x,y,w,_,hx,hy⟩ := checkWith (d:=d) (e:=e) (h:=h)
    (fun _ _ => true) rows (by simpa using ok) hit
  exact ⟨x,y,w,hx,hy⟩

theorem preserves (hit : Reached d e h m n u v)
    (P : T (ZMod m) → T (ZMod n) → Prop)
    (necessary : ∀ a b, Admissible d e h a b → P (red m a) (red n b)) : P u v := by
  obtain ⟨a,b,w,rfl,rfl⟩ := hit
  exact necessary _ _ w

def depth (p : ℕ) := if p = 3 then 2 else 1

variable {p q : ℕ} {f g : T ℤ → ZMod 3}

private theorem collapse (hp : p.Prime) (law : Law d p f) (read : Reads d p n f) :
    Reads d p (depth p) f := by
  unfold depth
  split
  · subst p
    exact wild law read
  · exact tame hp (by assumption) law read

private theorem sameValue (hp : p.Prime) (dv : (p:ℤ) ∣ h)
    (law : Law d p f) (read : Reads d p n f)
    {x y : T ℤ} (cop : IsCoprime (N d x) h)
    (eq : red (p^depth p) x = red (p^depth p) y) : f x = f y := by
  have hx : UnitAt d p x := fun b =>
    (Nat.prime_iff_prime_int.mp hp).not_isUnit (cop.isUnit_of_dvd' b dv)
  have dvd : p ∣ p^depth p := dvd_pow_self p (by unfold depth;split <;> decide)
  exact collapse hp law read _ _ hx (hx.congr (CharacterPrecision.reduce dvd eq)) eq

/-- All characters within the given finite local precisions, simultaneously.
The relation on their values is arbitrary. -/
theorem characters {X Y : T ℤ}
    (hit : Reached d e h (p^depth p) (q^depth q)
      (red (p^depth p) X) (red (q^depth q) Y))
    (hp : p.Prime) (hq : q.Prime) (dp : (p:ℤ) ∣ h) (dq : (q:ℤ) ∣ h)
    (fl : Law d p f) (fr : Reads d p m f) (gl : Law e q g) (gr : Reads e q n g)
    (P : ZMod 3 → ZMod 3 → Prop)
    (necessary : ∀ a b, Admissible d e h a b → P (f a) (g b)) : P (f X) (g Y) := by
  obtain ⟨x,y,w,ex,ey⟩ := hit
  have cop : IsCoprime (N e y) h := w.2.2.2 ▸ w.2.1
  rw [← sameValue hp dp fl fr w.2.1 ex,← sameValue hq dq gl gr cop ey]
  exact necessary _ _ w

end NormShadow
end Adynatos.Pure
