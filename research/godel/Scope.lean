import Cases

namespace Godel
def Actual (k : ℤ) := ∃ x y z : ℤ, x^3+y^3+z^3=k

theorem cubeLift (k : ℤ) : Liftable (cubicTest k) coords ↔ Actual k := by
  have h : Liftable (cubicTest k) coords ↔
      ∃ w : Triple, w.1^3+w.2.1^3+w.2.2^3=k := by
    refine bridge (fun w : Triple => w.1^3+w.2.1^3+w.2.2^3) (fun _ => k) ?_ ?_
    · intro w e m _
      unfold cubicTest
      rw [e]
    · intro m u x e t
      have a : u.1 ≡ x.1 [ZMOD (m:ℤ)] := e 0
      have b : u.2.1 ≡ x.2.1 [ZMOD (m:ℤ)] := e 1
      have c : u.2.2 ≡ x.2.2 [ZMOD (m:ℤ)] := e 2
      exact (((a.pow 3).add (b.pow 3)).add (c.pow 3)).symm.trans t
  rw [h]
  exact ⟨fun ⟨w,e⟩ => ⟨w.1,w.2.1,w.2.2,e⟩,fun ⟨x,y,z,e⟩ => ⟨(x,y,z),e⟩⟩

def Boundary (k : ℤ) : Prop :=
  Limit k ∧ ¬ Refutes (cubicTest k) coords ∧ (Liftable (cubicTest k) coords ↔ Actual k)

theorem boundary {k n : ℤ} (p : ThreeCubes.Passes k n) : Boundary k := by
  have h := seven p
  obtain ⟨v,hv⟩ := h.1
  exact ⟨h,reuse hv (fun m hm => (hv.1 m hm).2.2.2),cubeLift k⟩

theorem noLift : ¬ Refutes growth pair ∧ ¬ Liftable growth pair := by
  have eq : Liftable growth pair ↔
      ∃ p : ℤ × ℤ, (p.1^2+2)*p.2 = p.1^4+2*p.1^2+1 := by
    refine bridge (fun p : ℤ × ℤ => (p.1^2+2)*p.2) (fun p => p.1^4+2*p.1^2+1) ?_ ?_
    · intro w e m _
      unfold growth
      rw [e]
    · intro m u x e t
      have a : u.1 ≡ x.1 [ZMOD (m:ℤ)] := e true
      have b : u.2 ≡ x.2 [ZMOD (m:ℤ)] := e false
      exact ((((a.pow 2).add_right 2).mul b).symm.trans t).trans
        (((a.pow 4).add ((a.pow 2).mul_left 2)).add_right 1)
  exact ⟨separate.2.1,fun h => (eq.mp h).elim fun p e => separate.2.2 p.1 p.2 e⟩

theorem cannotPass : Refutes (cubicTest 4) coords ∧ ¬ Actual 4 := by
  refine ⟨detectable,fun h => ?_⟩
  obtain ⟨v,hv,_⟩ := (cubeLift 4).mpr h
  exact blocked ⟨v,hv⟩ detectable
end Godel
