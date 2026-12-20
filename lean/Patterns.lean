import Exhaustive
import TangentCover

namespace Adynatos.Tangent
open Adynatos.Coverage

/-- A finite projection of the level, either by zero coordinates or by
    a coordinate residue. The testing modulus may refine the projection. -/
structure View where
  modulus : ℕ
  p : ℤ
  zeros : Bool
  labels : List ℤ

def View.label (w : View) (x : V) : ℤ :=
  if w.zeros then
    (if w.p ∣ x.1 then 1 else 0) + (if w.p ∣ x.2.1 then 2 else 0) +
      (if w.p ∣ x.2.2 then 4 else 0)
  else x.1%w.p

def View.cells (w : View) := w.labels.map fun i x => w.label x=i

def View.test (w : View) (a : V) (k : ℤ) := vectors w.modulus fun x =>
  decide (form a x % w.modulus=k % w.modulus → w.label x ∈ w.labels)

theorem covering {w : View} {a : V} {k : ℤ} (pos : 0<w.modulus)
    (div : w.p ∣ (w.modulus:ℤ)) (test : w.test a k=true) :
    Covers (fun x => form a x=k) w.cells := by
  intro x eq
  have red : form a (reduceV w.modulus x) ≡ form a x [ZMOD w.modulus] :=
    (((Int.ModEq.refl a.1).mul ((Int.mod_modEq _ _).pow 3)).add
      ((Int.ModEq.refl a.2.1).mul ((Int.mod_modEq _ _).pow 3))).add
        ((Int.ModEq.refl a.2.2).mul ((Int.mod_modEq _ _).pow 3))
  have lift (t : ℤ) := Int.ModEq.of_dvd div (Int.mod_modEq t w.modulus)
  have same : w.label (reduceV w.modulus x)=w.label x := by
    unfold View.label reduceV
    simp only [(lift x.1).dvd_iff,(lift x.2.1).dvd_iff,(lift x.2.2).dvd_iff,(lift x.1).eq]
  have mem := of_decide_eq_true (atV pos test x) (red.eq.trans (congrArg (· % (w.modulus:ℤ)) eq))
  exact ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,same.symm⟩

def joint (u w : View) := u.cells.flatMap fun p => w.cells.map fun q x => p x ∧ q x

/-- A modular witness in every cell simultaneously defeats the proposed
    list of maps. No lifting of a modular witness is assumed. -/
def escapes (u w : View) (a : V) (k m : ℤ) (b : ℕ) (xs : List V) :=
  u.labels.all fun i => w.labels.all fun j => xs.any fun x =>
    decide (u.label x=i ∧ w.label x=j ∧ form a x%m=k%m ∧ form a x≠k) &&
      (axes b).all fun h => obstruction a x (direction a x h) m

def Trial (u w : View) (a : V) (k m : ℤ) (b : ℕ) :=
  Covers (fun x => form a x=k) (joint u w) ∧
  1<m ∧ (u.modulus:ℤ) ∣ m ∧ (w.modulus:ℤ) ∣ m ∧
  ∀ c ∈ joint u w, ∃ x, c x ∧ form a x ≡ k [ZMOD m] ∧ form a x≠k ∧
    ∀ h ∈ axes b, ¬ feasible a x (direction a x h) m

theorem trial {u w : View} {a : V} {k m : ℤ} {b : ℕ} {xs : List V}
    (left : Covers (fun x => form a x=k) u.cells)
    (right : Covers (fun x => form a x=k) w.cells)
    (size : 1<m ∧ (u.modulus:ℤ) ∣ m ∧ (w.modulus:ℤ) ∣ m)
    (test : escapes u w a k m b xs=true) : Trial u w a k m b := by
  refine ⟨intersect left right,size.1,size.2.1,size.2.2,?_⟩
  intro c hc
  obtain ⟨p,hp,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  obtain ⟨x,_,hx⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp test i hi) j hj)
  simp only [Bool.and_eq_true] at hx
  obtain ⟨row,all⟩ := hx
  obtain ⟨first,second,eq,ne⟩ := of_decide_eq_true row
  exact ⟨x,⟨first,second⟩,eq,ne,fun h hh => reject (List.all_eq_true.mp all h hh)⟩

/-- This includes every direction in each plane, even when the direction
    is chosen after seeing the solution. -/
def PlaneCover (k : ℤ) (b : ℕ) :=
  Covers (fun x => form (1,1,1) x=k)
    ((axes b).map fun h x => ∃ v, Exact (1,1,1) x v ∧ dot h v=0)

theorem planeGap {k : ℤ} {b : ℕ} (excluded : Cover.Remaining k b []) :
    PlaneCover k b ↔ ∀ x, form (1,1,1) x=k → False := by
  apply gap
  intro q hq x eq ok
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hq
  obtain ⟨v,hv,orth⟩ := ok
  exact List.not_mem_nil (excluded x v eq hv h hh orth)

end Adynatos.Tangent
