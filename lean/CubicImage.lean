import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/- A nonsingular collision conic controls the image size of a cubic.
The conservative bound allows one extra point on the parametrization. -/
namespace Adynatos.CubicImage
open Finset
set_option maxHeartbeats 3000000
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

private def conic (a : K) := (univ : Finset (K × K)).filter fun z =>
  z.1^2+z.1*z.2+z.2^2=a

private theorem conicBound {a : K} (ha : a≠0) (h3 : (3:K)≠0) :
    (conic a).card ≤ Fintype.card K + 2 := by
  by_cases e : (conic a).Nonempty
  · obtain ⟨⟨x,y⟩,h⟩ := e
    have H : x^2+x*y+y^2=a := (mem_filter.mp h).2
    let slope := fun p : K × K => if p.1=x then none else some ((p.2-y)/(p.1-x))
    have step {u v r : K} (hu : u≠x) (eq : u^2+u*v+v^2=a)
        (er : (v-y)/(u-x)=r) :
        (1+r+r^2)≠0 ∧ (1+r+r^2)*(u-x)+((2+r)*x+(1+2*r)*y)=0 := by
      have hv : v=y+r*(u-x) := by
        have := (div_eq_iff (sub_ne_zero.mpr hu)).mp er
        linear_combination this
      rw [hv] at eq
      have c : (1+r+r^2)*(u-x)+((2+r)*x+(1+2*r)*y)=0 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr hu)
        linear_combination eq - H
      refine ⟨?_,c⟩
      intro bad
      have nr : 1+2*r≠0 := by
        intro z
        apply h3
        linear_combination 4*bad - (1+2*r)*z
      have sy : y=r*x := by
        apply mul_left_cancel₀ nr
        linear_combination c - (u+x)*bad
      rw [sy] at H
      apply ha
      linear_combination x^2*bad - H
    have inj : Set.InjOn slope ↑((conic a).erase (x,y)) := by
      rintro ⟨u,v⟩ hu ⟨w,z⟩ hw same
      obtain ⟨ne,mem⟩ := mem_erase.mp hu
      obtain ⟨ne',mem'⟩ := mem_erase.mp hw
      have A : u^2+u*v+v^2=a := (mem_filter.mp mem).2
      have B : w^2+w*z+z^2=a := (mem_filter.mp mem').2
      dsimp [slope] at same
      by_cases i : u=x <;> by_cases j : w=x <;> simp [i,j] at same
      · subst u; subst w
        have f : (v-y)*(x+v+y)=0 := by linear_combination A-H
        have g : (z-y)*(x+z+y)=0 := by linear_combination B-H
        have f' := (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr (by rintro rfl; exact ne rfl))
        have g' := (mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr (by rintro rfl; exact ne' rfl))
        have : v=z := by linear_combination f'-g'
        exact Prod.ext rfl this
      obtain ⟨nz,h₁⟩ := step i A same
      obtain ⟨_,h₂⟩ := step j B (r:=((z-y)/(w-x))) rfl
      have uw : u=w := by apply mul_left_cancel₀ nz; linear_combination h₁-h₂
      subst w
      have vz := (div_left_inj₀ (sub_ne_zero.mpr i)).mp same
      exact Prod.ext rfl (sub_left_inj.mp vz)
    have bound := card_le_card_of_injOn slope (t:=univ) (fun _ _ => mem_univ _) inj
    rw [card_univ,Fintype.card_option,card_erase_of_mem h] at bound
    omega
  rw [not_nonempty_iff_eq_empty.mp e,card_empty]
  omega

private def collisions (a x : K) := univ.filter fun y => x^2+x*y+y^2=a

private theorem fibre {a b c : K} (ha : a≠0) (z : K) :
    let S := univ.filter fun x => a*x^3+b*x+c=z
    3*S.card ≤ 3+∑ x ∈ S, (collisions (-b/a) x).card := by
  intro S
  have pair {x y : K} (hx : x∈S) (hy : y∈S) (ne : x≠y) :
      y∈collisions (-b/a) x := by
    refine mem_filter.mpr ⟨mem_univ _,(eq_div_iff ha).mpr ?_⟩
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination (mem_filter.mp hx).2 - (mem_filter.mp hy).2
  by_cases two : S.card=2
  · obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp two
    have hx : x∈S := by simp [eq]
    have hy : y∈S := by simp [eq]
    have xy := pair hx hy ne
    have yx := pair hy hx ne.symm
    have count {u v : K} (h : v∈collisions (-b/a) u) (n : -u-v≠v) :
        2≤(collisions (-b/a) u).card := by
      have other : -u-v∈collisions (-b/a) u := by
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        linear_combination (mem_filter.mp h).2
      have sub : ({-u-v,v}:Finset K) ⊆ collisions (-b/a) u := by
        intro z hz
        rcases mem_insert.mp hz with rfl|e
        · exact other
        rw [mem_singleton.mp e];exact h
      simpa [n] using card_le_card sub
    rw [two,eq,sum_pair ne]
    have p := card_pos.mpr (show (collisions (-b/a) x).Nonempty from ⟨y,xy⟩)
    have q := card_pos.mpr (show (collisions (-b/a) y).Nonempty from ⟨x,yx⟩)
    by_cases n : -x-y=y
    · have h := count yx (by intro bad;apply ne;linear_combination n - bad)
      omega
    have h := count xy n
    omega
  by_cases small : S.card≤1
  · omega
  have bound : ∑ _x ∈ S, (S.card-1) ≤ ∑ x ∈ S, (collisions (-b/a) x).card := by
    refine sum_le_sum fun x hx => ?_
    have sub : S.erase x ⊆ collisions (-b/a) x := by
      intro y hy
      exact pair hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
    simpa [card_erase_of_mem hx] using card_le_card sub
  simp only [sum_const,nsmul_eq_mul, Nat.cast_id] at bound
  have e : S.card-1+1=S.card := by omega
  have p := congrArg (fun x => x*S.card) e
  have r : 3≤S.card := by omega
  nlinarith [sq_nonneg ((S.card:ℤ)-3)]

theorem size {a b c : K} (ha : a≠0) (hb : b≠0) (h3 : (3:K)≠0) :
    2*Fintype.card K ≤ 3*(univ.image fun x => a*x^3+b*x+c).card + 2 := by
  let f := fun x => a*x^3+b*x+c
  let S := univ.image f
  have map : ∀ i ∈ (univ : Finset K), f i∈S := fun i hi => mem_image_of_mem f hi
  have total := sum_le_sum (s:=S) (fun z _ => fibre (a:=a) (b:=b) (c:=c) ha z)
  have lhs := sum_fiberwise_of_maps_to map (fun _ => (1:ℕ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Nat.cast_id] at lhs
  have rhs := sum_fiberwise_of_maps_to map (fun x => (collisions (-b/a) x).card)
  have C : (conic (-b/a)).card = ∑ x, (collisions (-b/a) x).card := by
    simp only [conic,collisions,card_filter,Fintype.sum_prod_type]
  change ∑ z ∈ S, 3*#(univ.filter fun i => f i=z) ≤ ∑ z ∈ S,
    (3+∑ i ∈ univ.filter (fun i => f i=z), (collisions (-b/a) i).card) at total
  rw [←mul_sum,lhs,sum_add_distrib,rhs,←C,sum_const,nsmul_eq_mul] at total
  simp only [Nat.cast_id] at total
  have bnd := conicBound (div_ne_zero (neg_ne_zero.mpr hb) ha) h3
  change 2*Fintype.card K ≤ 3*S.card+2
  omega

/-- Intersect the cubic image with z+c²/z away from the two repeated roots. -/
theorem meets {a b k c : K} (ha : a≠0) (hb : b≠0) (h3 : (3:K)≠0)
    (big : 13<Fintype.card K) :
    ∃ x y : K, y≠0 ∧ y^2=(a*x^3+b*x+k)^2-4*c^2 := by
  let T : Finset K := univ \ {0,c,-c}
  let g := fun z : K => z+c^2/z
  let f := fun x : K => a*x^3+b*x+k
  let V := T.image g
  have large : Fintype.card K ≤ T.card+3 := by
    have e := card_sdiff_add_card_eq_card (subset_univ ({0,c,-c}:Finset K))
    rw [card_univ] at e
    have a₁ := card_insert_le (0:K) ({c,-c}:Finset K)
    have a₂ := card_le_two (a:=c) (b:=-c)
    unfold T
    omega
  have nz {z} (h : z∈T) : z≠0 ∧ z≠c ∧ z≠ -c := by
    simpa [T] using h
  have small : T.card ≤ 2*V.card := by
    have mp : ∀ i ∈ T, g i∈V := fun i hi => mem_image_of_mem g hi
    have cnt := sum_fiberwise_of_maps_to mp (fun _ => (1:ℕ))
    simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at cnt
    rw [←cnt, mul_comm,←Nat.cast_id V.card,←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    refine le_trans (card_le_card (t:={z,c^2/z}) ?_) card_le_two
    intro u hu
    obtain ⟨ht,eq⟩ := mem_filter.mp hu
    have e : (u-z)*(u-c^2/z)=0 := by
      unfold g at eq
      have e₁ := div_mul_cancel₀ (c^2) (nz ht).1
      have e₂ := div_mul_cancel₀ (c^2) (nz hz).1
      linear_combination u*eq - e₁ + e₂
    simpa [mul_eq_zero,sub_eq_zero] using e
  have hit : ¬Disjoint (univ.image f) V := by
    intro dis
    have card := card_le_univ (univ.image f ∪ V)
    rw [card_union_of_disjoint dis] at card
    have main : 2*Fintype.card K≤3*(univ.image f).card+2 := size ha hb h3
    omega
  obtain ⟨w,hw,hv⟩ := not_disjoint_iff.mp hit
  obtain ⟨x,_,rfl⟩ := mem_image.mp hw
  obtain ⟨z,hz,eq⟩ := mem_image.mp hv
  obtain ⟨z0,hp,hn⟩ := nz hz
  refine ⟨x,z-c^2/z,?_,?_⟩
  · intro bad
    have h := (eq_div_iff z0).mp (sub_eq_zero.mp bad)
    exact (mul_ne_zero (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hn))
      (by linear_combination h)
  change _ = (f x)^2-4*c^2
  rw [←eq]
  unfold g
  linear_combination -4*(div_mul_cancel₀ (c^2) z0)

end Adynatos.CubicImage
