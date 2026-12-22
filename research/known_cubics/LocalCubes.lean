import Mathlib.Combinatorics.Additive.CauchyDavenport
import CubicLift
import LocalForms

/- Independent validation of benchmark inputs. Never imported by the search. -/
namespace LocalCubes
open Finset Polynomial Adynatos.LocalForms
open scoped Pointwise
set_option maxHeartbeats 3000000

def Has (a b c k : ℤ) (m : ℕ) :=
  ∃ x y z : ℤ, a*x^3+b*y^3+c*z^3 ≡ k [ZMOD m]

def Passes (a b c k : ℤ) :=
  ∀ ms : List ℕ, (∀ m ∈ ms, 0<m) →
    ∃ x y z : ℤ, ∀ m ∈ ms, a*x^3+b*y^3+c*z^3 ≡ k [ZMOD m]

section
variable {p : ℕ} [Fact p.Prime]

def cubes (a : ZMod p) := univ.image fun x : ZMod p => a*x^3

private theorem zero_mem (a : ZMod p) : 0 ∈ cubes a :=
  mem_image.mpr ⟨0,mem_univ _,by simp⟩

private theorem count {a : ZMod p} (ha : a≠0) : p+2 ≤ 3*#(cubes a) := by
  let f := fun x : ZMod p => a*x^3
  have map : ∀ x ∈ (univ : Finset (ZMod p)), f x ∈ cubes a :=
    fun x hx => mem_image_of_mem f hx
  have part := sum_fiberwise_of_maps_to map (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Nat.cast_id,ZMod.card] at part
  have bound : ∀ d ∈ cubes a, #(univ.filter fun x => f x=d)+(if d=0 then 2 else 0)≤3 := by
    intro d _
    by_cases h : d=0
    · subst d
      have e : (univ.filter fun x => f x=0) = {0} := by ext; simp [f,ha]
      simp [e]
    have sub : (univ.filter fun x => f x=d) ⊆ (nthRoots 3 (d/a)).toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset,mem_nthRoots (by decide),eq_div_iff ha,mul_comm]
      exact (mem_filter.mp hx).2
    rw [ite_eq_right h,add_zero]
    exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (card_nthRoots 3 _))
  have s := sum_le_sum bound
  rw [sum_add_distrib,part] at s
  simpa [sum_ite_eq',zero_mem a,mul_comm] using s

theorem fieldPoint {a b c : ZMod p} (ha : a≠0) (hb : b≠0) (hc : c≠0) (k : ZMod p) :
    ∃ x y z : ZMod p, a*x^3+b*y^3+c*z^3=k := by
  have hp : p.Prime := Fact.out
  have non (d : ZMod p) : (cubes d).Nonempty := ⟨0,zero_mem d⟩
  have one := ZMod.cauchy_davenport hp (non a) (non b)
  have two := ZMod.cauchy_davenport hp ((non a).add (non b)) (non c)
  have size : p ≤ #(cubes a+cubes b+cubes c) := by
    have := count ha
    have := count hb
    have := count hc
    omega
  have all : cubes a+cubes b+cubes c=univ := by
    apply eq_univ_of_card
    exact le_antisymm (card_le_univ _) (by rwa [ZMod.card])
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp (show k ∈ cubes a+cubes b+cubes c by rw [all];simp)
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_add.mp hu
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  obtain ⟨y,_,rfl⟩ := mem_image.mp hj
  obtain ⟨z,_,rfl⟩ := mem_image.mp hv
  exact ⟨x,y,z,rfl⟩

end

/-- One lifted line suffices at an exceptional prime, even if the
original derivative needs to be divided by a fixed content first. -/
theorem line {a b c k : ℤ} {p : ℕ} (hp : p.Prime) (n : ℕ)
    (x y z i j l q A B C D inv : ℤ)
    (id : ∀ t : ℤ, a*(x+i*t)^3+b*(y+j*t)^3+c*(z+l*t)^3-k =
      q*(A*t^3+B*t^2+C*t+D))
    (unit : (p:ℤ) ∣ 1-C*inv) (base : (p:ℤ) ∣ D) : Has a b c k (p^n) := by
  obtain ⟨t,h⟩ := Adynatos.CubicImage.digits hp.one_lt n A B C D inv unit base
  exact ⟨x+i*t,y+j*t,z+l*t,Int.ModEq.symm
    (Int.modEq_iff_dvd.mpr (by rw [id];exact dvd_mul_of_dvd_right h q))⟩

private theorem good {a b c k : ℤ} {p : ℕ} (hp : p.Prime)
    (ok : ¬ (p:ℤ) ∣ 3*a*b*c*k) (n : ℕ) : Has a b c k (p^n) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at ok
  push_cast at ok
  simp only [mul_eq_zero,not_or] at ok
  obtain ⟨⟨⟨⟨h3,ha⟩,hb⟩,hc⟩,hk⟩ := ok
  obtain ⟨x,y,z,eq⟩ := fieldPoint ha hb hc (k:ZMod p)
  let r : ℤ := a*x.val^3+b*y.val^3+c*z.val^3
  have hr : (r:ZMod p) = (k:ZMod p) := by
    unfold r
    push_cast
    simpa only [ZMod.natCast_zmod_val] using eq
  apply line hp n x.val y.val z.val x.val y.val z.val 1 r (3*r) (3*r) (r-k)
    ((3*(k:ZMod p))⁻¹.val) (by intro;unfold r;ring)
  · rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hr,ZMod.natCast_zmod_val,mul_inv_cancel₀ (mul_ne_zero h3 hk),sub_self]
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,hr,sub_self]

private theorem factor {p : ℕ} (hp : p.Prime) (ps : List ℕ)
    (pr : ∀ q ∈ ps, Nat.Prime q) (dv : p ∣ ps.prod) : p ∈ ps := by
  induction ps with
  | nil => exact False.elim (hp.not_dvd_one dv)
  | cons q qs ih =>
    rw [List.prod_cons] at dv
    rcases hp.dvd_mul.mp dv with h|h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (pr q (by simp))).mp h))
    exact List.mem_cons_of_mem _ (ih (fun r hr => pr r (List.mem_cons_of_mem _ hr)) h)

theorem check {a b c k : ℤ} (ps : List ℕ) (e : ℕ)
    (pr : ∀ q ∈ ps, Nat.Prime q)
    (cover : 3*a*b*c*k ∣ ((ps.prod^e:ℕ):ℤ))
    (small : ∀ p ∈ ps, Nat.Prime p → ∀ n : ℕ, Has a b c k (p^n)) : Passes a b c k := by
  have every (m : ℕ) : 0<m → Has a b c k m := by
    induction m using Nat.recOnPrimeCoprime with
    | zero => omega
    | prime_pow p n hp =>
      intro _
      by_cases h : (p:ℤ) ∣ 3*a*b*c*k
      · have d := Int.ofNat_dvd.mp (dvd_trans h cover)
        exact small p (factor hp ps pr (hp.dvd_of_dvd_pow d)) hp n
      exact good hp h n
    | coprime m n hm hn co h1 h2 =>
      intro pos
      obtain ⟨x,y,z,eq⟩ := h1 (by omega)
      obtain ⟨r,s,t,er⟩ := h2 (by omega)
      obtain ⟨u,_,ux,ur⟩ := combine co pos x r 0
      obtain ⟨v,_,vy,vs⟩ := combine co pos y s 0
      obtain ⟨w,_,wz,wt⟩ := combine co pos z t 0
      refine ⟨u,v,w,?_⟩
      rw [Nat.cast_mul]
      exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using co)).mp
        ⟨((((ux.pow 3).mul_left a).add ((vy.pow 3).mul_left b)).add ((wz.pow 3).mul_left c)).trans eq,
         ((((ur.pow 3).mul_left a).add ((vs.pow 3).mul_left b)).add ((wt.pow 3).mul_left c)).trans er⟩
  intro ms positive
  obtain ⟨x,y,z,h⟩ := every ms.prod (productPos ms positive)
  exact ⟨x,y,z,fun m mem => h.of_dvd (Int.ofNat_dvd.mpr (List.dvd_prod mem))⟩

end LocalCubes
