import SevenBase
open Finset Nat
namespace Seven
set_option maxHeartbeats 1500000
noncomputable section
def den (S : Finset ℕ) (i : ℕ) : ℝ := ∏ j ∈ S.erase i, ((i : ℝ) - j)

theorem den_ne (S : Finset ℕ) (i : ℕ) : den S i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_erase.mp hj).1.symm)

theorem factProd (n : ℕ) : (∏ i ∈ range n, ((i:ℝ)+1)) = (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ih, factorial_succ]; push_cast; ring

theorem den_range {i n : ℕ} (hi : i ≤ n) :
    den (range (n+1)) i = (i ! : ℝ) * ((-1 : ℝ)^(n-i) * ↑((n-i)!)) := by
  have he : (range (n+1)).erase i = range i ∪ (range (n-i)).image (fun j => i+1+j) := by
    ext j
    simp only [mem_erase,mem_range,mem_union,mem_image]
    constructor
    · intro h
      by_cases hj : j < i
      · exact Or.inl hj
      · exact Or.inr ⟨j-(i+1),by omega,by omega⟩
    · rintro (h|⟨k,h,rfl⟩) <;> omega
  have hd : Disjoint (range i) ((range (n-i)).image (fun j => i+1+j)) := by
    simp only [Finset.disjoint_left,mem_image,mem_range]
    rintro j h ⟨k,_,rfl⟩; omega
  unfold den
  rw [he,prod_union hd,prod_image (by intro a _ b _ he;exact Nat.add_left_cancel he)]
  congr 1
  · rw [← factProd, ← prod_range_reflect (fun j => (j:ℝ)+1)]
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast; ring
  · rw [← factProd]
    rw [show (-1:ℝ)^(n-i) = ∏ _j ∈ range (n-i), (-1:ℝ) by simp, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring

def interp (u v : ℝ) (M : ℕ) (S : Finset ℕ) :=
  ∑ i ∈ S, u^i * v^(M-i) / den S i

theorem interp_full (u v : ℝ) (M : ℕ) :
    interp u v M (range (M+1)) = (u-v)^M / M ! := by
  apply (eq_div_iff (by positivity : (M ! : ℝ) ≠ 0)).2
  rw [sub_eq_add_neg,add_pow,interp,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ M := by simpa using hi
  rw [den_range hi',neg_eq_neg_one_mul v,mul_pow]
  have h : (M ! : ℝ) = (M.choose i:ℝ) * i ! * (M-i)! := by
    exact_mod_cast (choose_mul_factorial_mul_factorial hi').symm
  rw [h]
  have hn := pow_ne_zero (M-i) (by norm_num : (-1:ℝ) ≠ 0)
  field_simp
  have hsq : ((-1:ℝ)^(M-i))^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  ring_nf
  rw [pow_mul, hsq, mul_one]

theorem interp_erase (u v : ℝ) (M : ℕ) {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) :
    interp u v M (S.erase a) =
      ∑ i ∈ S, ((i:ℝ)-a) * (u^i * v^(M-i) / den S i) := by
  rw [← Finset.sum_erase_add _ _ ha,sub_self,zero_mul,add_zero]
  refine sum_congr rfl fun i hi => ?_
  have e : den (S.erase a) i * ((i:ℝ)-a) = den S i := by
    unfold den
    rw [Finset.erase_right_comm]
    exact prod_erase_mul _ _ (mem_erase.mpr ⟨(mem_erase.mp hi).1.symm,ha⟩)
  have h := den_ne S i
  have h' := den_ne (S.erase a) i
  field_simp
  rw [← e]; ring

theorem interp_lower (u v : ℝ) (M : ℕ) {S : Finset ℕ} (hs : S ⊆ range (M+1)) :
    interp u v (M+1) S = v * interp u v M S := by
  rw [interp,interp,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp (hs hi)
  rw [show M+1-i=M-i+1 by omega,pow_succ]; ring

/-- Insert the largest missing exponent. The two shorter interpolation
problems have nonnegative weights in this recursion. -/
theorem interp_bound (u v : ℝ) (hv : 0 < v) (hu : v ≤ u) (M d : ℕ)
    (S : Finset ℕ) (hs : S ⊆ range (M+1)) (hc : S.card = d+1) :
    0 ≤ interp u v M S ∧ interp u v M S ≤ u^(M-d) * (u-v)^d / d ! := by
  have up : 0 < u := hv.trans_le hu
  have hsub := sub_nonneg.mpr hu
  have dm : d ≤ M := by have := card_le_card hs; rw [card_range,hc] at this;omega
  by_cases eq : d=M
  · subst d
    rw [eq_of_subset_of_card_le hs (by rw [hc,card_range]), interp_full,Nat.sub_self,pow_zero,one_mul]
    exact ⟨by positivity,le_rfl⟩
  have dl : d < M := by omega
  have mp : 0 < M := by omega
  by_cases hm : M ∈ S
  · have missing : (range (M+1) \ S).Nonempty := by
      by_contra! h
      have hh := card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
      rw [hc,card_range] at hh
      omega
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image _ id missing
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hj
    have jl : j < M := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hr)) (by rintro rfl;contradiction)
    have gap : M-j ≤ d+1 := by
      have inc : Ioc j M ⊆ S := by
        intro i hi
        obtain ⟨a,b⟩ := mem_Ioc.mp hi
        exact Classical.byContradiction fun hi' => a.not_ge (hmax i (mem_sdiff.mpr ⟨mem_range.mpr (by omega),hi'⟩))
      simpa [hc] using card_le_card inc
    let T := insert j S
    have mt : M ∈ T := mem_insert_of_mem hm
    have tc : T.card = d+1+1 := by simp [T,hn,hc]
    have ts : T ⊆ range (M+1) := insert_subset hr hs
    have es : T.erase M ⊆ range (M-1+1) := by
      intro i hi
      obtain ⟨a,b⟩ := mem_erase.mp hi
      have := mem_range.mp (ts b)
      exact mem_range.mpr (by omega)
    have ec : (T.erase M).card = d+1 := by rw [card_erase_of_mem mt,tc];omega
    obtain ⟨p,q⟩ := interp_bound u v hv hu M (d+1) T ts tc
    obtain ⟨r,s⟩ := interp_bound u v hv hu (M-1) d _ es ec
    have recEq : interp u v M S = ((M:ℝ)-j) * interp u v M T + v * interp u v (M-1) (T.erase M) := by
      rw [← interp_lower u v _ es,Nat.sub_add_cancel mp]
      have h := interp_erase u v M (show j ∈ T from mem_insert_self _ _)
      rw [show T.erase j=S from erase_insert hn] at h
      rw [h,interp_erase u v M mt,interp,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    have gl : (M:ℝ)-j ≤ (d:ℝ)+1 := by
      have := (Nat.cast_le (α:=ℝ)).mpr gap
      rwa [Nat.cast_sub jl.le,Nat.cast_add,Nat.cast_one] at this
    have gz : 0 ≤ (M:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast jl.le)
    rw [recEq]
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ ((d:ℝ)+1) * (u^(M-(d+1)) * (u-v)^(d+1) / (↑((d+1)!) : ℝ)) +
        v * (u^(M-1-d) * (u-v)^d / d !) := by gcongr
      _ = _ := by
        rw [show M-(d+1)=M-1-d by omega,show M-d=M-1-d+1 by omega, pow_succ, pow_succ, factorial_succ]
        push_cast
        field_simp
        ring
  · have es : S ⊆ range (M-1+1) := by
      intro i hi
      have := mem_range.mp (hs hi)
      have ne : i ≠ M := by rintro rfl; contradiction
      exact mem_range.mpr (by omega)
    obtain ⟨r,s⟩ := interp_bound u v hv hu (M-1) d S es hc
    have e := interp_lower u v _ es
    rw [Nat.sub_add_cancel mp] at e
    rw [e]
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ u * (u^(M-1-d) * (u-v)^d / d !) := by gcongr
      _ = _ := by rw [show M-d=M-1-d+1 by omega,pow_succ];ring
termination_by (M,M-d)
decreasing_by all_goals omega
