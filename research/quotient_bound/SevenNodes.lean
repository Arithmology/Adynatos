import SevenWeights
import SevenInterp
open Finset Nat
namespace Seven
set_option maxHeartbeats 1500000
noncomputable section

def lo (i : ℕ) := 3*i
def hi (i : ℕ) := 3*i+1
def nodes (n : ℕ) := (range (n+1)).image lo ∪ (range (n+1)).image hi
lemma lo_inj : Function.Injective lo := by unfold Function.Injective lo; intros; omega
lemma hi_inj : Function.Injective hi := by unfold Function.Injective hi; intros; omega
lemma dis (n : ℕ) : Disjoint ((range (n+1)).image lo) ((range (n+1)).image hi) := by
  simp only [disjoint_left,mem_image,lo,hi]
  rintro i ⟨j,_,rfl⟩ ⟨k,_,h⟩; omega
theorem nodecard (n : ℕ) : (nodes n).card = 2*n+1+1 := by
  rw [nodes,card_union_of_disjoint (dis n),card_image_of_injective _ lo_inj,card_image_of_injective _ hi_inj,card_range];omega
lemma node_sub (n : ℕ) : nodes n ⊆ range (3*n+1+1) := by
  intro i
  simp only [nodes,mem_union,mem_image,mem_range,lo,hi]
  rintro (⟨j,h,rfl⟩|⟨j,h,rfl⟩) <;> omega
lemma refl_node {n i : ℕ} (h : i ∈ nodes n) : 3*n+1-i ∈ nodes n := by
  simp only [nodes,mem_union,mem_image,mem_range,lo,hi] at *
  rcases h with ⟨j,h,rfl⟩|⟨j,h,rfl⟩
  · exact Or.inr ⟨n-j,by omega,by omega⟩
  · exact Or.inl ⟨n-j,by omega,by omega⟩

theorem flip_den {n i : ℕ} (h : i ∈ nodes n) :
    den (nodes n) (3*n+1-i) = - den (nodes n) i := by
  have bi := mem_range.mp (node_sub n h)
  let M := 3*n+1
  have r {a b : ℕ} (h : b ∈ (nodes n).erase a) (ha : a ≤ M) :
      M-b ∈ (nodes n).erase (M-a) := by
    obtain ⟨ne,hb⟩ := mem_erase.mp h
    have := mem_range.mp (node_sub n hb)
    exact mem_erase.mpr ⟨by unfold M at *;omega,refl_node hb⟩
  have h1 : M-(M-i) = i := by unfold M;omega
  have e : (∏ j ∈ (nodes n).erase i, -((i:ℝ)-j)) = den (nodes n) (M-i) := by
    refine prod_bij' (fun j _ => M-j) (fun j _ => M-j) (fun _ hj => r hj (by unfold M;omega)) ?_ ?_ ?_ ?_
    · intro j hj
      simpa only [h1] using r hj (Nat.sub_le M i)
    · intro j hj
      have := mem_range.mp (node_sub n (mem_erase.mp hj).2)
      unfold M;omega
    · intro j hj
      have := mem_range.mp (node_sub n (mem_erase.mp hj).2)
      unfold M;omega
    · intro j hj
      have := mem_range.mp (node_sub n (mem_erase.mp hj).2)
      unfold M
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];ring
  rw [prod_neg,card_erase_of_mem h,nodecard,Nat.add_sub_cancel,pow_succ,pow_mul] at e
  norm_num at e
  exact e.symm

lemma across (i j : ℕ) :
    (∏ k ∈ range (i+j+1), ((lo i:ℝ)-hi k)) =
    (seqP 2 i:ℝ) * ((-1:ℝ) * ((-1:ℝ)^j * seqP 4 j)) := by
  rw [show i+j+1=i+(j+1) by omega,prod_range_add]
  congr 1
  · rw [← prod_range_reflect,seqP,Nat.cast_prod]
    refine prod_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    unfold lo hi
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast;ring
  · rw [prod_range_succ',seqP,Nat.cast_prod]
    rw [show (-1:ℝ)^j = ∏ _k ∈ range j,(-1:ℝ) by simp,← prod_mul_distrib,mul_comm (-1:ℝ)]
    congr 1
    · refine prod_congr rfl fun k _ => ?_
      unfold lo hi;push_cast;ring
    · unfold lo hi;push_cast;ring

theorem low_den {n i : ℕ} (h : i ≤ n) :
    den (nodes n) (lo i) =
    -(3^n * (i !:ℝ) * (n-i)! * seqP 2 i * seqP 4 (n-i)) := by
  have hn : lo i ∉ (range (n+1)).image hi :=
    disjoint_left.mp (dis n) (mem_image_of_mem lo (mem_range.mpr (by omega)))
  have d := across i (n-i)
  rw [Nat.add_sub_of_le h] at d
  have hb : i ∈ range (n+1) := by simpa
  unfold den nodes
  rw [erase_union_distrib,erase_eq_of_notMem hn,prod_union ((dis n).mono_left (erase_subset _ _)),
    ← image_erase lo_inj,prod_image lo_inj.injOn,prod_image hi_inj.injOn,d]
  have e : (∏ j ∈ (range (n+1)).erase i, ((lo i:ℝ)-lo j)) = 3^n * den (range (n+1)) i := by
    unfold den
    rw [show (3:ℝ)^n = ∏ _j ∈ (range (n+1)).erase i,(3:ℝ) by rw [prod_const,card_erase_of_mem hb,card_range,Nat.add_sub_cancel],← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    unfold lo;push_cast;ring
  rw [e,den_range h]
  have sq : ((-1:ℝ)^(n-i))^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];norm_num
  linear_combination -(3^n * (i !:ℝ) * (n-i)! * seqP 2 i * seqP 4 (n-i)) * sq

theorem weight_identity {n i : ℕ} (h : i ≤ n) :
    (wt n i:ℝ) * den (nodes n) (lo i) = -(scale n:ℝ) := by
  rw [low_den h,mul_neg,neg_inj]
  unfold scale
  norm_cast
  let j := n-i
  have b1 : seqP 2 i * blockP 2 i j = seqP 2 n := by rw [block_split,show i+j=n by omega]
  have b2 : seqP 4 j * blockP 4 j i = seqP 4 n := by rw [block_split,show j+i=n by omega]
  have eq : n.choose i * i ! * j ! = part n * rest n := by rw [splitF]; exact choose_mul_factorial_mul_factorial h
  apply Nat.eq_of_mul_eq_mul_left (rest_pos n)
  rw [← b1,← b2,← mul_assoc,wt_exact h]
  unfold raw
  change n.choose i * blockP 2 i j * blockP 4 j i * (3^n * i ! * j ! * seqP 2 i * seqP 4 j) = _
  calc
    _ = (n.choose i * i ! * j !) * (3^n * seqP 2 i * blockP 2 i j * seqP 4 j * blockP 4 j i) := by ring
    _ = _ := by rw [eq];ring

def form (n : ℕ) (X Y : ℝ) := ∑ i ∈ range (n+1), (wt n i : ℝ) * X^i * Y^(n-i)

theorem error_identity (n : ℕ) (u v : ℝ) :
    u * form n (v^3) (u^3) - v * form n (u^3) (v^3) =
      scale n * interp u v (3*n+1) (nodes n) := by
  let f (i : ℕ) := u^i * v^(3*n+1-i) / den (nodes n) i
  have e : interp u v (3*n+1) (nodes n) =
      ∑ i ∈ range (n+1), (f (lo i) + f (hi (n-i))) := by
    change (∑ i ∈ (range (n+1)).image lo ∪ (range (n+1)).image hi, f i) = _
    rw [sum_union (dis n),sum_image lo_inj.injOn,sum_image hi_inj.injOn,sum_add_distrib]
    congr 1
    exact (sum_range_reflect (fun j => f (hi j)) (n+1)).symm
  rw [e,form,form,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i hi' => ?_
  have h : i ≤ n := by simpa using hi'
  have hn : lo i ∈ nodes n := mem_union_left _ (mem_image_of_mem lo hi')
  have hh := flip_den hn
  rw [show 3*n+1-lo i = hi (n-i) by unfold lo hi;omega] at hh
  unfold f
  rw [hh,show 3*n+1-lo i = 3*(n-i)+1 by unfold lo;omega,
      show 3*n+1-hi (n-i) = 3*i by unfold hi;omega]
  rw [show hi (n-i) = 3*(n-i)+1 by rfl,show lo i = 3*i by rfl]
  rw [neg_inj.mp (show -(scale n:ℝ) = -(-(wt n i:ℝ) * den (nodes n) (lo i)) by rw [neg_mul,neg_neg,weight_identity h])]
  change _ = (-(wt n i:ℝ) * den (nodes n) (3*i)) * _
  have hnz := den_ne (nodes n) (3*i)
  simp only [pow_succ,pow_mul]
  field_simp
  ring
