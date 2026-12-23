import SevenBase
open Finset Nat
namespace Seven
set_option maxHeartbeats 1500000

def part (n : ℕ) := 3 ^ (n !).factorization 3
def rest (n : ℕ) := n ! / part n
theorem splitF (n : ℕ) : part n * rest n = n ! := ordProj_mul_ordCompl_eq_self _ _
theorem part_pos (n : ℕ) : 0 < part n := by unfold part; positivity
theorem rest_pos (n : ℕ) : 0 < rest n := by
  have h := factorial_pos n
  rw [← splitF] at h
  exact Nat.pos_of_mul_pos_left h
theorem rest3 (n : ℕ) : Coprime 3 (rest n) :=
  coprime_ordCompl prime_three (factorial_ne_zero _)

def seqP (c m : ℕ) := ∏ i ∈ range m, (3*i+c)
def blockP (c i j : ℕ) := seqP (3*i+c) j
theorem block_split (c i j : ℕ) : seqP c i * blockP c i j = seqP c (i+j) := by
  unfold blockP seqP
  rw [prod_range_add]
  congr 1
  apply prod_congr rfl
  intros;ring

theorem seq3 {c : ℕ} (hc : ¬3 ∣ c) (m : ℕ) : Coprime 3 (seqP c m) := by
  induction m with
  | zero => simp [seqP]
  | succ m ih =>
    unfold seqP at *
    rw [prod_range_succ,coprime_mul_iff_right]
    exact ⟨ih, prime_three.coprime_iff_not_dvd.mpr (by omega)⟩

theorem seq_mod (c n : ℕ) : ∃ t : ℕ, seqP c n ≡ 3^n * t.ascFactorial n [MOD rest n] := by
  have h := prime_three.coprime_iff_not_dvd.mp (rest3 n)
  have ex : ∃ t : ℕ, 3*t ≡ 1 [MOD rest n] := by
    have e : ∃ t k : ℕ, 3*t = 1 + k*rest n := by
      by_cases h1 : rest n % 3 = 1
      · exact ⟨(1+2*rest n)/3,2,by omega⟩
      · exact ⟨(1+rest n)/3,1,by omega⟩
    obtain ⟨t,k,ht⟩ := e
    refine ⟨t,?_⟩
    rw [ht]
    simp [Nat.ModEq,Nat.add_mod]
  obtain ⟨i,hi⟩ := ex
  refine ⟨c*i,?_⟩
  have he : c ≡ 3*(c*i) [MOD rest n] := by
    rw [mul_left_comm]
    simpa using hi.symm.mul_left c
  suffices ∀ j, seqP c j ≡ 3^j * (c*i).ascFactorial j [MOD rest n] from this n
  intro j
  induction j with
  | zero => simp [seqP,Nat.ModEq]
  | succ j ih =>
    have H := ih.mul (he.add_left (3*j))
    unfold seqP at *
    rw [prod_range_succ,pow_succ,ascFactorial_succ]
    convert H using 1
    ring

theorem seq_div (c n : ℕ) : rest n ∣ seqP c n := by
  obtain ⟨t,h⟩ := seq_mod c n
  apply (h.dvd_iff dvd_rfl).mpr
  apply dvd_mul_of_dvd_right
  apply dvd_trans _ (factorial_dvd_ascFactorial t n)
  rw [← splitF]
  exact dvd_mul_left _ _

def raw (n i : ℕ) := n.choose i * blockP 2 i (n-i) * blockP 4 (n-i) i
def wt (n i : ℕ) := raw n i / rest n

theorem wt_exact {n i : ℕ} (hi : i ≤ n) : rest n * wt n i = raw n i := by
  apply Nat.mul_div_cancel'
  have di : i ! ∣ part i * blockP 4 (n-i) i := by
    rw [← splitF]
    exact Nat.mul_dvd_mul dvd_rfl (seq_div _ _)
  have dj : (n-i)! ∣ part (n-i) * blockP 2 i (n-i) := by
    rw [← splitF]
    exact Nat.mul_dvd_mul dvd_rfl (seq_div _ _)
  have e : n ! ∣ 3^((i !).factorization 3 + ((n-i)!).factorization 3) * raw n i := by
    have h := Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl (n.choose i)) di) dj
    rw [choose_mul_factorial_mul_factorial hi] at h
    convert h using 1
    unfold part raw
    rw [pow_add]; ring
  exact ((rest3 n).symm.pow_right _).dvd_of_dvd_mul_left
    (dvd_trans (by rw [← splitF]; exact dvd_mul_left _ _) e)

theorem wt0 (n : ℕ) : ¬3 ∣ wt n 0 := by
  have h := wt_exact (Nat.zero_le n)
  simp [raw,blockP,show ∀ c,seqP c 0=1 by simp [seqP]] at h
  intro hd
  apply prime_three.coprime_iff_not_dvd.mp (seq3 (c:=2) (by decide) n)
  rw [← h]
  exact dvd_mul_of_dvd_right hd _

theorem part_bound (n : ℕ) : part n ≤ 2^n := by
  let l := (n !).factorization 3
  have h : l ≤ n / 2 := factorization_factorial_le_div_pred prime_three n
  calc
    part n ≤ (2^2)^l := by unfold part; gcongr; norm_num
    _ ≤ 2^n := by rw [← pow_mul];gcongr;omega

theorem block_bound {c : ℕ} (hc : c ≤ 4) (i j : ℕ) :
    blockP c i j * i ! ≤ 4^j * (i+j)! := by
  induction j with
  | zero => simp [blockP,seqP]
  | succ j ih =>
    unfold blockP seqP at *
    rw [prod_range_succ,pow_succ,← Nat.add_assoc i j 1,factorial_succ]
    have h : 3*j+(3*i+c) ≤ 4*(i+j+1) := by omega
    convert Nat.mul_le_mul ih h using 1 <;> ring

theorem wt_bound {n i : ℕ} (hi : i ≤ n) : wt n i ≤ 16^n * n.choose i := by
  let j := n-i
  have ij : i+j=n := by omega
  have ji : j+i=n := by omega
  have b1 := block_bound (c:=2) (by decide) i j
  have b2 := block_bound (c:=4) (by decide) j i
  rw [ij] at b1
  rw [ji] at b2
  have hc : n.choose i * i ! * j ! = n ! := choose_mul_factorial_mul_factorial hi
  apply Nat.le_of_mul_le_mul_left _ (rest_pos n)
  rw [wt_exact hi]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (factorial_pos i) (factorial_pos j))
  calc
    _ = n.choose i * (blockP 2 i j * i !) * (blockP 4 j i * j !) := by unfold raw; dsimp [j];ring
    _ ≤ n.choose i * (4^j * n !) * (4^i * n !) := by gcongr
    _ = 4^n * n.choose i * (n ! * (part n * rest n)) := by
      rw [splitF,show 4^n = 4^j * 4^i by rw [← pow_add,ji]]; ring
    _ ≤ 4^n * 2^n * (n ! * (2^n * rest n)) := by gcongr; exact choose_le_two_pow _ _;exact part_bound _
    _ = _ := by
      rw [show (16:ℕ)^n = 4^n*2^n*2^n by rw [← mul_pow,← mul_pow];rfl]
      rw [← hc];ring

theorem wt_sum (n : ℕ) : (∑ i ∈ range (n+1), wt n i) ≤ 32^n := by
  calc
    _ ≤ ∑ i ∈ range (n+1), 16^n * n.choose i := sum_le_sum fun i hi => wt_bound (by simpa using hi)
    _ = _ := by rw [← mul_sum, sum_range_choose,← mul_pow];rfl

def scale (n : ℕ) := 3^n * part n * (seqP 2 n * seqP 4 n)

theorem seq_pair (n : ℕ) : seqP 2 n * seqP 4 n ≤ 9^n * (n !)^2 := by
  induction n with
  | zero => simp [seqP]
  | succ n ih =>
    unfold seqP at *
    rw [prod_range_succ,prod_range_succ,pow_succ,factorial_succ]
    have e : (3*n+2)*(3*n+4) ≤ 9*(n+1)^2 := by nlinarith
    convert Nat.mul_le_mul ih e using 1 <;> ring

theorem scale_bound (n : ℕ) : scale n ≤ 14^n * (2*n+1)! := by
  have h : 4^n ≤ (2*n+1) * n.centralBinom := by
    by_cases hn : 4 ≤ n
    · exact (four_pow_lt_mul_centralBinom n hn).le.trans (by gcongr;omega)
    interval_cases n <;> decide
  calc
    _ ≤ 3^n * 2^n * (9^n * (n !)^2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (part_bound _)) (seq_pair _)
    _ = 54^n * (n !)^2 := by rw [← mul_assoc,← mul_pow,← mul_pow];rfl
    _ ≤ (14^n * 4^n) * (n !)^2 := by rw [← mul_pow];gcongr;norm_num
    _ ≤ 14^n * ((2*n+1) * n.centralBinom) * (n !)^2 := by gcongr
    _ = _ := by
      have hh : n.centralBinom * n ! * n ! = (2*n)! := by
        simpa [centralBinom,show 2*n-n=n by omega] using (choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega))
      rw [factorial_succ,← hh];ring
