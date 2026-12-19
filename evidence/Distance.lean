import Exact
namespace SignedCubes
open Adynatos
set_option maxHeartbeats 4200000

/-- No large assigned divisor can have a small fixed distance from a multiple of s. -/
def Separation (k s a b c : ℤ) := ∀ R M q : ℤ, 2*s<R → a*b*c=R*M →
    (OnOne R a b c ∨ ∃ p : ℕ, Nat.Prime p ∧ R=p) →
    let E := |R-q*s|
    s ≤ E^3 ∨ s ≤ k+192*k^2*E*(E+1)

theorem separated {k K s a b c : ℤ} (hk : 0<k) (sg : K=k ∨ K= -k)
    (sp : Split K s a b c) (res : Restriction k K s a b c) : Separation k s a b c := by
  intro R M q big prod hit
  let e := R-q*s
  let E := |e|
  have hs := sp.1
  have pos : 0<R := by omega
  have hK : |K|=k := by rcases sg with sg|sg <;> simp [sg,abs_of_pos hk]
  have near : R=q*s+e := by unfold e;ring
  have mc : s^3-K=3*(R*M) := by rw [←prod];exact sp.2.2.2.2
  have mp : 0<M := by
    have := sp.2.1
    have := sp.2.2.1
    have := sp.2.2.2.1
    apply pos_of_mul_pos_right _ pos.le
    rw [←prod]
    have cp : 0<c := by omega
    positivity
  have ini := res R M q e (2*M) big prod near (by
    nlinarith only [mul_le_mul_of_nonneg_left (show 1≤R-2*s by omega) mp.le]) hit
  change s≤E^3 ∨ s≤k+192*k^2*E*(E+1)
  by_cases small : s≤E^3
  · exact Or.inl small
  right
  have ep : 0≤E := abs_nonneg _
  by_cases zero : E=0
  · have u := ini.2
    change s≤k+3*(2*M)^2*E*(E+1) at u
    simpa [zero] using u
  have lo : 1≤E := by omega
  have et : E<s := by
    by_contra! h
    have he := cubeMono h
    have es := mul_le_mul_of_nonneg_left (show 1≤s^2 by nlinarith) hs.le
    nlinarith only [es,he,small]
  have le : e≤E := le_abs_self e
  have ne : -e≤E := neg_le_abs e
  have qp : 0<q := pos_of_mul_pos_left (show 0<q*s by omega) hs.le
  have ee : |e^3|=E^3 := by
    unfold E
    rcases le_total 0 e with h|h
    · rw [abs_of_nonneg h,abs_of_nonneg (by positivity : 0≤e^3)]
    · rw [abs_of_nonpos h,abs_of_nonpos (cubeMono h |>.trans (by norm_num))]
      ring
  have km : |K*q^3|=k*q^3 := by
    rcases sg with h|h
    · rw [h,abs_of_pos (by positivity : 0<k*q^3)]
    · rw [h,neg_mul,abs_neg,abs_of_pos (by positivity : 0<k*q^3)]
  have raw := le_trans ini.1 (abs_add_le (e^3) (K*q^3))
  rw [ee,km] at raw
  by_cases mid : R<4*s
  · have qu : q≤4 := by
      by_contra! l
      have := mul_le_mul_of_nonneg_right (show 5≤q by omega) hs.le
      omega
    have q3 := mul_le_mul_of_nonneg_left (cubeMono qu) hk.le
    have low : 1≤E*(E+1) := by nlinarith
    have hi := mul_le_mul_of_nonneg_left low (sq_nonneg k)
    nlinarith only [q3,hi,raw,small,big,hk,show k≤k^2 by nlinarith]
  have u1 : R≤2*k*q^3 := by linarith only [big,small,raw]
  have u2 : 4*(q*s)≤5*R := by omega
  have u3 := mul_le_mul_of_nonneg_left (cubeMono u2) hk.le
  have u4 := mul_le_mul_of_nonneg_right u1 (show 0≤s^3 by positivity)
  have ss : s^3≤4*k*R^2 := by
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [u3,u4,mul_nonneg hk.le (show 0≤R^3 by positivity)]
  have lim : 2*M ≤ 8*k*(R-2*s) := by
    apply le_of_mul_le_mul_left _ pos
    have aux := mul_le_mul_of_nonneg_left (show 1≤R^2 by nlinarith) hk.le
    have mid' := mul_le_mul_of_nonneg_left (show 4*s≤R by omega)
      (show 0≤k*R by positivity)
    have hK' : -K≤k := by omega
    nlinarith only [mc,ss,aux,mid',hK',hk]
  have last := (res R M q e (8*k) big prod near lim hit).2
  change s ≤ k+3*(8*k)^2*E*(E+1) at last
  linarith only [last]

def AdditiveResult (k n : ℤ) := JointResult k n ∧
  ∀ K s a b c : ℤ, (K=k ∨ K= -k) → Split K s a b c → Separation k s a b c

theorem additive {k n : ℤ} (hk : k=3*n) (plan : Pilot k) (test : contentTest k=true)
    (win : window k 204=true) (ok : finiteAttachments k=true) : AdditiveResult k n := by
  have res := joint hk plan test win ok
  exact ⟨res,fun K s a b c sg sp =>
    separated plan.1.1 sg sp (res.2.2.1 K s a b c sg sp)⟩

theorem noSlice {k n : ℤ} (res : AdditiveResult k n)
    (deny : ExcludedBalance [0,0,8*k] [-n,0,0,0,0,0,64*n*k^2]) :
    ∀ x y z j : ℤ, x^3+y^3+z^3=k → x+y+z ≠ k*(2*j)^2 := by
  intro x y z j eq he
  obtain ⟨a,b,hit⟩ := (res.1.2.1 j).mp ⟨x,y,z,eq,he⟩
  exact deny j a b hit

theorem sliceFilter {k n : ℤ} (res : AdditiveResult k n)
    {m : ℕ} {keep : List ℤ} (pm : 0<m)
    (test : filterBalance [0,0,8*k] [-n,0,0,0,0,0,64*n*k^2] m keep=true) :
    ∀ x y z j : ℤ, x^3+y^3+z^3=k → x+y+z=k*(2*j)^2 → j%(m:ℤ) ∈ keep := by
  intro x y z j eq he
  obtain ⟨a,b,hit⟩ := (res.1.2.1 j).mp ⟨x,y,z,eq,he⟩
  exact keepBalance pm test hit

theorem baseFilter {k n : ℤ} (hk : k=3*n) {m : ℕ} {keep : List ℤ} (pm : 0<m)
    (test : filterBalance [0,6] [-n,0,0,9] m keep=true) :
    ∀ x y z : ℤ, x^3+y^3+z^3=k → ((x+y+z)/3)%(m:ℤ) ∈ keep := by
  intro x y z eq
  obtain ⟨t,ht,hit⟩ := forward hk eq
  rw [ht,Int.mul_ediv_cancel_left _ (by decide : (3:ℤ)≠0)]
  exact keepBalance pm test hit

end SignedCubes
