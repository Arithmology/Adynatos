import Product
import Pin
namespace SignedCubes
open Adynatos
set_option maxHeartbeats 3000000

def OnOne (R a b c : ℤ) := R ∣ a ∨ R ∣ b ∨ R ∣ c

theorem noIntercept {k : ℤ} (res : FullResult k) {K : ℤ} (sg : K=k ∨ K= -k) :
    NoZeroSum 3 K := by
  intro x t eq
  rcases sg with sg|sg
  · have h := (res.2 x t (-(x+t)) (by linear_combination -eq+sg)).1
    simp at h
  · have h := (res.2 (-x) (-t) (x+t) (by linear_combination eq-sg)).1
    rw [show -x+ -t+(x+t)=0 by ring] at h
    simp at h

theorem noCubeK {k K : ℤ} (plan : Pilot k) (sg : K=k ∨ K= -k) : ∀ t : ℤ, t^3 ≠ K := by
  intro t eq
  have d := direct_sound (a:=0) (b:=k) (c:=1) (n:=3) (m:=9) (by decide) plan.2.2
  rcases sg with sg|sg
  · apply d t 0;linear_combination -eq-sg
  · apply d (-t) 0;linear_combination eq+sg

def Restriction (k K s a b c : ℤ) : Prop :=
  ∀ R M q e B : ℤ, 2*s<R → a*b*c=R*M → R=q*s+e → 2*M≤B*(R-2*s) →
    (OnOne R a b c ∨ ∃ p : ℕ, Nat.Prime p ∧ R=p) →
    R≤|e^3+K*q^3| ∧ s≤k+3*B^2*|e| *(|e|+1)

theorem restrict {k K s a b c : ℤ} (plan : Pilot k) (res : FullResult k)
    (sg : K=k ∨ K= -k) (sp : Split K s a b c) : Restriction k K s a b c := by
  obtain ⟨hs,ha,hb,hc,prod⟩ := sp
  intro R M q e B big fact near bound hit
  rw [fact] at prod
  have asgn : Assigned (2*s) R M := by
    rcases hit with hit|⟨p,hp,rfl⟩
    · exact assign ha hb (by omega) hc (by omega) fact hit
    · exact primeAssigned ha hb (by omega) hc hp fact
  have ans := pinBound hs (by decide : (0:ℤ)<3) (by omega) big prod near (noCubeK plan sg)
    (noIntercept res sg) bound asgn
  have hk := plan.1
  rwa [show |K|=k by rcases sg with h|h <;> simp [h,abs_of_pos hk.1]] at ans

/-- N = (k/3)(s*t-1)(s*t+1) with s=k*t². -/
def finiteAttachments (k : ℤ) : Bool :=
  every 40 fun i =>
    let t := 2*((i:ℤ)+1)
    let s := k*t^2
    noAssignment (2*s) (s*t-1) (k/3*(s*t+1)) 30 &&
    noAssignment (2*s) (s*t+1) (k/3*(s*t-1)) 30

def MustSplit (k : ℤ) : Prop :=
  ∀ j a b c : ℤ, 0<j →
    let t := 2*j
    let s := k*t^2
    Split k s a b c →
    ∀ e : ℤ, e=1 ∨ e= -1 →
      let R := s*t+e
      ¬ OnOne R a b c ∧ ¬ ∃ p : ℕ, Nat.Prime p ∧ R=p

theorem mustSplit {k : ℤ} (plan : Pilot k) (res : FullResult k) (mult : k=3*(k/3))
    (ok : finiteAttachments k=true) : MustSplit k := by
  intro j a b c hj
  let t := 2*j
  let s := k*t^2
  intro t' s' sp e he
  let R := s*t+e
  let M := k/3*(s*t-e)
  change Split k s a b c at sp
  have hk := plan.1
  have ss := sp.1
  have fact : a*b*c=R*M := by
    apply Int.eq_of_mul_eq_mul_left (by decide : (3:ℤ)≠0)
    have h := sp.2.2.2.2
    have e2 : e^2=1 := by rcases he with he|he <;> rw [he] <;> norm_num
    unfold R M
    have se : s=k*t^2 := rfl
    linear_combination -h + (s^2*t^2-e^2)*mult + s^2*se + k*e2
  have deny (hit : OnOne R a b c ∨ ∃ p : ℕ, Nat.Prime p ∧ R=p) : False := by
    by_cases small : j≤40
    · have h := atIndex ok (i:=(j-1).toNat) (by omega)
      dsimp only at h
      rw [Int.toNat_of_nonneg (by omega : 0≤j-1),sub_add_cancel] at h
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      have test : noAssignment (2*s) R M 30=true := by
        unfold M R
        rcases he with he|he
        · rw [he];exact h2
        · rw [he,sub_neg_eq_add,←sub_eq_add_neg];exact h1
      apply noAssignment_sound test
      have ht : 2≤t := by unfold t;omega
      have hr : 0<R := by
        have := mul_le_mul_of_nonneg_left ht ss.le
        unfold R
        omega
      rcases hit with hv|⟨p,hp,hR⟩
      · exact assign sp.2.1 sp.2.2.1 (by omega) sp.2.2.2.1 hr fact hv
      · rw [hR] at fact ⊢
        exact primeAssigned sp.2.1 sp.2.2.1 (by omega) sp.2.2.2.1 hp fact
    have ht : 82≤t := by unfold t;omega
    have ls : 82*s≤s*t := mul_le_mul_of_nonneg_right ht ss.le |>.trans_eq (mul_comm t s)
    have big : 2*s<R := by unfold R;omega
    have bound : 2*M≤k*(R-2*s) := by
      have pos : 0 < k/3 := by omega
      have le : 0≤s*t+5*e-6*s := by omega
      unfold M R
      nlinarith only [mul_nonneg pos.le le,congrArg (fun z => z*(s*t+e-2*s)) mult]
    have ans := (restrict plan res (Or.inl rfl) sp R M t e k big fact
      (by unfold R;ring) bound hit).2
    rw [show |e|=1 by rcases he with he|he <;> norm_num [he]] at ans
    have low : 1+6*k<t^2 := by nlinarith
    unfold s at ans
    nlinarith only [ans,mul_lt_mul_of_pos_left low hk.1]
  exact ⟨fun h => deny (Or.inl h), fun h => deny (Or.inr h)⟩

end SignedCubes
