import Rules
import Mathlib.Data.Nat.Prime.Basic

namespace Adynatos
set_option maxHeartbeats 2600000

/-- R divides one of the three factors. Keep the two others in increasing order. -/
def Assigned (L R M : ℤ) := ∃ h x y : ℤ, 0<h ∧ 0<x ∧ x≤y ∧ M=h*x*y ∧
  (y=h*R+x+L ∨ h*R=x+y+L)

theorem assign {a b c L M R : ℤ} (ha : 0<a) (hb : 0<b) (hl : 0≤L)
    (hc : c=a+b+L) (hr : 0<R) (eq : a*b*c=R*M) (dv : R∣a ∨ R∣b ∨ R∣c) :
    Assigned L R M := by
  have pos : 0<c := by omega
  rcases dv with ⟨h,hh⟩|⟨h,hh⟩|⟨h,hh⟩
  · rw [mul_comm] at hh
    refine ⟨h,b,c,pos_of_mul_pos_left (hh ▸ ha) hr.le,hb,by omega,?_,Or.inl (by omega)⟩
    rw [hh] at eq
    apply Int.eq_of_mul_eq_mul_left hr.ne'
    linear_combination -eq
  · rw [mul_comm] at hh
    refine ⟨h,a,c,pos_of_mul_pos_left (hh ▸ hb) hr.le,ha,by omega,?_,Or.inl (by omega)⟩
    rw [hh] at eq
    apply Int.eq_of_mul_eq_mul_left hr.ne'
    linear_combination -eq
  · rw [mul_comm] at hh
    have hpos : 0<h := pos_of_mul_pos_left (hh ▸ pos) hr.le
    have hm : M=h*a*b := by
      rw [hh] at eq
      apply Int.eq_of_mul_eq_mul_left hr.ne'
      linear_combination -eq
    rcases le_total a b with le|le
    · exact ⟨h,a,b,hpos,ha,le,hm,Or.inr (by omega)⟩
    · exact ⟨h,b,a,hpos,hb,le,by linear_combination hm,Or.inr (by omega)⟩

theorem assignmentSize {h x y R L M : ℤ} (hp : 0<h) (hx : 0<x) (xy : x≤y)
    (hl : 0≤L) (hr : 0<R) (eq : M=h*x*y) (sh : y=h*R+x+L ∨ h*R=x+y+L) :
    h*x*(R-L) ≤ 2*M ∧ h*(h*R-L) ≤ 2*M := by
  have a : h*R-L≤2*y := by omega
  have b : R-L≤2*y := by
    have : R≤h*R := by nlinarith
    omega
  constructor
  · nlinarith only [eq,mul_le_mul_of_nonneg_left b (mul_pos hp hx).le]
  · have xy' : y ≤ x*y := by nlinarith
    nlinarith only [eq,mul_le_mul_of_nonneg_left (show h*R-L≤2*(x*y) by omega) hp.le]

/-- At each possible multiple of R, solve the two quadratic equations for the
    remaining factors. Failing a test leaves the assignment undecided. -/
def noAssignment (L R M : ℤ) (H : ℕ) : Bool :=
  let v := (H:ℤ)+1
  decide (0≤L ∧ 0<R ∧ L<v*R ∧ 2*M<v*(v*R-L)) &&
  every H fun i =>
    let h := (i:ℤ)+1
    if M%h≠0 then true else
    nonsq 1 ((h*R-L)^2-4*(M/h)) && nonsq 1 ((h*R+L)^2+4*(M/h))

theorem noAssignment_sound {L R M : ℤ} {H : ℕ} (test : noAssignment L R M H = true) :
    ¬Assigned L R M := by
  rintro ⟨h,x,y,hp,hx,xy,eq,sh⟩
  unfold noAssignment at test
  dsimp only at test
  obtain ⟨bound,rows⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨hl,hr,h1,h2⟩ := of_decide_eq_true bound
  have ub : h≤H := by
    by_contra! hbig
    have cmp : (H:ℤ)+1≤h := by omega
    have le := mul_le_mul_of_nonneg_right cmp hr.le
    have := mul_le_mul cmp (show ((H:ℤ)+1)*R-L≤h*R-L by omega)
      (by omega : 0≤((H:ℤ)+1)*R-L) hp.le
    have := (assignmentSize hp hx xy hl hr eq sh).2
    omega
  have row := atIndex rows (i:=(h-1).toNat) (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0≤h-1),sub_add_cancel] at row
  have hm : M=h*(x*y) := by rw [eq,mul_assoc]
  have dvd := Int.dvd_iff_emod_eq_zero.mp (show h∣M from ⟨x*y,hm⟩)
  rw [ite_eq_right (not_not.mpr dvd),hm,Int.mul_ediv_cancel_left _ hp.ne'] at row
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp row
  rcases sh with sh|sh
  · apply nonsq_sound b (x+y)
    rw [sh]
    ring
  · apply nonsq_sound a (y-x)
    rw [sh]
    ring

/-- A prime divisor is always assigned to a single factor at least once. -/
theorem primeAssigned {L a b c M : ℤ} {p : ℕ} (ha : 0<a) (hb : 0<b) (hl : 0≤L)
    (hc : c=a+b+L) (pp : Nat.Prime p) (eq : a*b*c=(p:ℤ)*M) : Assigned L p M := by
  have dv : p ∣ (a*b*c).natAbs := by
    rw [←Int.natCast_dvd,eq]
    exact Int.dvd_mul_right _ _
  rw [Int.natAbs_mul,Int.natAbs_mul,pp.dvd_mul,pp.dvd_mul] at dv
  apply assign ha hb hl hc (by exact_mod_cast pp.pos) eq
  rw [Int.natCast_dvd,Int.natCast_dvd,Int.natCast_dvd]
  tauto

end Adynatos
