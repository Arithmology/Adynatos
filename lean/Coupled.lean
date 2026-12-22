import Integrality
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs

namespace Adynatos.Coupled

/-- Both equations use the very same integer quotient. No division at zero. -/
def Joint (d s r : ℤ) := ∃ Q w : ℤ, d*Q=r ∧ w^2=s^2+4*Q

theorem necessary {d s r v : ℤ} (e : d*v*(v+s)=r) : Joint d s r :=
  ⟨v*(v+s),2*v+s,by rw [←e];ring,by ring⟩

theorem parity (a : ℤ) : a^2%2=a%2 := by
  rw [sq,Int.mul_emod]
  rcases (show a%2=0 ∨ a%2=1 by omega) with h|h <;> rw [h] <;> decide

theorem exact_iff {d s r : ℤ} : (∃ v : ℤ, d*v*(v+s)=r) ↔ Joint d s r := by
  constructor
  · rintro ⟨v,h⟩
    exact necessary h
  rintro ⟨Q,w,eq,sq⟩
  have par : (w-s)%2=0 := by have := parity w; have := parity s; omega
  let v := (w-s)/2
  have he : w=2*v+s := by dsimp [v];omega
  rw [he] at sq
  have h : v*(v+s)=Q := by nlinarith
  exact ⟨v,by rw [mul_assoc,h,eq]⟩

theorem unique {d s r : ℤ} (hd : d≠0) (h : Joint d s r) :
    d ∣ r ∧ ∃ w : ℤ, w^2=s^2+4*(r/d) := by
  obtain ⟨Q,w,e,sq⟩ := h
  subst r
  exact ⟨⟨Q,rfl⟩,w,by rw [Int.mul_ediv_cancel_left Q hd];exact sq⟩

theorem gap {w p : ℤ} (hp : 0≤p) (lo : p^2<w^2) (hi : w^2<(p+1)^2) : False := by
  have h : |w|^2=w^2 := sq_abs w
  have := abs_nonneg w
  rcases (show |w|≤p ∨ p+1≤|w| by omega) with a|a <;> nlinarith

/-- A checkable rejection at a single integer parameter. -/
def blocked (d s r p : ℤ) : Bool :=
  if d=0 then decide (r≠0) else
  if d ∣ r then
    let x := s^2+4*(r/d)
    decide (x<0 ∨ (0≤p ∧ p^2<x ∧ x<(p+1)^2))
  else true

theorem point {d s r : ℤ} (p : ℤ) (ok : blocked d s r p = true)
    (h : Joint d s r) : False := by
  by_cases hd : d=0
  · obtain ⟨_,_,e,_⟩ := h
    simp [hd] at e
    simp [blocked,hd,←e] at ok
  obtain ⟨dv,w,sq⟩ := unique hd h
  simp only [blocked, ite_eq_right hd, ite_eq_left dv, decide_eq_true_eq, ←sq] at ok
  rcases ok with neg|⟨p0,lo,hi⟩
  · exact (sq_nonneg _).not_gt neg
  exact gap p0 lo hi

theorem remainder {d s r : ℤ} (sign m p : ℤ) (hs : sign=1 ∨ sign= -1)
    (lo : 0<m*r-p*d) (hi : m*r-p*d<sign*d) (h : Joint d s r) : False := by
  obtain ⟨Q,_,eq,_⟩ := h
  exact Adynatos.Integrality.gap ⟨Q,eq.symm⟩ sign m p hs lo (by omega)

theorem between {d s r : ℤ} (m p g : ℤ) (hd : d≠0)
    (id : d*g=m^2*(d*s^2+4*r)) (hp : 0≤p)
    (lo : p^2<g) (hi : g<(p+1)^2) (h : Joint d s r) : False := by
  obtain ⟨Q,w,e,sq⟩ := h
  have eq : g=(m*w)^2 := by
    apply mul_left_cancel₀ hd
    rw [id,←e,mul_pow, sq]
    ring
  exact gap (w:=m*w) hp (by rwa [←eq]) (by rwa [←eq])

end Adynatos.Coupled
