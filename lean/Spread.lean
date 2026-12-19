import Rules
import Mathlib.Data.Nat.Prime.Basic

namespace Adynatos
set_option maxHeartbeats 3000000

/-- Symmetric factor constraints. One factor exceeds the other two combined by L.
    No positive common divisor is larger than G. -/
def Shape (L G a b c : ℤ) : Prop :=
  0<a ∧ 0<b ∧ 0<c ∧ (a=b+c+L ∨ b=a+c+L ∨ c=a+b+L) ∧
  ∀ r : ℤ, 0<r → r ∣ a → r ∣ b → r ∣ c → r≤G

theorem swapAB {L G a b c : ℤ} (h : Shape L G a b c) : Shape L G b a c := by
  obtain ⟨ha,hb,hc,e,g⟩ := h
  exact ⟨hb,ha,hc,by omega,fun r hr db da dc => g r hr da db dc⟩

theorem swapBC {L G a b c : ℤ} (h : Shape L G a b c) : Shape L G a c b := by
  obtain ⟨ha,hb,hc,e,g⟩ := h
  exact ⟨ha,hc,hb,by omega,fun r hr da dc db => g r hr da db dc⟩

def spreadLimit (L G m : ℤ) := m*G*(m+1)*(L+G*m)^2

/-- The factor sharing a divisor with each of the others has small content.
    This version requires only an ordered chain of divisors, with no primality. -/
theorem orderedSpread {L G m a b c r t v : ℤ} (sh : Shape L G a b c)
    (hl : 0≤L) (hm : 0<m) (hr : 0<r) (ht : 0<t) (hv : 0<v)
    (h1 : r∣t) (h2 : t∣v) (da : r∣a) (db : t∣b) (dc : v∣c)
    (prod : a*b*c=m*(r*t*v)) : a*b*c ≤ spreadLimit L G m := by
  obtain ⟨ha,hb,hc,e,g⟩ := sh
  have rg := g r hr da (dvd_trans h1 db) (dvd_trans (dvd_trans h1 h2) dc)
  have gp : 0<G := by omega
  have lb := Int.le_of_dvd hb db
  have lc := Int.le_of_dvd hc dc
  have la := Int.le_of_dvd ha da
  have aa : a ≤ m*r := by
    apply le_of_mul_le_mul_right _ (mul_pos ht hv)
    have h := mul_le_mul lb lc hv.le hb.le
    nlinarith only [prod,mul_le_mul_of_nonneg_left h ha.le]
  have bb : b ≤ m*t := by
    apply le_of_mul_le_mul_right _ (mul_pos hr hv)
    have h := mul_le_mul la lc hv.le ha.le
    nlinarith only [prod,mul_le_mul_of_nonneg_left h hb.le]
  have ub : a ≤ G*m := by nlinarith only [aa,mul_le_mul_of_nonneg_right rg hm.le]
  have ts : t≤L+G*m := by
    have dt := dvd_trans h2 dc
    rcases e with e1|e2|e3
    · have h := Int.le_of_dvd (show 0<b+c by omega) (Int.dvd_add db dt)
      omega
    · have h := Int.le_of_dvd (show 0<b-c by omega) (Int.dvd_sub db dt)
      omega
    · have h := Int.le_of_dvd (show 0<c-b by omega) (Int.dvd_sub dt db)
      omega
  have vs : v≤(m+1)*(L+G*m) := by
    have h := mul_le_mul_of_nonneg_left ts hm.le
    have ac : c≤a+b+L := by omega
    nlinarith only [h,bb,ub,ac,lc]
  have x := mul_le_mul rg ts ht.le gp.le
  have y := mul_le_mul x vs hv.le (show 0≤G*(L+G*m) by positivity)
  unfold spreadLimit
  nlinarith only [prod,mul_le_mul_of_nonneg_left y hm.le]

/-- Order the prime-power contributions without choosing a largest factor. -/
theorem onPrimePower {L G m a b c : ℤ} {p n : ℕ} (sh : Shape L G a b c)
    (prime : Nat.Prime p) (eq : a*b*c=m*(p:ℤ)^n) (P : ℤ → Prop)
    (step : ∀ {a b c r t v : ℤ}, Shape L G a b c → 0<r → 0<t → 0<v →
      r∣t → t∣v → r∣a → t∣b → v∣c → a*b*c=m*(r*t*v) → P (a*b*c)) : P (a*b*c) := by
  have ha := sh.1
  have hb := sh.2.1
  have hc := sh.2.2.1
  have hdiv : p^n ∣ (a*b*c).natAbs := by
    rw [←Int.natCast_dvd,Int.natCast_pow,eq]
    exact Int.dvd_mul_left _ _
  rw [Int.natAbs_mul,Int.natAbs_mul] at hdiv
  obtain ⟨x,z,dx,dz,eq1⟩ := Nat.dvd_mul.mp hdiv
  obtain ⟨y,w,dy,dw,eq2⟩ := Nat.dvd_mul.mp dx
  have e : y*w*z=p^n := by rw [eq2,eq1]
  have py : y∣p^n := ⟨w*z,by rw [←e,mul_assoc]⟩
  have pw : w∣p^n := ⟨y*z,by rw [←e];ring⟩
  have pz : z∣p^n := ⟨y*w,by rw [←e];ring⟩
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow prime).mp py
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow prime).mp pw
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow prime).mp pz
  let v (i : ℕ) : ℤ := ↑(p^i)
  have pos (i : ℕ) : 0<v i := by
    have pp := prime.pos
    unfold v
    positivity
  have chain {i j : ℕ} (lt : i≤j) : v i ∣ v j := by
    unfold v
    exact_mod_cast Nat.pow_dvd_pow p lt
  have da : v i∣a := Int.natCast_dvd.mpr dy
  have db : v j∣b := Int.natCast_dvd.mpr dw
  have dc : v k∣c := Int.natCast_dvd.mpr dz
  have pr : a*b*c=m*(v i*v j*v k) := by
    rw [eq]
    unfold v
    rw [←Int.natCast_mul,←Int.natCast_mul,e,Int.natCast_pow]
  rcases le_total i j with ij|ji
  · rcases le_total j k with jk|kj
    · exact step sh (pos _) (pos _) (pos _) (chain ij) (chain jk) da db dc pr
    rcases le_total i k with ik|ki
    · rw [mul_right_comm a b c]
      exact step (swapBC sh) (pos _) (pos _) (pos _) (chain ik) (chain kj) da dc db
        (by linear_combination pr)
    rw [show a*b*c=c*a*b by ring]
    exact step (swapAB (swapBC sh)) (pos _) (pos _) (pos _) (chain ki) (chain ij)
      dc da db (by linear_combination pr)
  rcases le_total i k with ik|ki
  · rw [mul_comm a b]
    exact step (swapAB sh) (pos _) (pos _) (pos _) (chain ji) (chain ik)
      db da dc (by linear_combination pr)
  rcases le_total j k with jk|kj
  · rw [show a*b*c=b*c*a by ring]
    exact step (swapBC (swapAB sh)) (pos _) (pos _) (pos _) (chain jk) (chain ki)
      db dc da (by linear_combination pr)
  rw [show a*b*c=c*b*a by ring]
  exact step (swapAB (swapBC (swapAB sh))) (pos _) (pos _) (pos _) (chain kj) (chain ji)
    dc db da (by linear_combination pr)

theorem spread {L G m a b c : ℤ} {p n : ℕ} (sh : Shape L G a b c)
    (hl : 0≤L) (hm : 0<m) (prime : Nat.Prime p)
    (eq : a*b*c=m*(p:ℤ)^n) : a*b*c ≤ spreadLimit L G m :=
  onPrimePower sh prime eq (fun N => N ≤ spreadLimit L G m)
    (fun h => orderedSpread h hl hm)

end Adynatos
