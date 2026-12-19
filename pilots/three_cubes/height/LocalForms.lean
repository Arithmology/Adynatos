import Links

/- General obstruction test for homogeneous ternary forms, independent of the pilot. -/
namespace Adynatos.LocalForms

set_option maxHeartbeats 3000000

def Respects (F : ℤ → ℤ → ℤ → ℤ) : Prop :=
  ∀ {m x y z u v w : ℤ}, x ≡ u [ZMOD m] → y ≡ v [ZMOD m] → z ≡ w [ZMOD m] →
    F x y z ≡ F u v w [ZMOD m]

def Homogeneous (F : ℤ → ℤ → ℤ → ℤ) (r : ℕ) : Prop :=
  ∀ q x y z : ℤ, F (q*x) (q*y) (q*z) = q^r * F x y z

/-- Split m into a factor coprime to d and a factor supported on divisors of d. -/
theorem partition (d m : ℕ) (hm : 0 < m) :
    ∃ u v n : ℕ, m = u*v ∧ u.Coprime d ∧ 0 < n ∧ v ∣ d^n := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m.gcd d = 1
    · exact ⟨m,1,1,by simp,h,by decide,one_dvd _⟩
    let g := m.gcd d
    have hg : 0 < g := Nat.gcd_pos_of_pos_left d hm
    have big : 1 < g := by change g ≠ 1 at h; omega
    have dv : g ∣ m := Nat.gcd_dvd_left m d
    obtain ⟨u,v,n,hq,co,pv,vd⟩ :=
      ih (m/g) (Nat.div_lt_self hm big) (Nat.div_pos (Nat.le_of_dvd hm dv) hg)
    refine ⟨u,v*g,n+1,?_,co,by omega,?_⟩
    · rw [← mul_assoc, ← hq, Nat.div_mul_cancel dv]
    · rw [pow_succ]
      exact Nat.mul_dvd_mul vd (Nat.gcd_dvd_right m d)

theorem inv {u d : ℕ} (co : u.Coprime d) :
    (u.gcdB d) * (d:ℤ) ≡ 1 [ZMOD (u:ℤ)] := by
  have be := Nat.gcd_eq_gcd_ab u d
  rw [co.gcd_eq_one, Nat.cast_one] at be
  apply Int.modEq_iff_dvd.mpr
  exact ⟨u.gcdA d, by linear_combination be⟩

theorem combine {u v : ℕ} (co : u.Coprime v) (hp : 0 < u*v) (a b L : ℤ) :
    ∃ w : ℤ, L < w ∧ w ≡ a [ZMOD (u:ℤ)] ∧ w ≡ b [ZMOD (v:ℤ)] := by
  have be := Nat.gcd_eq_gcd_ab u v
  rw [co.gcd_eq_one, Nat.cast_one] at be
  let z := a + (u:ℤ) * (u.gcdA v) * (b-a)
  let r := |L-z| + 1
  refine ⟨z + (u:ℤ)*v*r, ?_, ?_, ?_⟩
  · have one : (1:ℤ) ≤ (u:ℤ)*v := by exact_mod_cast hp
    have pos : 0 < r := by unfold r; have := abs_nonneg (L-z); omega
    have high := mul_le_mul_of_nonneg_right one pos.le
    have := le_abs_self (L-z)
    unfold r at *
    omega
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-(u.gcdA v)*(b-a) - (v:ℤ)*r, by unfold z; ring⟩
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨(u.gcdB v)*(b-a) - (u:ℤ)*r, ?_⟩
    unfold z
    linear_combination (b-a)*be

theorem scale {F : ℤ → ℤ → ℤ → ℤ} {r : ℕ} (hom : Homogeneous F r)
    {k x y z : ℤ} {u d : ℕ} (co : u.Coprime d) (pt : F x y z = k * (d:ℤ)^r) :
    ∃ a b c : ℤ, F a b c ≡ k [ZMOD (u:ℤ)] := by
  let q := u.gcdB d
  refine ⟨q*x,q*y,q*z,?_⟩
  rw [hom, pt, show q^r * (k * (d:ℤ)^r) = k * (q*(d:ℤ))^r by ring]
  simpa only [one_pow,mul_one] using ((inv co).pow r).mul_left k

theorem chain {a b c m : ℤ} (ab : a ≡ b [ZMOD m]) (bc : b ≡ c [ZMOD m]) :
    a ≡ c [ZMOD m] := by
  apply Int.modEq_iff_dvd.mpr
  by_contra fail
  exact AdynatosClaim_merge_mod a b c m ab bc fail

/-- Two points with coprime denominators provide arbitrarily large, ordered
    representatives modulo every positive modulus. -/
theorem everyModulus {F : ℤ → ℤ → ℤ → ℤ} {r : ℕ} (resp : Respects F)
    (hom : Homogeneous F r) {k x y z X Y Z : ℤ} {d e : ℕ} (de : d.Coprime e)
    (first : F x y z = k * (d:ℤ)^r) (second : F X Y Z = k * (e:ℤ)^r)
    (m : ℕ) (hm : 0 < m) (L : ℤ) :
    ∃ t a b : ℤ, L < t ∧ t < a ∧ a < b ∧ F t a b ≡ k [ZMOD (m:ℤ)] := by
  obtain ⟨u,v,n,mul,ud,hn,vd⟩ := partition d m hm
  have ve : v.Coprime e := by
    by_contra bad
    exact AdynatosClaim_coprime_left d e v n de hn vd bad
  have uv : u.Coprime v := by
    by_contra bad
    exact AdynatosClaim_coprime_right u d v n ud hn vd bad
  rw [mul] at hm
  obtain ⟨t₁,a₁,b₁,h₁⟩ := scale hom ud first
  obtain ⟨t₂,a₂,b₂,h₂⟩ := scale hom ve second
  obtain ⟨t,ht,ht₁,ht₂⟩ := combine uv hm t₁ t₂ L
  obtain ⟨a,ha,ha₁,ha₂⟩ := combine uv hm a₁ a₂ t
  obtain ⟨b,hb,hb₁,hb₂⟩ := combine uv hm b₁ b₂ a
  refine ⟨t,a,b,ht,ha,hb,?_⟩
  rw [mul, Nat.cast_mul]
  have h : (u:ℤ).natAbs.Coprime (v:ℤ).natAbs := by simpa using uv
  exact (Int.modEq_and_modEq_iff_modEq_mul h).mp
    ⟨chain (resp ht₁ ha₁ hb₁) h₁, chain (resp ht₂ ha₂ hb₂) h₂⟩

theorem productPos (ms : List ℕ) (h : ∀ m ∈ ms, 0 < m) : 0 < ms.prod := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h m (by simp)) (ih fun n hn => h n (by simp [hn]))

end Adynatos.LocalForms
