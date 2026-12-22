import PureRing

namespace Adynatos.Pure
set_option maxHeartbeats 3200000
def add (x y : T ℤ) : T ℤ := ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩
def cb (d : ℤ) (x : T ℤ) := mul d x (mul d x x)

variable {d m Z : ℤ} {A B D : T ℤ}

private lemma expand (x y : T ℤ) (k l : ℤ) :
    N d (add (sc k x) (sc l y)) =
    k^3*N d x+3*k^2*l*(mul d (adj d x) y).a+3*k*l^2*(mul d (adj d y) x).a+l^3*N d y := by
  simp only [N,add,sc,mul,adj]
  ring

private lemma cubeAdd (x y : T ℤ) (k l : ℤ) :
    cb d (add (sc k x) (sc l y)) =
    add (sc (k^3) (cb d x)) (add (sc (3*k^2*l) (mul d x (mul d x y)))
      (add (sc (3*k*l^2) (mul d x (mul d y y))) (sc (l^3) (cb d y)))) := by
  ext <;> simp only [cb,add,sc,mul] <;> ring

private lemma mulAdd (x y z : T ℤ) : mul d x (add y z) = add (mul d x y) (mul d x z) := by
  ext <;> simp only [add,mul] <;> ring

private lemma decomp (zero : A.c = 0) (cop : IsCoprime A.b Z) (e : mul d A B = sc Z D) :
    ∃ (t : ℤ) (w : T ℤ), B = add (sc t (adj d A)) (sc Z w) := by
  obtain ⟨t,h⟩ : ∃ t : ℤ, Z ∣ B.c - t*A.b^2 := by
    obtain ⟨s,r,hr⟩ := (show IsCoprime (A.b^2) Z from cop.pow_left)
    exact ⟨B.c*s,B.c*r,by linear_combination -B.c*hr⟩
  have eb := congrArg T.b e
  have ec := congrArg T.c e
  simp only [mul,sc,zero,mul_zero,zero_mul,add_zero] at eb ec
  have db : Z ∣ B.b + t*A.a*A.b := by
    apply cop.symm.dvd_of_dvd_mul_left
    obtain ⟨l,hl⟩ := h
    exact ⟨D.c-A.a*l,by linear_combination ec-A.a*hl⟩
  have da : Z ∣ B.a - t*A.a^2 := by
    apply cop.symm.dvd_of_dvd_mul_left
    obtain ⟨l,hl⟩ := db
    exact ⟨D.b-A.a*l,by linear_combination eb-A.a*hl⟩
  obtain ⟨a,ha⟩ := da
  obtain ⟨b,hb⟩ := db
  obtain ⟨c,hc⟩ := h
  refine ⟨t,⟨a,b,c⟩,?_⟩
  ext <;> simp only [add,sc,adj,zero]
  · linear_combination ha
  · linear_combination hb
  · linear_combination hc

theorem normDvd (zero : A.c = 0) (cop : IsCoprime A.b Z)
    (n : N d A = m*Z^3) (e : mul d A B = sc Z D) : Z^2 ∣ N d B := by
  obtain ⟨t,w,h⟩ := decomp zero cop e
  rw [h,expand,normAdj,adjAdj,n,scMul]
  exact ⟨t^3*m^2*Z^4 + 3*t^2*m*Z^2*(mul d A w).a + 3*t*(mul d (adj d w) (adj d A)).a +
    Z*N d w,by simp only [sc];ring⟩

theorem liftCube (zero : A.c = 0) (cop : IsCoprime A.b Z)
    (n : N d A = m*Z^3) (e : mul d A B = sc Z D) :
    ∃ C, mul d A (cb d B) = sc (Z^3) C := by
  obtain ⟨t,w,h⟩ := decomp zero cop e
  rw [h,cubeAdd]
  refine ⟨add (sc (t^3*m) (mul d (adj d A) (adj d A)))
      (add (sc (3*t^2*m*Z) (mul d (adj d A) w))
        (add (sc (3*t*m*Z^2) (mul d w w)) (mul d A (cb d w)))),?_⟩
  unfold cb
  simp only [mulAdd,mulSc,← assoc d A (adj d A),mulAdj,n,embMul,scSc]
  ext <;> simp only [add,sc] <;> ring
end Adynatos.Pure

namespace Adynatos.Pure
set_option maxHeartbeats 1300000
variable {d m Z : ℤ} {A B D : T ℤ}

private theorem lower {k : ℤ} {p n : ℕ} (p0 : p.Prime) (le : p ≤ n)
    (table : Covers d n) (nz : Z ≠ 0) (hn : N d A = m*Z^3)
    (h : mul d A B = sc Z D) (nb : N d B = k*Z^2) (pk : (p:ℤ) ∣ k) :
    ∃ B' D' w, 1 < N d w ∧ mul d A B' = sc Z D' ∧ N d B = N d w * N d B' := by
  have nd : N d D = m*k*Z^2 := by
    have e := congrArg (N d) h
    rw [mulNorm,normSc,hn,nb] at e
    apply mul_left_cancel₀ (pow_ne_zero 3 nz)
    linear_combination -e
  have x : mul d (adj d B) D = sc (k*Z) A := by
    apply cancelSc nz
    rw [← mulSc,← h,commute d A B,← assoc,commute d (adj d B),mulAdj,nb,embMul,scSc]
    congr 1
    ring
  have y : mul d (adj d D) B = sc k (adj d A) := by
    apply cancelSc (pow_ne_zero 2 nz)
    rw [← scMul,← adjSc,← h,adjMul,assoc,commute d (adj d B),mulAdj,nb,
      commute d (adj d A),embMul,scSc]
    congr 1
    ring
  have kp := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr pk
  obtain ⟨w,a,b,nw,ea,eb⟩ := factor (x:=B) (y:=D) p0 le table
    (by rw [nb];exact dvd_mul_of_dvd_left pk _)
    (by rw [nd];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right pk _) _)
    (by rw [x,redSc,Int.cast_mul,kp,zero_mul,zeroSc])
    (by rw [y,redSc,kp,zeroSc])
  refine ⟨a,b,w,nw,?_,by rw [ea,mulNorm]⟩
  apply cancel (show N d w ≠ 0 by omega)
  rw [← assoc,commute d w A,assoc,← ea,h,mulSc,← eb]

/-- Pull a nonzero solution back to one with norm equal to the fixed multiplier.
The factor table is used only up to the initial norm quotient. -/
theorem reduce {B D : T ℤ} {k : ℤ} {n : ℕ} (pos : 0 < k) (bd : k ≤ n)
    (table : Covers d n) (nz : Z ≠ 0) (hn : N d A = m*Z^3)
    (zero : A.c = 0) (cop : IsCoprime A.b Z)
    (h : mul d A B = sc Z D) (nb : N d B = k*Z^2) :
    ∃ B C, N d B = Z^2 ∧ N d C = m ∧ mul d A (cb d B) = sc (Z^3) C := by
  by_cases one : k = 1
  · rw [one,one_mul] at nb
    obtain ⟨C,e⟩ := liftCube zero cop hn h
    refine ⟨B,C,nb,?_,e⟩
    have nc := congrArg (N d) e
    unfold cb at nc
    simp only [mulNorm,normSc,hn,nb] at nc
    apply mul_left_cancel₀ (pow_ne_zero 9 nz)
    linear_combination -nc
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show k.natAbs ≠ 1 by omega)
  have pl := Nat.le_of_dvd (show 0 < k.natAbs by omega) pd
  obtain ⟨x,y,w,big,e,u⟩ := lower hp (by omega : p ≤ n) table nz hn h nb (Int.natCast_dvd.mpr pd)
  obtain ⟨l,hl⟩ := normDvd zero cop hn e
  have eq : k = N d w * l := by
    apply mul_right_cancel₀ (pow_ne_zero 2 nz)
    rw [← nb,u,hl]
    ring
  have lp : 0 < l := pos_of_mul_pos_right (by rw [← eq]; exact pos : 0 < N d w * l) (by omega)
  have lt : l < k := by nlinarith
  rw [mul_comm] at hl
  exact reduce lp (by omega : l ≤ n) table nz hn zero cop e hl
termination_by k.toNat
decreasing_by omega
end Adynatos.Pure

namespace Adynatos.Pure
set_option maxHeartbeats 1300000

private lemma floorCube (n r : ℕ) (h : 0 < r) :
    ∃ a : ℕ, r*a^3 ≤ n ∧ n < r*(a+1)^3 := by
  have e : ∃ k : ℕ, n < r*k^3 := ⟨n+1,lt_of_lt_of_le (Nat.lt_succ_self _)
    ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ h))⟩
  have he := Nat.find_spec e
  have nz : Nat.find e ≠ 0 := by intro z; simp [z] at he
  refine ⟨Nat.find e - 1,le_of_not_gt (Nat.find_min e (by omega)),?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

private lemma box {d : ℕ} (h : 0 < d) (n : ℕ) :
    ∃ a b c : ℕ, a^3 ≤ d*n ∧ b^3 ≤ n ∧ d*c^3 ≤ n ∧ n < (a+1)*((b+1)*(c+1)) := by
  obtain ⟨a,ha,ea⟩ := floorCube (d*n) 1 (by decide)
  obtain ⟨b,hb,eb⟩ := floorCube n 1 (by decide)
  obtain ⟨c,hc,ec⟩ := floorCube n d h
  simp only [one_mul] at ha hb ea eb
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  have f := Nat.mul_lt_mul_of_lt_of_lt ea (Nat.mul_lt_mul_of_lt_of_lt eb ec)
  by_contra! contra
  have g := Nat.mul_le_mul_left d (Nat.pow_le_pow_left contra 3)
  exact (not_le_of_gt f) (by convert g using 1 <;> ring)

private lemma bound {d n : ℕ} (hd : 0 < d) {x : T ℤ}
    (a : x.a.natAbs^3 ≤ d*n) (b : x.b.natAbs^3 ≤ n) (c : d*x.c.natAbs^3 ≤ n) :
    (N (d:ℤ) x).natAbs ≤ 6*d*n := by
  have abc : x.a.natAbs*x.b.natAbs*x.c.natAbs ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    apply le_of_mul_le_mul_left _ hd
    convert Nat.mul_le_mul a (Nat.mul_le_mul b c) using 1 <;> ring
  unfold N
  refine (Int.natAbs_sub_le _ _).trans ?_
  refine (Nat.add_le_add_right (Int.natAbs_add_le _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _).trans ?_
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,show (3:ℤ).natAbs = 3 by decide]
  have bc := Nat.mul_le_mul_left d b
  have cc := Nat.mul_le_mul_left d c
  have ac := Nat.mul_le_mul_left (3*d) abc
  nlinarith only [a,bc,cc,ac]

private lemma nonzero {p : ℕ} (hp : p.Prime) {d : ℤ} (nr : ∀ t : ZMod p, t^3 ≠ d)
    (x : T ℤ) (nz : x ≠ emb 0) : N d x ≠ 0 := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  have eq : N (d:ZMod p) (red p x) = 0 := by rw [← redN,h,Int.cast_zero]
  have mix : mul (d:ZMod p) (adj d (red p x)) (red p x) = emb 0 := by rw [commute,mulAdj,eq]
  rcases common eq eq mix mix with ⟨e,_⟩ | ⟨t,ht,_⟩
  · obtain ⟨y,ey⟩ := extract e
    have ne : y ≠ emb 0 := by
      intro z
      apply nz
      rw [ey,z]
      ext <;> simp [sc,emb]
    have big := hp.one_lt
    rw [ey,normSc] at h
    exact nonzero hp nr y ne ((mul_eq_zero.mp h).resolve_left (by positivity))
  · exact nr t ht
termination_by x.a.natAbs + x.b.natAbs + x.c.natAbs
decreasing_by
  have pos : 0 < y.a.natAbs + y.b.natAbs + y.c.natAbs := by
    by_contra! bad
    exact ne (T.ext (by change y.a = 0;omega) (by change y.b = 0;omega) (by change y.c = 0;omega))
  rw [ey]
  simp only [sc,Int.natAbs_mul,Int.natAbs_natCast]
  rw [← mul_add,← mul_add]
  exact lt_mul_of_one_lt_left pos big

private lemma small {d : ℕ} (hd : 0 < d) {m Z : ℤ} (nz : Z ≠ 0) {A : T ℤ}
    (hn : N (d:ℤ) A = m*Z^3) (zero : A.c = 0) (cop : IsCoprime A.b Z) :
    ∃ B D, B ≠ emb 0 ∧ mul (d:ℤ) A B = sc Z D ∧ (N (d:ℤ) B).natAbs ≤ 6*d*Z.natAbs^2 := by
  obtain ⟨a,b,c,ha,hb,hc,large⟩ := box hd (Z.natAbs^2)
  have : NeZero Z.natAbs := ⟨Int.natAbs_ne_zero.mpr nz⟩
  let f (v : Fin (a+1) × Fin (b+1) × Fin (c+1)) : ZMod Z.natAbs × ZMod Z.natAbs :=
    (↑(A.b*(v.1.val:ℤ)+A.a*v.2.1.val), ↑(A.b*(v.2.1.val:ℤ)+A.a*v.2.2.val))
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_prod,ZMod.card,Fintype.card_fin,← sq] using large)
  let B : T ℤ := ⟨(x.1.val:ℤ)-y.1.val,(x.2.1.val:ℤ)-y.2.1.val,(x.2.2.val:ℤ)-y.2.2.val⟩
  have diff {i j : ℤ} (h : (i : ZMod Z.natAbs) = j) : Z ∣ i-j := by
    rw [← Int.natAbs_dvd,← Int.modEq_iff_dvd,← ZMod.intCast_eq_intCast_iff]
    exact h.symm
  have e1 : Z ∣ A.b*B.a+A.a*B.b := by
    convert diff (congrArg Prod.fst eq) using 1
    dsimp [f,B]; ring
  have e2 : Z ∣ A.b*B.b+A.a*B.c := by
    convert diff (congrArg Prod.snd eq) using 1
    dsimp [f,B]; ring
  have e0 : Z ∣ A.a*B.a+d*A.b*B.c := by
    apply (show IsCoprime Z (A.b^2) from cop.symm.pow_right).dvd_of_dvd_mul_left
    obtain ⟨r,hr⟩ := e1
    obtain ⟨s,hs⟩ := e2
    refine ⟨A.a*A.b*r-A.a^2*s + m*Z^2*B.c,?_⟩
    unfold N at hn
    rw [zero] at hn
    linear_combination A.a*A.b*hr - A.a^2*hs + B.c*hn
  obtain ⟨r,hr⟩ := e0
  obtain ⟨s,hs⟩ := e1
  obtain ⟨t,ht⟩ := e2
  refine ⟨B,⟨r,s,t⟩,?_,?_,?_⟩
  · intro h
    have e := congrArg T.a h
    have u := congrArg T.b h
    have v := congrArg T.c h
    simp only [B,emb] at e u v
    exact ne (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  · ext <;> simp only [mul,sc,zero]
    · linear_combination hr
    · linear_combination hs
    · linear_combination ht
  · exact bound hd ((Nat.pow_le_pow_left (show B.a.natAbs ≤ a by dsimp [B];omega) 3).trans ha)
      ((Nat.pow_le_pow_left (show B.b.natAbs ≤ b by dsimp [B];omega) 3).trans hb)
      ((Nat.mul_le_mul_left d (Nat.pow_le_pow_left (show B.c.natAbs ≤ c by dsimp [B];omega) 3)).trans hc)

theorem lift {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (nr : ∀ t : ZMod p, t^3 ≠ (d:ZMod p))
    (table : Covers (d:ℤ) (6*d)) {m Z : ℤ} (nz : Z ≠ 0) {A : T ℤ}
    (hn : N (d:ℤ) A = m*Z^3) (zero : A.c = 0) (cop : IsCoprime A.b Z) :
    ∃ B C, N (d:ℤ) B = Z^2 ∧ N (d:ℤ) C = m ∧ mul (d:ℤ) A (cb (d:ℤ) B) = sc (Z^3) C := by
  obtain ⟨B,D,ne,e,bd⟩ := small hd nz hn zero cop
  have n0 := nonzero hp (d:=(d:ℤ)) (by simpa using nr) B ne
  obtain ⟨k,hk⟩ := normDvd zero cop hn e
  have kn : k ≠ 0 := by intro h; rw [h,mul_zero] at hk; contradiction
  rw [hk,Int.natAbs_mul,Int.natAbs_pow,mul_comm] at bd
  have kb := le_of_mul_le_mul_right bd (pow_pos (Int.natAbs_pos.mpr nz) 2)
  rcases lt_or_gt_of_ne kn with neg | pos
  · apply reduce (B:=sc (-1) B) (D:=sc (-1) D) (k:=-k) (by omega) (by omega) table nz hn zero cop
    · rw [mulSc,e,scSc,scSc,mul_comm]
    · rw [normSc,hk];ring
  · exact reduce pos (by omega) table nz hn zero cop e (by rw [hk,mul_comm])
end Adynatos.Pure
