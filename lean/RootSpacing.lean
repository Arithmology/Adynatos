import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Adynatos.RootSpacing
set_option maxHeartbeats 2400000

/-- An integral multiple of α lies within ε of an integer. -/
def Near (α ε : ℝ) (p : ℤ) := ∃ y : ℤ, |(y:ℝ)-α*p| ≤ ε

theorem Near.add {α ε δ : ℝ} {a b : ℤ} (ha : Near α ε a) (hb : Near α δ b) :
    Near α (ε+δ) (a+b) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  refine ⟨u+v,?_⟩
  rw [Int.cast_add,Int.cast_add,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hu hv)

theorem Near.scale {α ε : ℝ} {a k W : ℤ} (ha : Near α ε a) (bound : |k|≤W) :
    Near α (W*ε) (k*a) := by
  obtain ⟨u,hu⟩ := ha
  refine ⟨k*u,?_⟩
  have b : |(k:ℝ)|≤W := by exact_mod_cast bound
  rw [Int.cast_mul,Int.cast_mul,mul_left_comm α,←mul_sub,abs_mul]
  exact mul_le_mul b hu (abs_nonneg _) ((abs_nonneg _).trans b)

theorem approx {D C p y t x : ℤ} (hd : 0<D) (ht : 0<t) (hx : t≤x) (hp : 0<p)
    (bound : x*|y^2-D*p^2|≤C*p) : Near (Real.sqrt D) ((C:ℝ)/t) p := by
  have sd := Real.sq_sqrt (show (0:ℝ)≤D by positivity)
  have one : 1≤Real.sqrt D := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1≤D by omega))
  have small : (t:ℝ)*|(y:ℝ)^2-D*(p:ℝ)^2|≤(C:ℝ)*p := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans bound
  refine ⟨|y|,?_⟩
  rw [Int.cast_abs,le_div_iff₀ (by positivity : 0<(t:ℝ))]
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<p by positivity)
  have low : (p:ℝ)≤|(y:ℝ)|+Real.sqrt D*p := by
    nlinarith only [abs_nonneg (y:ℝ),mul_le_mul_of_nonneg_right one (show 0≤(p:ℝ) by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left low (by positivity))
  rw [mul_right_comm,←abs_of_nonneg ((show (0:ℝ)≤p by positivity).trans low),
    ←abs_mul,mul_comm (_ - _) (_ + _),←sq_sub_sq, sq_abs,mul_pow,sd,mul_comm]
  exact small

/-- A nonzero integer multiple of an irrational square root has an explicit
    separation from the integers, obtained by taking a difference of squares. -/
theorem separated {D u M : ℤ} {ε : ℝ} (hd : 0<D) (ns : ¬IsSquare D)
    (hu : 0<u) (hm : u≤M) (hit : Near (Real.sqrt D) ε u) :
    1 ≤ ε*(2*D*(M:ℝ)+1) := by
  obtain ⟨z,hz⟩ := hit
  have ne : z^2-D*u^2≠0 := by
    intro eq
    apply ns
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨(z:ℚ)/u,?_⟩
    rw [←sq,div_pow,eq_div_iff (by positivity : (u:ℚ)^2≠0)]
    exact_mod_cast (sub_eq_zero.mp eq).symm
  have lb : 1 ≤ |(z:ℝ)^2-D*(u:ℝ)^2| := by exact_mod_cast Int.one_le_abs ne
  have m : (0:ℝ)<M := by exact_mod_cast hu.trans_le hm
  have sd := Real.sq_sqrt (show (0:ℝ)≤D by positivity)
  have one : 1≤Real.sqrt D := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1≤D by omega))
  have root : Real.sqrt D≤D := by nlinarith only [sd,one]
  have pos := (abs_nonneg _).trans hz
  by_cases big : 1≤ε
  · exact one_le_mul_of_one_le_of_one_le big (by linarith [show (0:ℝ)≤2*D*M by positivity])
  have upper : |(z:ℝ)+Real.sqrt D*u| ≤ 2*D*(M:ℝ)+1 := by
    rw [show (z:ℝ)+Real.sqrt D*u=(z-Real.sqrt D*u)+2*Real.sqrt D*u by ring]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (by positivity : (0:ℝ)≤2*Real.sqrt D*u)]
    have le := mul_le_mul root (show (u:ℝ)≤M by exact_mod_cast hm)
      (by positivity) (by positivity)
    linarith only [le,big,hz]
  have prod := mul_le_mul hz upper (abs_nonneg _) pos
  rw [←abs_mul,mul_comm (_ - _) (_ + _),←sq_sub_sq,mul_pow,sd] at prod
  exact lb.trans prod

def Tracks (D C N : ℤ) (p : ℤ → ℤ) (hit : ℤ → Prop) :=
  ∀ x : ℤ, N≤x → hit x → 0<p x ∧ ∃ y : ℤ, x*|y^2-D*(p x)^2|≤C*p x

/-- Beyond a computable threshold, no four hits in any interval of width H. -/
def Spaced (hit : ℤ → Prop) (N W : ℤ) :=
  ∀ t u v w H : ℤ, 0<u → u<v → v<w → w≤H → N≤t → W*H^9<t →
    hit t → hit (t+u) → hit (t+v) → hit (t+w) → False

theorem triple {a b c H : ℤ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (la : a≤H) (lb : b≤H) (lc : c≤H) : a*b*c≤H^3 := by
  rw [pow_succ,sq]
  exact mul_le_mul (mul_le_mul la lb hb.le (ha.le.trans la)) lc hc.le (mul_nonneg (ha.le.trans la) (ha.le.trans la))

private theorem threshold {D t C u M B : ℤ} {ε : ℝ} (hd : 0<D) (ns : ¬IsSquare D)
    (ht : 0<t) (hu : 0<u) (hm : u≤M) (hit : Near (Real.sqrt D) ε u)
    (cost : ε=(B:ℝ)*(C/t)) (far : B*C*(2*D*M+1)<t) : False := by
  have low := separated hd ns hu hm hit
  rw [cost,←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0<(t:ℝ)),one_mul] at low
  exact far.not_ge (by exact_mod_cast low)

def Spaced1 (hit : ℤ → Prop) (N W : ℤ) :=
  ∀ t u H : ℤ, 0<u → u≤H → N≤t → W*H<t → hit t → hit (t+u) → False

theorem sparse1 {hit : ℤ → Prop} {D C N c d : ℤ}
    (hd : 0<D) (ns : ¬IsSquare D) (hc : 0<C) (ha : 0<c)
    (tr : Tracks D C N (fun x => c*x+d) hit) :
    Spaced1 hit N (2*C*(2*D*c+1)) := by
  intro t u H hu uh start far f0 f1
  have hh : 1≤H := by omega
  have ht : 0<t := lt_trans (by positivity) far
  obtain ⟨hp,y,hy⟩ := tr t start f0
  obtain ⟨hq,z,hz⟩ := tr (t+u) (by omega) f1
  have e := (approx hd ht le_rfl hp hy).scale (show |(-1:ℤ)|≤1 by decide)
  have near := e.add (approx hd ht (by omega : t≤t+u) hq hz)
  rw [show -1*(c*t+d)+(c*(t+u)+d)=c*u by ring] at near
  apply threshold (B:=2) (C:=C) hd ns ht (by positivity)
    (mul_le_mul_of_nonneg_left uh ha.le) near (by push_cast; ring)
  nlinarith only [far,mul_le_mul_of_nonneg_left hh hc.le]

def Spaced2 (hit : ℤ → Prop) (N W : ℤ) :=
  ∀ t u v H : ℤ, 0<u → u<v → v≤H → N≤t → W*H^4<t →
    hit t → hit (t+u) → hit (t+v) → False

theorem sparse2 {hit : ℤ → Prop} {D C N b c d : ℤ}
    (hd : 0<D) (ns : ¬IsSquare D) (hc : 0<C) (ha : 0<b)
    (tr : Tracks D C N (fun x => b*x^2+c*x+d) hit) :
    Spaced2 hit N (3*C*(2*D*b+1)) := by
  intro t u v H hu uv vh start far f0 f1 f2
  have hh : 1≤H := by omega
  have ht : 0<t := lt_trans (by positivity) far
  let p := fun x : ℤ => b*x^2+c*x+d
  have step (x : ℤ) (hx : t≤x) (f : hit x) : Near (Real.sqrt D) ((C:ℝ)/t) (p x) := by
    obtain ⟨hp,y,hy⟩ := tr x (start.trans hx) f
    exact approx hd ht hx hp hy
  have h0 := (step t le_rfl f0).scale (show |v-u|≤H by rw [abs_le]; omega)
  have h1 := (step (t+u) (by omega) f1).scale (show |-v|≤H by rw [abs_le]; omega)
  have h2 := (step (t+v) (by omega) f2).scale (show |u|≤H by rw [abs_le]; omega)
  have near := (h0.add h1).add h2
  rw [show (v-u)*p t+ -v*p (t+u)+u*p (t+v)=b*(u*v*(v-u)) by unfold p; ring] at near
  have pv : 0<v := by omega
  have diff : 0<v-u := by omega
  have bound := triple hu pv diff (by omega) vh (by omega)
  apply threshold (B:=3*H) (C:=C) hd ns ht (by positivity)
    (mul_le_mul_of_nonneg_left bound ha.le) near (by push_cast; ring)
  nlinarith only [far,mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=3) hh)
    (show 0≤C*H by positivity)]

theorem sparse {hit : ℤ → Prop} {D C N a b c d : ℤ}
    (hd : 0<D) (ns : ¬IsSquare D) (hc : 0<C) (ha : 0<a)
    (tr : Tracks D C N (fun x => a*x^3+b*x^2+c*x+d) hit) :
    Spaced hit N (4*C*(2*D*a+1)) := by
  intro t u v w H hu uv vw wh start far f0 f1 f2 f3
  have hh : 1≤H := by omega
  have ht : 0<t := lt_trans (by positivity) far
  let p := fun x : ℤ => a*x^3+b*x^2+c*x+d
  let err := (C:ℝ)/t
  have step (x : ℤ) (hx : t≤x) (f : hit x) : Near (Real.sqrt D) err (p x) := by
    obtain ⟨hp,y,hy⟩ := tr x (start.trans hx) f
    exact approx hd ht hx hp hy
  let i := (v-u)*(w-u)*(w-v)
  let j := v*w*(w-v)
  let k := u*w*(w-u)
  let l := u*v*(v-u)
  have bi : i≤H^3 := triple (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have bj : j≤H^3 := triple (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have bk : k≤H^3 := triple hu (by omega) (by omega) (by omega) (by omega) (by omega)
  have bl : l≤H^3 := triple hu (by omega) (by omega) (by omega) (by omega) (by omega)
  have pi : 0 < i := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have pj : 0 < j := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have pk : 0 < k := mul_pos (mul_pos hu (by omega)) (by omega)
  have pl : 0 < l := mul_pos (mul_pos hu (by omega)) (by omega)
  have h0 := (step t le_rfl f0).scale (show |-i|≤H^3 by rw [abs_neg,abs_of_pos pi]; exact bi)
  have h1 := (step (t+u) (by omega) f1).scale (show |j|≤H^3 by rwa [abs_of_pos pj])
  have h2 := (step (t+v) (by omega) f2).scale (show |-k|≤H^3 by rw [abs_neg,abs_of_pos pk]; exact bk)
  have h3 := (step (t+w) (by omega) f3).scale (show |l|≤H^3 by rwa [abs_of_pos pl])
  have near := (h0.add h1).add (h2.add h3)
  have id : -i*p t+j*p (t+u)+(-k*p (t+v)+l*p (t+w))=a*(u*v*w)*i := by
    unfold i j k l p
    ring
  rw [id] at near
  have uvw := triple hu (by omega : 0<v) (by omega : 0<w) (by omega) (by omega) wh
  have m : a*(u*v*w)*i≤a*H^6 := by
    rw [mul_assoc,show H^6=H^3*H^3 by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul uvw bi pi.le (by positivity)) ha.le
  have pv : 0<v := by omega
  have pw : 0<w := by omega
  apply threshold (B:=4*H^3) (C:=C) hd ns ht (by positivity) m near
  · unfold err; push_cast; ring
  have big : 1≤H^6 := one_le_pow₀ hh
  nlinarith only [far,mul_le_mul_of_nonneg_left big (show 0≤4*C*H^3 by positivity)]

/-- A symbolic coefficient estimate. Parameters are fixed inside one interval. -/
def start (b c d : ℤ) := 1+|b|+|c|+|d|

theorem envelope {x b c d : ℤ} (hx : 1≤x) :
    |b*x^2+c*x+d|≤(|b|+|c|+|d|)*x^2 := by
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg x),abs_of_pos (show 0<x by omega)]
  have l : x≤x^2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left l (abs_nonneg c),
    mul_le_mul_of_nonneg_left (hx.trans l) (abs_nonneg d)]

theorem symbolic {hit : ℤ → Prop} {D a b c d f g h : ℤ}
    (hd : 0<D) (ns : ¬IsSquare D) (ha : 2≤a)
    (tr : ∀ x : ℤ, hit x → ∃ z : ℤ,
      z^2-D*(a*x^3+b*x^2+c*x+d)^2=f*x^2+g*x+h) :
    Spaced hit (start b c d) (4*start f g h*(2*D*a+1)) := by
  apply sparse hd ns (by unfold start; positivity) (by omega)
  intro x hx ht
  obtain ⟨z,hz⟩ := tr x ht
  unfold start at hx
  have pos : 1≤x := by have := abs_nonneg b; have := abs_nonneg c; have := abs_nonneg d; omega
  have big : x^3≤a*x^3+b*x^2+c*x+d := by
    have e := (neg_le_abs _).trans (envelope (b:=b) (c:=c) (d:=d) pos)
    nlinarith only [e,mul_le_mul_of_nonneg_right hx (sq_nonneg x),
      mul_le_mul_of_nonneg_right ha (show 0≤x^3 by positivity),sq_nonneg x]
  refine ⟨lt_of_lt_of_le (by positivity) big,z,?_⟩
  rw [hz]
  apply le_trans _ (mul_le_mul_of_nonneg_left big (by unfold start; positivity))
  apply (mul_le_mul_of_nonneg_left (envelope pos) (show 0≤x by omega)).trans
  unfold start
  nlinarith only [show 0≤x^3 by positivity]

theorem Spaced.mono {F G : ℤ → Prop} {N W : ℤ} (gap : Spaced F N W)
    (sub : ∀ x, G x → F x) : Spaced G N W := by
  intro t u v w H hu uv vw wh hn hw a b c d
  exact gap t u v w H hu uv vw wh hn hw (sub _ a) (sub _ b) (sub _ c) (sub _ d)

/-- Every sufficiently distant block of 4H consecutive inputs contains
    H consecutive inputs with no integer root. -/
def Windows (hit : ℤ → Prop) (N W : ℤ) :=
  ∀ t H : ℤ, 0<H → N≤t → W*(4*H)^9<t →
    ∃ x : ℤ, t≤x ∧ x+H≤t+4*H ∧ ∀ z : ℤ, x≤z → z<x+H → ¬hit z

theorem Spaced.windows {hit : ℤ → Prop} {N W : ℤ} (gap : Spaced hit N W) :
    Windows hit N W := by
  intro t H hp hn hw
  by_contra! h
  obtain ⟨a,ha,la,fa⟩ := h t le_rfl (by omega)
  obtain ⟨b,hb,lb,fb⟩ := h (t+H) (by omega) (by omega)
  obtain ⟨c,hc,lc,fc⟩ := h (t+2*H) (by omega) (by omega)
  obtain ⟨d,hd,ld,fd⟩ := h (t+3*H) (by omega) (by omega)
  apply gap a (b-a) (c-a) (d-a) (4*H) (by omega) (by omega) (by omega) (by omega)
    (hn.trans ha) (hw.trans_le ha) fa <;> rwa [add_sub_cancel]

theorem Spaced.withWindows {hit : ℤ → Prop} {N W : ℤ} (gap : Spaced hit N W) :
    Spaced hit N W ∧ Windows hit N W := ⟨gap,gap.windows⟩

end Adynatos.RootSpacing
