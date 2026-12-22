import ProjectionRules

/- Keep the mathematical statements explicit. The engine is unaware
of the graph, vector set, board dimensions and cube identity. -/
namespace Trials
open Adynatos.Refutation

def pairs (n : ℕ) := (List.range n).flatMap fun i =>
  ((List.range n).filter fun j => decide (i≤j ∧ i+j+2≤n)).map fun j => (i+1,j+1)

theorem schur {n : ℕ} (tree : Tree)
    (ok : check (finiteRules 3 ((pairs n).map fun (a,b) => mono [a,b,a+b])) [] tree = true) :
    ∀ f : ℕ → Fin 3, ∃ a b : ℕ, 0<a ∧ 0<b ∧ a+b≤n ∧ f a=f b ∧ f b=f (a+b) := by
  intro f
  by_contra! h
  apply finite 3 _ tree ok f
  intro t ht
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp ht
  obtain ⟨i,_,ij⟩ := List.mem_flatMap.mp hab
  obtain ⟨j,hj,he⟩ := List.mem_map.mp ij
  have bound := of_decide_eq_true (List.mem_filter.mp hj).2
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  simp [mono,values]
  intro eq
  have e : f (i+1)=f (j+1) := by apply Fin.ext;omega
  have ne := h (i+1) (j+1) (by omega) (by omega) (by omega) e
  intro eq'
  apply ne
  apply Fin.ext
  omega

def cycle := (List.range 5).map fun i => (i,(i+1)%5)
def graph := cycle ++ (cycle.flatMap fun (i,j) => [(i,j+5),(j,i+5)]) ++
  (List.range 5).map fun i => (i+5,10)

theorem coloring (tree : Tree)
    (ok : check (finiteRules 3 (graph.map fun (a,b) => mono [a,b])) [] tree = true) :
    ∀ f : ℕ → Fin 3, ∃ e ∈ graph, f e.1=f e.2 := by
  intro f
  by_contra! h
  apply finite 3 _ tree ok f
  intro t ht
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp ht
  have ne := h (i,j) hij
  simp [mono,values]
  intro he
  exact ne (Fin.ext (by simpa using he.symm))

abbrev Edge := ℕ × ℕ
def incident (es : List Edge) (i : ℕ) : List ℕ :=
  (es.zipIdx.filter fun p => p.1.1==i || p.1.2==i).map Prod.snd

def petersen : List Edge := cycle ++ ((List.range 5).map fun i => (i,i+5)) ++
  (List.range 5).map fun i => (i+5,(i+2)%5+5)

def charge (i : ℕ) := if i=0 then (1:ℤ) else 0

def charges := (List.range 10).map fun i =>
  (if i=0 then odd else even) (incident petersen i)

theorem parity (tree : Tree) (ok : check (finiteRules 2 charges) [] tree = true) :
    ∀ f : ℕ → Fin 2, ¬ ∀ i < 10, ((incident petersen i).map (values f)).sum % 2=charge i := by
  intro f h
  apply finite 2 _ tree ok f
  intro t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  have eq := h i (List.mem_range.mp hi)
  by_cases z : i=0
  · subst i
    simp [odd,eq,charge]
  simp [z,even,eq,charge]

def cells (n hole : ℕ) := (List.range (n*n)).filter (· != hole)
def placements (n hole : ℕ) := (cells n hole).flatMap fun i =>
  ((cells n hole).filter fun j => decide (j=i+n ∨ (j=i+1 ∧ i/n=j/n))).map fun j => (i,j)

theorem tiling {n hole : ℕ} (tree : Tree)
    (ok : check (finiteRules 2 ((cells n hole).map fun i =>
      one (incident (placements n hole) i))) [] tree = true) :
    ∀ f : ℕ → Fin 2, ¬ ∀ i ∈ cells n hole,
      ((incident (placements n hole) i).map (values f)).sum=1 := by
  intro f h
  apply finite 2 _ tree ok f
  intro t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  simp [one,h i hi]

abbrev Vec := ℤ × ℤ × ℤ × ℤ
def dot (u v : Vec) : ℤ :=
  u.1*v.1+u.2.1*v.2.1+u.2.2.1*v.2.2.1+u.2.2.2*v.2.2.2

def frame (l : List Vec) : Bool :=
  l.length==4 && l.all (fun v => dot v v != 0) &&
  l.zipIdx.all fun a => l.zipIdx.all fun b => a.2==b.2 || dot a.1 b.1 == 0

def valuesVec (f : Vec → Fin 2) (u : Vec) : ℤ := f u

theorem geometry (v : ℕ → Vec) (sets : List (List ℕ))
    (valid : sets.all (fun row => frame (row.map v)) = true)
    (tree : Tree) (ok : check (finiteRules 2 (sets.map one)) [] tree = true) :
    ∀ f : Vec → Fin 2, ¬ ∀ l : List Vec, frame l=true → (l.map (valuesVec f)).sum=1 := by
  intro f h
  apply finite 2 _ tree ok (f ∘ v)
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  have a := h (s.map v) (List.all_eq_true.mp valid s hs)
  rw [List.map_map] at a
  change (s.map (values (f ∘ v))).sum=1 at a
  simp [one,a]

def cubes (k : ℤ) : Product.Form := ⟨3,fun t => 2*t,fun t => t^3-k⟩

theorem window {k : ℤ} {B D : ℕ}
    (size : Product.cap (cubes k) (Product.interval B) D = true)
    (tree : Tree) (ok : check (Product.rules (cubes k) (Product.interval B) D) [] tree = true) :
    ∀ x y z : ℤ, x^3+y^3+z^3=k → (B:ℤ) < |x+y+z| := by
  intro x y z eq
  by_contra! bound
  apply Product.exclude size tree ok (x+y+z) (x+y) (y+z) (z+x) (Product.mem_interval bound)
  · change _=2*(x+y+z)
    ring
  change 3*(x+y)*(y+z)*(z+x)=(x+y+z)^3-k
  linear_combination -eq

abbrev Guard := ℕ × List ℤ

def Fits (g : Guard) (t : ℤ) := t%(g.1:ℤ) ∈ g.2

def Necessary (k : ℤ) (g : Guard) :=
  ∀ x y z : ℤ, x^3+y^3+z^3=k → Fits g (x+y+z)

theorem project {m : ℕ} {k : ℤ} (hm : 0<m) (keep : List ℤ)
    (tree : Tree) (ok : check (Product.projection (cubes k) m keep) [] tree = true) :
    ∀ l : ℤ, l ≡ k [ZMOD m] → Necessary l (m,keep) := by
  have res : Product.Respects (cubes k) m := by
    intro x y he
    exact ⟨he.mul_left 2,(he.pow 3).sub_right k⟩
  intro l hl x y z eq
  apply Product.project hm res keep tree ok (x+y+z) (x+y) (y+z) (z+x)
  · change _=2*(x+y+z)
    ring
  change 3*(x+y)*(y+z)*(z+x) ≡ (x+y+z)^3-k [ZMOD m]
  rw [show 3*(x+y)*(y+z)*(z+x)=(x+y+z)^3-l by linear_combination -eq]
  exact (Int.ModEq.refl _).sub hl

theorem unrestricted {k : ℤ} {m : ℕ}
    (h : ∀ l : ℤ, l ≡ k [ZMOD m] → Necessary l (m,[])) :
    ∀ l : ℤ, l ≡ k [ZMOD m] → ∀ x y z : ℤ, x^3+y^3+z^3≠l := by
  intro l hl x y z eq
  simpa [Fits] using h l hl x y z eq

theorem add {k : ℤ} {g : Guard} {gs : List Guard} (h : Necessary k g)
    (hs : ∀ i∈gs, Necessary k i) : ∀ i∈g::gs, Necessary k i := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · exact h
  exact hs i hi

def OpenCase (B : ℕ) (gs : List Guard) (t : ℤ) :=
  (B:ℤ) < |t| ∧ ∀ g∈gs, Fits g t

/-- No gap between the unrestricted problem and the recorded open goal. -/
def Residual (k : ℤ) (B : ℕ) (gs : List Guard) :=
  (∀ x y z : ℤ, x^3+y^3+z^3=k → OpenCase B gs (x+y+z)) ∧
  ((∀ x y z : ℤ, x^3+y^3+z^3≠k) ↔
    ∀ x y z : ℤ, OpenCase B gs (x+y+z) → x^3+y^3+z^3≠k)

theorem reduce {k : ℤ} {B : ℕ} {gs : List Guard} (hs : ∀ g∈gs, Necessary k g)
    (h : ∀ x y z : ℤ, x^3+y^3+z^3=k → (B:ℤ) < |x+y+z|) : Residual k B gs := by
  have both (x y z : ℤ) (eq : x^3+y^3+z^3=k) : OpenCase B gs (x+y+z) :=
    ⟨h x y z eq,fun g hg => hs g hg x y z eq⟩
  refine ⟨both,?_⟩
  have r := remainder (P:=fun p : ℤ × ℤ × ℤ => p.1^3+p.2.1^3+p.2.2^3=k)
    (R:=fun p => OpenCase B gs (p.1+p.2.1+p.2.2)) (fun p => both p.1 p.2.1 p.2.2)
  exact ⟨fun no x y z => r.mp (fun p => no p.1 p.2.1 p.2.2) (x,y,z),
    fun no x y z => r.mpr (fun p => no p.1 p.2.1 p.2.2) (x,y,z)⟩

end Trials
