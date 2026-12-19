import Catalogue
import Residues
open Lean Meta Elab Tactic
namespace Adynatos

structure Book where
  rules : Array Rule
  idx : Index
  focused : Index
  outputs : DiscrTree Nat
  deriving Inhabited

def buildBook (rs : Array Rule) : MetaM Book := do
  let mut outs : DiscrTree Nat := {}
  for k in [:rs.size] do
    let path ← withNewMCtxDepth do
      DiscrTree.mkPath (← pattern rs[k]!).conclusion
    outs := outs.insertKeyValue path k
  return ⟨rs,← makeIndex rs,← makeIndex rs true,outs⟩

initialize book : SimplePersistentEnvExtension Book Book ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun _ e => e
    addImportedFn := fun es => Id.run do
      for a in es do
        if let some v := a[0]? then return v
      return default
  }

structure Fact where
  ty : Expr
  pf : Expr
  history : Array String := #[]
  deriving Inhabited

def merge (a b : Array String) := b.foldl (fun r i => if r.contains i then r else r.push i) a

abbrev Support := Std.HashMap (Nat × Nat) (Array Fact)

def result? (p : Pattern) (hist : Array String) : MetaM (Option Fact) := do
  let some (ty,pf) ← finish? p | return none
  return some ⟨ty,pf,hist⟩

/-- Fill remaining explicit premises from the same context by bounded backtracking. -/
def complete (p : Pattern) (support : Support) (k : Nat) (hist : Array String) (budget : IO.Ref Nat)
    (todo : List Nat) (done : Array String → MetaM (Option Fact)) : MetaM (Option Fact) := do
  match todo with
  | [] => done hist
  | j :: js =>
    let ty ← instantiateMVars (← inferType p.args[j]!)
    if !ty.hasFVar && !ty.hasMVar then
      let saved ← saveState
      try
        if ← isDefEq (← mkDecide ty) (mkConst ``Bool.true) then
          if ← bindInput p.args[j]! ty (← mkDecideProof ty) then
            if let some w ← complete p support k hist budget js done then return some w
      catch _ => pure ()
      saved.restore
    for f in support.getD (k,j) #[] do
      let n ← budget.get
      if n == 0 then return none
      budget.set (n-1)
      let saved ← saveState
      try
        if ← bindInput p.args[j]! f.ty f.pf then
          if let some w ← complete p support k (merge hist f.history) budget js done then return some w
      catch _ => pure ()
      saved.restore
    return none

def applyAt? (r : Rule) (slot : Nat) (f : Fact) (support : Support) (k : Nat)
    (target : Option Expr := none) : MetaM (Option Fact) :=
  withoutModifyingState <| withNewMCtxDepth do
    try
      let p ← pattern r
      unless ← bindInput p.args[slot]! f.ty f.pf do return none
      if let some want := target then
        unless ← isDefEq p.conclusion want do return none
      let budget ← IO.mkRef 120
      complete p support k f.history budget (r.inputs.toList.erase slot) (result? p)
    catch _ => return none

/-- Find a fact for a concrete missing premise using a single indexed rule. -/
def derive? (b : Book) (support : Support) (need : Expr) (budget : IO.Ref Nat)
    (preferred : IO.Ref (Std.HashSet Nat)) :
    MetaM (Option Fact) := do
  let matchesNeed ← b.outputs.getMatch need
  -- Keep only rule indices across backtracking, never expressions with local metavariables.
  preferred.modify fun ks => matchesNeed.foldl (fun acc k => acc.insert k) ks
  for j in matchesNeed.reverse do
    let r := b.rules[j]!
    for slot in r.inputs do
      for f in support.getD (j,slot) #[] do
        let left ← budget.get
        if left == 0 then return none
        budget.set (left - 1)
        if let some mid ← applyAt? r slot f support j (some need) then
          return some { mid with history := mid.history.push r.id }
  return none

/-- Match a denied conclusion and its available premises before requesting
    the missing one. This can fix parameters absent from any starting fact. -/
def bridge? (b : Book) (support : Support) (goal : Expr) (budget : IO.Ref Nat)
    (preferred : IO.Ref (Std.HashSet Nat)) :
    MetaM (Option Fact) := do
  for k in (← b.outputs.getMatch goal).reverse do
    let r := b.rules[k]!
    let missing := r.inputs.filter (fun i => !support.contains (k,i))
    if missing.size > 1 then continue
    let left ← budget.get
    if left == 0 then break
    budget.set (left - 1)
    let result ← withoutModifyingState <| withNewMCtxDepth do
      try
        let p ← pattern r
        unless ← isDefEq p.conclusion goal do return none
        for slot in (if missing.isEmpty then r.inputs else missing) do
          let res ← withoutModifyingState do
            complete p support k #[] budget (r.inputs.toList.erase slot) fun hist => do
              let x := p.args[slot]!
              let need ← instantiateMVars (← inferType x)
              if need.hasMVar || need == goal then return none
              let some mid ← derive? b support need budget preferred | return none
              unless ← bindInput x mid.ty mid.pf do return none
              result? p ((merge hist mid.history).push r.id)
          if res.isSome then return res
        return none
      catch _ => return none
    if result.isSome then return result
  return none

def clash? (f : Fact) (facts : Array Fact) : MetaM (Option Fact) := do
  if f.ty.isConstOf ``False then return some f
  let no ← matchNot? f.ty
  for g in facts do
    if let some p := no then
      if ← isDefEq p g.ty then
        return some ⟨mkConst ``False, mkApp f.pf g.pf, merge g.history f.history⟩
    if let some p ← matchNot? g.ty then
      if ← isDefEq p f.ty then
        return some ⟨mkConst ``False, mkApp g.pf f.pf, merge f.history g.history⟩
  return none

namespace Residues

/-- Unsupported integer terms are unconstrained atoms. Check the reconstructed
    expression against the input before accepting any certificate. -/
def reflectInt (e : Expr) : Nat → MetaM (Form Expr)
  | 0 => return .atom e
  | fuel+1 => do
    let e := e.consumeMData
    if e.isAppOfArity ``Neg.neg 3 then return .neg (← reflectInt e.appArg! fuel)
    if let some i ← getIntValue? e then return .lit i
    if e.isAppOfArity ``HPow.hPow 6 then
      if let some n ← getNatValue? e.appArg! then
        if n ≤ 32 then return .pow (← reflectInt e.appFn!.appArg! fuel) n
    for (name,op) in [(``HAdd.hAdd, Form.add), (``HSub.hSub, Form.sub), (``HMul.hMul, Form.mul)] do
      if e.isAppOfArity name 6 then
        let a := e.appFn!.appArg!
        let b := e.appArg!
        if (← inferType a).isConstOf ``Int && (← inferType b).isConstOf ``Int then
          return op (← reflectInt a fuel) (← reflectInt b fuel)
    return .atom e

def formExpr : Form Expr → Expr
  | .atom x => mkApp2 (mkConst ``Form.atom) (mkConst ``Int) x
  | .var i => mkApp2 (mkConst ``Form.var) (mkConst ``Int) (toExpr i)
  | .lit x => mkApp2 (mkConst ``Form.lit) (mkConst ``Int) (toExpr x)
  | .add a b => mkApp3 (mkConst ``Form.add) (mkConst ``Int) (formExpr a) (formExpr b)
  | .sub a b => mkApp3 (mkConst ``Form.sub) (mkConst ``Int) (formExpr a) (formExpr b)
  | .mul a b => mkApp3 (mkConst ``Form.mul) (mkConst ``Int) (formExpr a) (formExpr b)
  | .neg a => mkApp2 (mkConst ``Form.neg) (mkConst ``Int) (formExpr a)
  | .pow a n => mkApp3 (mkConst ``Form.pow) (mkConst ``Int) (formExpr a) (toExpr n)

/-- Index both sides together. A repeated opaque term also has a single value. -/
def indexAtoms : Form Expr → StateM (Array Expr × Bool) (Form Expr)
  | .atom x => do
    let (xs, repeated) ← get
    if xs.size > 8 then return .atom x
    if let some i := xs.idxOf? x then
      set (xs, true)
      return .var i
    set (xs.push x, repeated)
    return .var xs.size
  | .add a b => return .add (← indexAtoms a) (← indexAtoms b)
  | .sub a b => return .sub (← indexAtoms a) (← indexAtoms b)
  | .mul a b => return .mul (← indexAtoms a) (← indexAtoms b)
  | .neg a => return .neg (← indexAtoms a)
  | .pow a n => return .pow (← indexAtoms a) n
  | t => return t

def refute? (h : Expr) : MetaM (Option (Expr × String)) := do
  let some (ty,l,r) := (← inferType h).eq? | return none
  unless ty.isConstOf ``Int do return none
  let a ← reflectInt l 16
  let b ← reflectInt r 16
  for m in [2:17] do
    let xs := values m a
    let ys := values m b
    if apart xs ys then
      let pos := mkApp (mkConst ``Nat.succ_pos) (toExpr (m-1))
      let proof := mkApp6 (mkConst ``reject) (toExpr m) (formExpr a) (formExpr b)
        pos (← mkEqRefl (mkConst ``Bool.true)) h
      check proof
      return some (proof, s!"Adynatos.Residues.reject mod {m} ({xs} vs {ys})")
  let (a, state) := (indexAtoms a).run (#[], false)
  let (b, (xs, repeated)) := (indexAtoms b).run state
  if !repeated || xs.size > 8 then return none
  for m in [2:17] do
    if m ^ xs.size > 256 then break
    if allApart m a b xs.size [] then
      let pos := mkApp (mkConst ``Nat.succ_pos) (toExpr (m-1))
      let proof := mkApp7 (mkConst ``rejectShared) (toExpr m) (formExpr a) (formExpr b)
        (← mkListLit (mkConst ``Int) xs.toList) pos (← mkEqRefl (mkConst ``Bool.true)) h
      check proof
      return some (proof, s!"Adynatos.Residues.rejectShared mod {m} ({m ^ xs.size} assignments)")
  return none

end Residues

/-- Transport a fact across a known equality, keeping its original proof as well.
    Prefer simpler expressions or closed terms. Never introduce obligations. -/
def transport? (g : MVarId) (eq f : Fact) : MetaM (Option Fact) := do
  let some (_,l,r) := eq.ty.eq? | return none
  let symm := !l.hasFVar || (r.hasFVar && l.approxDepth < r.approxDepth)
  let fromTerm := if symm then r else l
  if !fromTerm.hasFVar || l == r || eq.ty == f.ty ||
      (f.ty.find? (· == fromTerm)).isNone then return none
  let some rw ← observing? (g.rewrite f.ty eq.pf symm) | return none
  unless rw.mvarIds.isEmpty && !rw.eNew.hasMVar do return none
  return some ⟨rw.eNew, ← mkEqMP rw.eqProof f.pf, (merge eq.history f.history).push "Eq.mp"⟩

def proveFalse (g : MVarId) (depth : Nat) : MetaM (Option Fact) := do
  let b := book.getState (← getEnv)
  let rs := b.rules
  if rs.isEmpty then throwError "import AdynatosRules to load the theorem index"
  let mut known := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let f : Fact := ⟨d.type,d.toExpr,#[]⟩
    if let some ok ← clash? f known then return some ok
    known := known.push f
  let mut front := known
  let preferred ← IO.mkRef ({} : Std.HashSet Nat)
  for level in [:depth] do
    -- Only revisit old facts when a new equality appears.
    let old := known.size - front.size
    let mut remaining := 64
    for i in [:known.size] do
      let eq := known[i]!
      if !eq.ty.isAppOf ``Eq then continue
      for j in [(if i < old then old else 0):known.size] do
        if remaining == 0 then break
        let some f ← transport? g eq known[j]! | continue
        if known.any (·.ty == f.ty) then continue
        if let some ok ← clash? f known then return some ok
        remaining := remaining - 1
        known := known.push f
        front := front.push f
    -- Test original and derived equalities, retaining the path to each fact.
    for f in front do
      if !f.ty.isAppOf ``Eq then continue
      if let some (pf,label) := (← observing? (Residues.refute? f.pf)).join then
        return some ⟨mkConst ``False,pf,f.history.push label⟩
    -- Allow one missing premise for a closed, kernel-reducible side condition.
    let mut support : Support := {}
    let mut wants : Array Expr := #[mkConst ``False]
    for f in known do
      for key in ← b.idx.getMatch f.ty do
        support := support.insert key ((support.getD key #[]).push f)
      if let some want ← matchNot? f.ty then
        wants := wants.push want
      wants := wants.push (mkNot f.ty)
    let mut targets : Std.HashMap Nat (Array Nat) := {}
    for j in [:wants.size] do
      for k in ← b.outputs.getMatch wants[j]! do
        targets := targets.insert k ((targets.getD k #[]).push j)
    -- Join first on a shared conclusion, then on the remaining hypotheses.
    -- The initial round also tries rules with no fixed head on any premise.
    -- A new denial can make a previously uninstantiable application possible.
    let mut budget := 1800
    for f in front ++ known.take (known.size - front.size) do
      if budget == 0 then break
      let direct := if level == 0 then b.idx else b.focused
      for (k,slot) in (← direct.getMatch f.ty).reverse do
        if budget == 0 then break
        let some options := targets[k]? | continue
        let r := rs[k]!
        if (r.inputs.filter (fun i => !support.contains (k,i))).size > 1 then continue
        for j in options.take 12 do
          if budget == 0 then break
          budget := budget - 1
          let some g ← applyAt? r slot f support k (some wants[j]!) | continue
          if let some ok ← clash? {g with history := g.history.push r.id} known then return some ok
    if level+1 == depth then break
    let backBudget ← IO.mkRef 600
    for f in front do
      let some goal ← matchNot? f.ty | continue
      if let some g ← bridge? b support goal backBudget preferred then
        if let some ok ← clash? g known then return some ok
    let mut next : Array Fact := #[]
    let priority ← preferred.get
    for f in front do
      if next.size >= remaining then break
      -- Prefer rules producing a premise of a possible refutation. Keep the
      -- original order within both groups and the same per-fact limit.
      let hits := (← b.focused.getMatch f.ty).reverse
      let (first, rest) := hits.partition fun (k,_) => priority.contains k
      let mut n := 0
      for (k,slot) in first ++ rest do
        if n >= 100 then break
        let r := rs[k]!
        if (r.inputs.filter (fun i => !support.contains (k,i))).size > 1 then continue
        n := n+1
        let some g ← applyAt? r slot f support k | continue
        if known.any (fun d => d.ty == g.ty) then continue
        if next.any (fun d => d.ty == g.ty) then continue
        let g := { g with history := g.history.push r.id }
        if let some ok ← clash? g known then return some ok
        if let some ok ← clash? g next then return some ok
        next := next.push g
        if next.size >= remaining then break
    if next.isEmpty then break
    known := known ++ next
    front := next
  return none

def solve (g : MVarId) (depth : Nat) : MetaM (Option (Array String)) := do
  let (_,g) ← g.intros
  let g ← if (← g.withContext <| matchNot? (← g.getType)).isSome then
    pure (← g.intro1P).2 else pure g
  g.withContext do
    let t ← g.getType
    let some result ← proveFalse g depth | return none
    let term ← if t.isConstOf ``False then pure result.pf else mkFalseElim t result.pf
    g.assign term
    return some result.history

elab "adynatos" n:(num)? : tactic => do
  let depth := n.map (·.getNat) |>.getD 3
  let some names ← solve (← getMainGoal) depth | throwError "UNKNOWN within Adynatos search limits"
  logInfo m!"Adynatos used {names}"
  replaceMainGoal []

end Adynatos
