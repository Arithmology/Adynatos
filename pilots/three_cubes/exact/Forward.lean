import Catalogue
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
  history : Array Nat := #[]
  deriving Inhabited

def merge (a b : Array Nat) := b.foldl (fun r i => if r.contains i then r else r.push i) a

abbrev Support := Std.HashMap (Nat × Nat) (Array Fact)

/-- Fill remaining explicit premises from the same context by bounded backtracking. -/
def complete (p : Pattern) (support : Support) (k : Nat) (hist : Array Nat) (budget : IO.Ref Nat)
    (todo : List Nat) : MetaM (Option Fact) := do
  match todo with
  | [] =>
    let some (ty,pf) ← finish? p | return none
    return some ⟨ty,pf,hist⟩
  | j :: js =>
    let ty ← instantiateMVars (← inferType p.args[j]!)
    if !ty.hasFVar && !ty.hasMVar then
      let saved ← saveState
      try
        if ← isDefEq (← mkDecide ty) (mkConst ``Bool.true) then
          if ← bindInput p.args[j]! ty (← mkDecideProof ty) then
            if let some w ← complete p support k hist budget js then return some w
      catch _ => pure ()
      saved.restore
    for f in support.getD (k,j) #[] do
      let n ← budget.get
      if n == 0 then return none
      budget.set (n-1)
      let saved ← saveState
      try
        if ← bindInput p.args[j]! f.ty f.pf then
          if let some w ← complete p support k (merge hist f.history) budget js then return some w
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
      complete p support k f.history budget (r.inputs.toList.erase slot)
    catch _ => return none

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

def proveFalse (depth : Nat) : MetaM (Option Fact) := do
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
  for level in [:depth] do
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
          if let some ok ← clash? {g with history := g.history.push k} known then return some ok
    if level+1 == depth then break
    let mut next : Array Fact := #[]
    for f in front do
      if next.size >= 64 then break
      let hits ← b.focused.getMatch f.ty
      let mut n := 0
      for (k,slot) in hits.reverse do
        if n >= 100 then break
        let r := rs[k]!
        if (r.inputs.filter (fun i => !support.contains (k,i))).size > 1 then continue
        n := n+1
        let some g ← applyAt? r slot f support k | continue
        if known.any (fun d => d.ty == g.ty) then continue
        if next.any (fun d => d.ty == g.ty) then continue
        let g := { g with history := g.history.push k }
        if let some ok ← clash? g known then return some ok
        if let some ok ← clash? g next then return some ok
        if next.size < 64 then next := next.push g else break
    if next.isEmpty then break
    known := known ++ next
    front := next
  return none

def solve (g : MVarId) (depth : Nat) : MetaM (Option (Array String)) := do
  let (_,g) ← g.intros
  let g ← if (← g.withContext <| matchNot? (← g.getType)).isSome then
    pure (← g.intro1P).2 else pure g
  g.withContext do
    let some result ← proveFalse depth | return none
    let t ← g.getType
    let term ← if t.isConstOf ``False then pure result.pf else mkFalseElim t result.pf
    g.assign term
    let rs := (book.getState (← getEnv)).rules
    return some (result.history.map fun i => rs[i]!.id)

elab "adynatos" n:(num)? : tactic => do
  let depth := n.map (·.getNat) |>.getD 3
  let some names ← solve (← getMainGoal) depth | throwError "UNKNOWN within Adynatos search limits"
  logInfo m!"Adynatos used {names}"
  replaceMainGoal []

end Adynatos
