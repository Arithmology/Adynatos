import AdynatosCatalogue
import AdynatosResidues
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
  -- The reflected certificates are closed computations over finite lists.
  -- Kernel reduction avoids expensive elaborator unfolding on large forms.
  for m in [2:17] do
    let xs := values m a
    let ys := values m b
    if apart xs ys then
      let pos := mkApp (mkConst ``Nat.succ_pos) (toExpr (m-1))
      let proof := mkApp6 (mkConst ``reject) (toExpr m) (formExpr a) (formExpr b)
        pos (← mkEqRefl (mkConst ``Bool.true)) h
      checkWithKernel proof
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
      checkWithKernel proof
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

/-- A local query. Only a closed proof leaves this scope, even on a timeout.
    Share a bounded set of derived facts in addition to local hypotheses. -/
def grindFact? (target : Expr) (facts : Array Fact) : MetaM (Option Fact) :=
    withoutModifyingState <| withNewMCtxDepth do
  let params ← Grind.mkDefaultParams {
    revert := false, abstractProof := false, branches := 8, ematch := 3, instances := 100 }
  let mut params := params
  for f in facts do
    if params.extraFacts.size >= 24 then break
    if !f.history.isEmpty && !f.ty.isForall && f.ty.approxDepth ≤ 16 then
      params := { params with extraFacts := params.extraFacts.push f.pf }
  let m ← mkFreshExprSyntheticOpaqueMVar target
  let run := Grind.main m.mvarId! params
  let result ← if (← readThe Core.Context).maxHeartbeats == 0 then
    withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 300000000 }) run
    else run
  if result.failure?.isSome then return none
  let pf ← instantiateMVars m
  if pf.hasMVar || pf.hasSorry then return none
  let mut used := #[]
  for f in facts do
    if !f.history.isEmpty && (pf.find? (· == f.pf)).isSome then
      used := merge used f.history
  return some ⟨target,pf,used.push "grind"⟩

/-- Cache proposition identities, not the proof terms or the derivation paths.
    Newly discovered facts are processed on the next pass. -/
structure Agenda where
  seen : Std.HashSet Expr := {}
  pending : Array Fact := #[]
  capacity : Nat := 64
  deriving Inhabited

def Agenda.add (q : Agenda) (f : Fact) : Agenda :=
  let key := f.ty.cleanupAnnotations
  if q.pending.size >= q.capacity || q.seen.contains key then q else
    { q with seen := q.seen.insert key, pending := q.pending.push f }

/-- Propose relations between existing terms even when there is no explicit
    denied conclusion. A successful query becomes ordinary input to the index,
    equality transport and residue tests. -/
def discover (facts front : Array Fact) (tried : IO.Ref (Std.HashSet Expr))
    (q : Agenda) : MetaM Agenda := do
  let mut q := q
  for f in front do
    -- Instantiate a forbidden witness at small constants without assuming
    -- the witness exists. Keep the original denial for other instantiations.
    if let some denied ← matchNot? f.ty then
      if denied.isAppOfArity ``Exists 2 && denied.appFn!.appArg!.isConstOf ``Int then
        let pred := denied.appArg!
        for i in [0,1,-1] do
          let x := toExpr (i : ℤ)
          let ty := (mkApp pred x).headBeta
          let pf ← withLocalDeclD `witness ty fun h => do
            let ex ← mkAppOptM ``Exists.intro #[none,some pred,some x,some h]
            mkLambdaFVars #[h] (mkApp f.pf ex)
          q := q.add ⟨mkNot ty, pf, f.history.push s!"exclude witness {i}"⟩
    if f.ty.isAppOfArity ``And 2 then
      for proj in [``And.left, ``And.right] do
        let pf ← mkAppM proj #[f.pf]
        q := q.add ⟨← inferType pf, pf, f.history.push proj.toString⟩
  -- A difference can eliminate a shared parameter. Use each unordered
  -- pair once and never generate differences of differences.
  let eqs := (front.filter fun f => f.history.isEmpty &&
    f.ty.eq?.any (fun (t,_,_) => t.isConstOf ``Int)).take 5
  for i in [:eqs.size] do
    for j in [i+1:eqs.size] do
      let pf ← mkAppM ``Residues.difference #[eqs[i]!.pf, eqs[j]!.pf]
      q := q.add ⟨← inferType pf, pf, #["Adynatos.Residues.difference"]⟩
  unless facts.any (fun f => f.history.isEmpty && (f.ty.isAppOf ``LE.le || f.ty.isAppOf ``LT.lt)) do return q
  let mut terms := #[]
  for f in facts do
    if !f.history.isEmpty && f.history.back? != some "Eq.mp" then continue
    if f.ty.isAppOf ``LE.le || f.ty.isAppOf ``LT.lt || f.ty.isAppOf ``Eq then
      for x in [f.ty.appFn!.appArg!, f.ty.appArg!] do
        if x.hasFVar && !terms.contains x && terms.size < 10 then
          terms := terms.push x
  for i in [:terms.size] do
    for j in [i+1:terms.size] do
      if (← tried.get).size >= 12 then return q
      let x := terms[i]!
      let y := terms[j]!
      unless (← inferType x) == (← inferType y) do continue
      let eq ← mkEq x y
      if q.seen.contains eq || q.seen.contains (← mkEq y x) || (← tried.get).contains eq then
        continue
      tried.modify (·.insert eq)
      if let some f := (← observing? (grindFact? eq facts)).join then
        q := q.add { f with history := f.history.push "intermediate equality" }
  return q

def proveFalse (g : MVarId) (depth : Nat) (shared : Bool) : MetaM (Option Fact) := do
  let b := book.getState (← getEnv)
  let rs := b.rules
  if rs.isEmpty then throwError "import AdynatosRules to load the theorem index"
  let mut queue : Agenda := { capacity := (← getLCtx).numIndices }
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let f : Fact := ⟨d.type,d.toExpr,#[]⟩
    if let some ok ← clash? f queue.pending then return some ok
    queue := queue.add f
  let mut known := queue.pending
  let mut front := known
  if shared then
    if let some ok := (← observing? (grindFact? (mkConst ``False) #[])).join then return some ok
  let tried ← IO.mkRef ({} : Std.HashSet Expr)
  let preferred ← IO.mkRef ({} : Std.HashSet Nat)
  for level in [:depth] do
    queue := { queue with pending := #[], capacity := 64 }
    -- Only revisit old facts when a new equality appears.
    let old := known.size - front.size
    let mut remaining := 64
    for i in [:known.size] do
      let eq := known[i]!
      if !eq.ty.isAppOf ``Eq then continue
      for j in [(if i < old then old else 0):known.size] do
        if remaining == 0 then break
        let some f ← transport? g eq known[j]! | continue
        let q := queue.add f
        if q.pending.size == queue.pending.size then continue
        queue := q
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
    queue := { queue with pending := #[], capacity := remaining }
    if shared then
      queue ← discover known front tried queue
      for f in queue.pending do
        if let some ok ← clash? f known then return some ok
    let priority ← preferred.get
    for f in front do
      if queue.pending.size >= remaining then break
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
        if queue.seen.contains g.ty.cleanupAnnotations then continue
        let g := { g with history := g.history.push r.id }
        if let some ok ← clash? g known then return some ok
        if let some ok ← clash? g queue.pending then return some ok
        queue := queue.add g
        if queue.pending.size >= remaining then break
    if queue.pending.isEmpty then break
    known := known ++ queue.pending
    front := queue.pending
  if shared then
    if known.any (fun f => !f.history.isEmpty) then
      return (← observing? (grindFact? (mkConst ``False) known)).join
  return none

def explore (g : MVarId) (depth : Nat) (shared : Bool) (fuel : Nat) : MetaM (Option (Array String)) := do
  let (_,g) ← g.intros
  let g ← if (← g.withContext <| matchNot? (← g.getType)).isSome then
    pure (← g.intro1P).2 else pure g
  g.withContext do
    let t ← g.getType
    if let some result ← proveFalse g depth shared then
      let term ← if t.isConstOf ``False then pure result.pf else mkFalseElim t result.pf
      g.assign term
      return some result.history
    unless shared do return none
    let fuel+1 := fuel | return none
    -- An alternative closes only when every child has its own proof.
    for h in ← getLCtx do
      if h.isImplementationDetail || !(h.type.isAppOf ``Or || h.type.isAppOf ``Exists) then continue
      let saved ← saveState
      let mut history := #["cases " ++ h.type.getAppFn.constName!.toString]
      let mut complete := true
      for child in ← g.cases h.fvarId do
        let some used ← explore child.mvarId depth shared fuel | complete := false; break
        history := merge history used
      if complete then return some history
      saved.restore
      break
    return none

/-- Add a separately proved intermediate theorem specialized at the original
    binders. The proof is let-bound, never a new assumption of the result. -/
def solve (g : MVarId) (depth : Nat) (shared := true)
    (seeds : Array (Name × Array Nat) := #[]) : MetaM (Option (Array String)) := do
  if seeds.isEmpty then return ← explore g depth shared (min 3 depth)
  let (xs,sub) ← g.intros
  let mut child := sub
  let mut supplied := #[]
  for (name, indices) in seeds do
    let (id, next) ← child.withContext do
      if indices.any (· >= xs.size) then throwError "bad intermediate argument index"
      let pf := mkAppN (mkConst name) (indices.map fun i => mkFVar xs[i]!)
      check pf
      unless ← isProp (← inferType pf) do throwError "expected a proved proposition"
      child.note `intermediate pf
    supplied := supplied.push (name,id)
    child := next
  let some hist ← explore child depth shared (min 3 depth) | return none
  let pf ← instantiateMVars (mkMVar child)
  let used := supplied.filterMap fun (name,id) =>
    if pf.containsFVar id then some (toString name) else none
  return some (used ++ hist)

syntax adynatosSeed := "using" ident num*

def readSeed (seed : TSyntax ``adynatosSeed) : Name × Array Nat :=
  (seed.raw[1].getId, seed.raw[2].getArgs.map (·.isNatLit?.get!))

elab "adynatos" n:(num)? seed:(adynatosSeed)* : tactic => do
  let depth := n.map (·.getNat) |>.getD 3
  let extra := seed.map readSeed
  let some names ← solve (← getMainGoal) depth true extra | throwError "UNKNOWN within Adynatos search limits"
  logInfo m!"Adynatos used {names}"
  replaceMainGoal []

end Adynatos
