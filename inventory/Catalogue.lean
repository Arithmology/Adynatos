import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean
open Lean Meta Elab Command

namespace Adynatos
structure Rule where
  name : Name
  dir : Nat  -- 0 implication, 1 Iff.mp, 2 Iff.mpr
  inputs : Array Nat
  deriving BEq, Inhabited, Repr

def scan : MetaM (Nat × Nat × Nat × Array Rule) := do
  let env ← getEnv
  let mut total := 0
  let mut conditional := 0
  let mut iff := 0
  let mut rules := #[]
  for (nm, info) in env.constants.toList do
    unless info matches .thmInfo _ do continue
    if nm.isInternal || isPrivateName nm then continue
    let some idx := env.getModuleIdxFor? nm | continue
    unless (`Mathlib).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    total := total+1
    let (ins,eqv,n) ← forallTelescope info.type fun xs body => do
      let mut ins := #[]
      for i in [:xs.size] do
        let d ← xs[i]!.fvarId!.getDecl
        if d.binderInfo.isExplicit && (← isProp d.type) then ins := ins.push i
      return (ins,body.isAppOf ``Iff,xs.size)
    unless ins.isEmpty do conditional := conditional+1
    if eqv then
      iff := iff+1
      rules := (rules.push ⟨nm,1,ins.push n⟩).push ⟨nm,2,ins.push n⟩
    else if !ins.isEmpty then
      rules := rules.push ⟨nm,0,ins⟩
  return (total,conditional,iff,rules.qsort fun a b =>
    if a.name == b.name then a.dir < b.dir else Name.lt a.name b.name)
 
def Rule.id (r : Rule) : String :=
  toString r.name ++ (if r.dir == 0 then "" else if r.dir == 1 then " [mp]" else " [mpr]")

/-- Apply the selected direction of an equivalence or retain an implication. -/
def directed (r : Rule) (body pf : Expr) : Expr × Expr × Expr :=
  if r.dir == 0 then (mkConst ``True,body,pf) else
  let a := body.appFn!.appArg!
  let b := body.appArg!
  if r.dir == 1 then (a,b,mkApp3 (mkConst ``Iff.mp) a b pf)
  else (b,a,mkApp3 (mkConst ``Iff.mpr) a b pf)

def withSource {α : Type} (r : Rule) (k : Array Expr → Expr → Expr → MetaM α) : MetaM α := do
  let c ← getConstInfo r.name
  forallTelescope c.type fun xs body => do
    let pf := mkAppN (mkConst r.name (c.levelParams.map Level.param)) xs
    let (a,b,t) := directed r body pf
    if r.dir == 0 then k xs b t else
      withLocalDeclD `given a fun h => k (xs.push h) b (mkApp t h)

structure Pattern where
  args : Array Expr
  bis : Array BinderInfo
  conclusion : Expr
  term : Expr

def pattern (r : Rule) : MetaM Pattern := do
  let c ← mkConstWithFreshMVarLevels r.name
  let (xs,bi,body) ← forallMetaTelescope (← inferType c)
  let (a,b,t) := directed r body (mkAppN c xs)
  if r.dir == 0 then return ⟨xs,bi,b,t⟩
  let h ← mkFreshExprMVar a
  return ⟨xs.push h,bi.push .default,b,mkApp t h⟩

abbrev Index := DiscrTree (Nat × Nat)

def makeIndex (rs : Array Rule) (selective : Bool := false) : MetaM Index := do
  let mut idx := {}
  for i in [:rs.size] do
    let r := rs[i]!
    let entry ← withNewMCtxDepth do
      let p ← pattern r
      let mut keys := #[]
      for j in r.inputs do
        let t ← inferType p.args[j]!
        let path ← DiscrTree.mkPath t
        if selective && (!t.consumeMData.getAppFn.isConst || path[0]? == some .star) then continue
        keys := keys.push (path,j)
      pure keys
    for (keys,j) in entry do
      idx := (idx : Index).insertKeyValue keys (i,j)
  return idx

/-- Infer all non-proof parameters, including typeclass arguments. Fail closed. -/
def finish? (p : Pattern) : MetaM (Option (Expr × Expr)) := do
  for i in [:p.args.size] do
    let x := p.args[i]!
    if p.bis[i]!.isInstImplicit && !(← x.mvarId!.isAssigned) then
      let t ← instantiateMVars (← inferType x)
      if t.hasExprMVar then return none
      let some inst ← synthInstance? t | return none
      unless ← isDefEq x inst do return none
  let term ← instantiateMVars p.term
  let goal ← instantiateMVars p.conclusion
  if term.hasMVar || goal.hasMVar then return none
  return some (goal,term)

/-- Match a premise by definitional equality. Proof arguments remain dependent. -/
def bindInput (x ty pf : Expr) : MetaM Bool := do
  unless ← isDefEq (← inferType x) ty do return false
  if ← x.mvarId!.isAssigned then isDefEq x pf else
    x.mvarId!.assign pf
    return true

def closeConflict (xs : Array Expr) (q pf : Expr) : MetaM (Expr × Expr) := do
  withLocalDeclD `denied (mkNot q) fun h => do
    let vs := xs.push h
    return (← mkForallFVars vs (mkConst ``False), ← mkLambdaFVars vs (mkApp h pf))

end Adynatos
