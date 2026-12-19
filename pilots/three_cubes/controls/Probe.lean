import AdynatosRules
open Lean Meta Elab Command Adynatos
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_cmd do
  let b := book.getState (← getEnv)
  let mut names : Std.HashSet Name := {}
  let mut dirs : Std.HashSet Nat := {}
  for (k,_) in b.focused.values do
    names := names.insert b.rules[k]!.name
    dirs := dirs.insert k
  logInfo m!"Anchored {names.size} {dirs.size}"
elab "#probe " tag:str d:num " : " t:term : command => do
  let ty ← liftTermElabM do
    let ty ← Term.elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars ty
  let mut route : Option (Array String × String) := none
  let mut found := 0
  for i in [1:d.getNat+1] do
    route ← liftTermElabM do
      let g ← mkFreshExprMVar ty
      let some names ← solve g.mvarId! i | return none
      let pf ← instantiateMVars g
      if pf.hasMVar then throwError "unresolved arguments"
      -- Make the proposition explicit so a printed decision can be elaborated alone.
      let rendered := pf.replace fun e =>
        if e.isAppOfArity ``of_decide_eq_true 3 then
          some (.letE `checked e.getAppArgs[0]! e (.bvar 0) true)
        else none
      let pretty ← withOptions (fun opts =>
        (opts.setBool `pp.proofs true).setBool `pp.letVarTypes true) (ppExpr rendered)
      return some (names,pretty.pretty)
    if route.isSome then
      found := i
      break
  let row := Json.mkObj [("id",toJson tag.getString),("depth",toJson found),("used",toJson (route.map Prod.fst)),
                         ("term",toJson (route.map Prod.snd))]
  logInfo m!"ADYNATOS {row.compress}"
