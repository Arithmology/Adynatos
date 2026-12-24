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
/-- Reify only polynomials in quantified integers. Opaque terms and
    non-polynomial hypotheses stay available to the ordinary search. -/
private def tree (xs : Array Expr) : Residues.Form Expr → Option Json
  | .atom x => do
    let i ← xs.idxOf? x
    return .arr #[.str "var",toJson i]
  | .lit n => some (toJson n)
  | .add a b => do return .arr #[.str "+",← tree xs a,← tree xs b]
  | .sub a b => do return .arr #[.str "-",← tree xs a,← tree xs b]
  | .mul a b => do return .arr #[.str "*",← tree xs a,← tree xs b]
  | .neg a => do return .arr #[.str "-",toJson 0,← tree xs a]
  | .pow a n => do return .arr #[.str "^",← tree xs a,toJson n]
  | .var _ => none

elab "#polynomials " tag:str " : " t:term : command => do
  let (rows,divs) ← liftTermElabM do
    let ty ← Term.elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    forallTelescope (← instantiateMVars ty) fun xs _ => do
      let mut rows := #[]
      let mut divs := #[]
      for h in xs do
        let hyp ← inferType h
        if hyp.isAppOfArity ``Dvd.dvd 4 && hyp.getAppArgs[0]!.isConstOf ``Int then
          let some lhs := tree xs (← Residues.reflectInt hyp.appFn!.appArg! 16) | continue
          let some rhs := tree xs (← Residues.reflectInt hyp.appArg! 16) | continue
          divs := divs.push (Json.arr #[lhs,rhs])
        let some (α,l,r) := hyp.eq? | continue
        unless α.isConstOf ``Int do continue
        let some p := tree xs (.sub (← Residues.reflectInt l 16) (← Residues.reflectInt r 16))
          | continue
        rows := rows.push p
      return (rows,divs)
  let row := Json.mkObj [("id",toJson tag.getString),("polynomials",toJson rows),("divides",toJson divs)]
  logInfo m!"POLYNOMIALS {row.compress}"

elab "#probe " tag:str d:num seed:(adynatosSeed)* " : " t:term : command => do
  let extra := seed.map readSeed
  let ty ← liftTermElabM do
    let ty ← Term.elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars ty
  let mut route : Option (Array String × String) := none
  let mut found := 0
  for i in [1:d.getNat+1] do
    route ← liftTermElabM do
      let g ← mkFreshExprMVar ty
      let some names ← solve g.mvarId! i (i == d.getNat) extra | return none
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
