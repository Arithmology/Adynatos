import AdynatosCatalogue
open Lean Meta Elab Command Adynatos
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
namespace Adynatos

def declareProof (nm : Name) (r : Rule) (xs : Array Expr) (q pf : Expr) : MetaM Unit := do
  let (ty,tm) ← closeConflict xs q pf
  let ci ← getConstInfo r.name
  addDecl <| .thmDecl {name := nm, levelParams := ci.levelParams, type := ty, value := tm}

def pair? (rs : Array Rule) (idx : Index) (r : Rule) (xs : Array Expr) (q pf : Expr) :
    MetaM (Option (Nat × Expr × Expr)) := do
  if q.isConstOf ``False || q.isConstOf ``True then return none
  for i in r.inputs do
    if ← isDefEq (← inferType xs[i]!) q then return none
  let hits ← idx.getMatch q
  let mut tries := 0
  for (j,slot) in hits.reverse do
    let s := rs[j]!
    if s.name == r.name || s.inputs.size != 1 then continue
    if tries >= 64 then break
    tries := tries+1
    let res ← withNewMCtxDepth do
      try
        let p ← pattern s
        unless ← bindInput p.args[slot]! q pf do return none
        let some (out,term) ← finish? p | return none
        if out.isConstOf ``True || (← isDefEq out q) then return none
        if out.getAppFn == q.getAppFn || (out.find? (· == q)).isSome then return none
        for i in r.inputs do
          if ← isDefEq out (← inferType xs[i]!) then return none
        return some (j,out,term)
      catch _ => return none
    if res.isSome then return res
  return none

end Adynatos
run_cmd do
  let (t,c,i,rs) ← liftTermElabM do scan
  logInfo m!"total {t}, condition {c}, iff {i}, union {rs.size-i}, edges {rs.size}"
  let rows ← liftTermElabM do
    let idx ← makeIndex rs true
    let mut rows := #[]
    for k in [:rs.size] do
      let r := rs[k]!
      let nm := Name.mkSimple s!"AdynatosRule{k}"
      let pn := Name.mkSimple s!"AdynatosPair{k}"
      let dest ← withSource r fun xs q pf => do
        declareProof nm r xs q pf
        let some (j,out,term) ← pair? rs idx r xs q pf | return none
        declareProof pn r xs out term
        return some j
      let env ← getEnv
      let modName := env.header.moduleNames[(env.getModuleIdxFor? r.name).get!.toNat]!
      let mut data := [("source",toJson r.name.toString),("module",toJson modName.toString),
                       ("direction",toJson r.dir),("premises",toJson r.inputs.size),
                       ("root",toJson nm.toString)]
      if let some j := dest then
        data := ("follow",toJson j) :: ("pair",toJson pn.toString) :: data
      rows := rows.push (Json.mkObj data)
    return rows
  let report := Json.mkObj [("total",toJson t),("conditional",toJson c),("iff",toJson i),
      ("union",toJson (rs.size-i)),("rules",Json.arr rows)]
  IO.FS.writeFile "catalogue.json" report.compress
