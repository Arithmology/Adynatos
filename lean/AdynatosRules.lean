import AdynatosForward
open Lean Meta Elab Command Adynatos

set_option maxHeartbeats 0 in
run_cmd do
  let (_,_,_,rs) ← liftTermElabM do scan
  let idx ← liftTermElabM do buildBook rs
  modifyEnv fun env => book.addEntry env idx
