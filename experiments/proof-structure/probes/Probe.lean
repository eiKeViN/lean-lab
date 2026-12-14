module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
public meta import Lean.Elab.Term
public section
open Lean Elab Command
elab "bench_decl " cmd:command : command => do
  let before ← IO.getNumHeartbeats
  elabCommand cmd
  let finish ← IO.getNumHeartbeats
  IO.println s!"MEASURE {finish - before}"
elab "bench_info " i:ident : command => do
  let n ← liftCoreM <| Lean.realizeGlobalConstNoOverload i
  let v ← getConstInfo n
  let deps := v.getUsedConstantsAsSet.toList.filter (fun m => m.toString.contains "arxiv_2602")
  let ax ← Lean.collectAxioms n
  IO.println s!"AUDIT {i.getId} | {deps} | {ax}"
