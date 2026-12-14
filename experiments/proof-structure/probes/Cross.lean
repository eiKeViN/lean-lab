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
  let env ← getEnv
  let mut deps := v.getUsedConstantsAsSet
  for _ in [0:5] do
    for d in deps.toList do
      if n.isPrefixOf d then
        if let some val := env.find? d then
          deps := deps ++ val.getUsedConstantsAsSet
  let ds := deps.toList.filter (fun m => m.toString.contains "arxiv_2602")
  IO.println s!"ARITY {i.getId} {v.type.getForallArity} | {ds}"
