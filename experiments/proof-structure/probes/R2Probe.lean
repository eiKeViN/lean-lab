module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
public meta import Lean.Elab.Term
public section
open Lean Elab Command
private meta def spanText (s : Syntax) : String :=
  s!"{s.getPos?.get!.byteIdx} {s.getTailPos?.get!.byteIdx}"
private meta partial def dumpChain (s : Syntax) : CommandElabM Unit := do
  if s.getKind == ``Lean.calcTactic || s.getKind == ``Lean.calc then
    IO.println s!"CHAIN {spanText s} {s.getKind}"
  if s.getKind == ``Lean.calcStep || s.getKind == ``Lean.calcFirstStep then
    IO.println s!"STEP {spanText s} {s.getKind} {s.getNumArgs} {(s.getArgs.map spanText).toList}"
  for c in s.getArgs do dumpChain c
elab "bench_decl " cmd:command : command => do
  let before ← IO.getNumHeartbeats
  elabCommand cmd
  let finish ← IO.getNumHeartbeats
  IO.println s!"MEASURE {finish - before}"
  IO.println s!"DECL {spanText cmd.raw}"
  dumpChain cmd
elab "bench_info " i:ident : command => do
  let n ← liftCoreM <| Lean.realizeGlobalConstNoOverload i
  let v ← getConstInfo n
  let direct := v.getUsedConstantsAsSet.toList.filter (fun m => m.toString.contains "arxiv_2602")
  let ax ← Lean.collectAxioms n
  IO.println s!"AUDIT {i.getId} | {direct} | {ax}"
  let env ← getEnv
  let mut deps := v.getUsedConstantsAsSet
  for _ in [0:5] do
    for d in deps.toList do
      if n.isPrefixOf d then
        if let some val := env.find? d then
          deps := deps ++ val.getUsedConstantsAsSet
  let ds := deps.toList.filter (fun m => m.toString.contains "arxiv_2602")
  IO.println s!"ARITY {i.getId} {v.type.getForallArity} | {ds}"
