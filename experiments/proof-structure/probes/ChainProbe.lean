module
public meta import Lean.Elab.Command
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
elab "inspect_decl " cmd:command : command => do
  IO.println s!"DECL {spanText cmd.raw}"
  dumpChain cmd
  elabCommand cmd
