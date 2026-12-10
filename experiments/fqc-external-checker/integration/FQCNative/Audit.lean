module
public meta import Lean
public meta import Lean.Compiler.ImplementedByAttr
public meta import Lean.Compiler.ExternAttr

/-!
Audit stock Lean 4.35 native-computation axioms and their runtime replacements.

Native axiom shape, name and owner are checked against explicitly generated source
modules. These are provenance checks, not authentication of the evaluator: source
identity and exclusion of arbitrary axiom-producing metaprograms must also be
checked by the experiment runner. Runtime dependency discovery conservatively
walks declaration values and replacement edges, rather than modeling compiler
proof erasure, optimization, or foreign-library transitive calls.
-/
public meta section
namespace FQCNativeAudit
open Lean Meta Elab Command

private def standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

private def owner (env : Environment) (name : Name) : Name :=
  match env.getModuleIdxFor? name with
  | some i => env.header.modules[i.toNat]!.module
  | none => env.mainModule

private partial def canonical : Expr → Expr
  | .mdata _ e => canonical e
  | .forallE _ a b k => .forallE .anonymous (canonical a) (canonical b) k
  | .lam _ a b k => .lam .anonymous (canonical a) (canonical b) k
  | .letE _ a v b n => .letE .anonymous (canonical a) (canonical v) (canonical b) n
  | .app f a => .app (canonical f) (canonical a)
  | .proj n i e => .proj n i (canonical e)
  | e => e

private def nativeName (name : Name) : Bool :=
  let text := name.toString
  (text.splitOn "_native.native_decide.ax").length > 1 ||
    (text.splitOn "_native.decide.ax").length > 1

private def nativeExpression? (info : ConstantInfo) : Option Expr := do
  match info with
  | .axiomInfo _ => pure ()
  | _ => none
  let args := info.type.getAppArgs
  if info.type.isAppOfArity ``Eq 3 && args[0]!.isConstOf ``Bool &&
      args[2]!.isConstOf ``Bool.true then some args[1]! else none

private def nativeRecord (env : Environment) (allowed : Array Name)
    (name : Name) : CommandElabM (Json × Expr) := do
  let some info := env.find? name | throwError "Missing native axiom {name}"
  unless nativeName name do throwError "Unexpected reachable axiom {name}"
  unless allowed.contains (owner env name) do
    throwError "Native axiom {name} belongs to unregistered module {owner env name}"
  let some e := nativeExpression? info |
    throwError "Malformed native axiom {name}: expected a closed Boolean equality to true"
  if e.hasFVar || e.hasMVar then throwError "Open native axiom {name}"
  return (Json.mkObj [
    ("name", toJson name.toString), ("module", toJson (owner env name).toString),
    ("type_expr", toJson (reprStr (canonical info.type))),
    ("boolean_expr", toJson (reprStr (canonical e)))], e)

private def libraryOwner (name : Name) : Bool :=
  #[`Init, `Lean, `Std, `Mathlib, `Batteries, `Qq, `Aesop, `Plausible,
    `ImportGraph, `ProofWidgets, `Physlib, `QuantumInfo].any (·.isPrefixOf name)

private def expectedReplacement (name impl : Name) : Bool :=
  (name == `FQCNative.stage1 && impl == `FQCNative.checkBatch) ||
  (name == `FQCNative.stage2 && impl == `FQCNative.Stage2.checkBatch)

private def externJson : ExternEntry → Json
  | .adhoc b => Json.mkObj [("kind", toJson "adhoc"), ("backend", toJson b.toString)]
  | .inline b p => Json.mkObj [("kind", toJson "inline"), ("backend", toJson b.toString),
      ("pattern", toJson p)]
  | .standard b f => Json.mkObj [("kind", toJson "standard"), ("backend", toJson b.toString),
      ("symbol", toJson f)]
  | .opaque => Json.mkObj [("kind", toJson "opaque")]

private def runtimeReport (env : Environment) (expressions : Array Expr) : CommandElabM Json := do
  let mut todo : Array Name := #[]
  for e in expressions do todo := todo ++ e.getUsedConstants
  let mut seen : Std.HashSet Name := {}
  let mut implementations : Array (Name × Json) := #[]
  let mut externs : Array (Name × Json) := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "Unknown native dependency {name}"
    let mod := owner env name
    if let some impl := Compiler.getImplementedBy? env name then
      unless libraryOwner mod || expectedReplacement name impl do
        throwError "Unregistered runtime replacement {name} -> {impl} in {mod}"
      implementations := implementations.push (name, Json.mkObj [
        ("declaration", toJson name.toString), ("implementation", toJson impl.toString),
        ("module", toJson mod.toString), ("implementation_module", toJson (owner env impl).toString),
        ("policy", toJson (if expectedReplacement name impl then "project-registered" else "pinned-library"))])
      todo := todo.push impl
    if let some ext := getExternAttrData? env name then
      unless libraryOwner mod do
        throwError "Unregistered external runtime function {name} in {mod}"
      externs := externs.push (name, Json.mkObj [
        ("declaration", toJson name.toString), ("module", toJson mod.toString),
        ("entries", toJson (ext.entries.map externJson))])
    -- Theorems have no runtime body. Include logical definition bodies as well
    -- as replacement bodies so that this approximation errs toward disclosure.
    match info with
    | .thmInfo _ => pure ()
    | _ =>
      if let some value := info.value? (allowOpaque := true) then
        todo := todo ++ value.getUsedConstants
  for (name, impl) in #[( `FQCNative.stage1, `FQCNative.checkBatch),
      (`FQCNative.stage2, `FQCNative.Stage2.checkBatch)] do
    unless Compiler.getImplementedBy? env name == some impl do
      throwError "Registered runtime mapping missing or changed: {name} -> {impl}"
  return Json.mkObj [
    ("dependency_approximation", toJson "declaration values plus implemented_by edges; theorem bodies erased; compiler transformations and foreign-call closure not modeled"),
    ("visited_constants", toJson seen.size),
    ("implemented_by", toJson ((implementations.qsort (fun a b => Name.lt a.1 b.1)).map (·.2))),
    ("extern", toJson ((externs.qsort (fun a b => Name.lt a.1 b.1)).map (·.2)))]

/-- Export exact transitive axiom dependencies and conservative runtime mappings.
`allowedNativeModules` must come from the independently checked source renderer.
This does not treat axiom naming conventions as an authentication mechanism. -/
def exportReport (path : System.FilePath) (roots : Array Name)
    (allowedNativeModules : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut reached : Std.HashSet Name := {}
  let mut rootRecords : Array (String × Json) := #[]
  for root in roots do
    unless env.contains root do throwError "Missing audited theorem {root}"
    let deps ← collectAxioms root
    let deps := deps.qsort Name.lt
    rootRecords := rootRecords.push (root.toString, toJson (deps.map Name.toString))
    for name in deps do reached := reached.insert name
  let native := (reached.toArray.filter (!standard.contains ·)).qsort Name.lt
  let mut records : Array Json := #[]
  let mut expressions : Array Expr := #[]
  for name in native do
    let (record, e) ← nativeRecord env allowedNativeModules name
    records := records.push record
    expressions := expressions.push e
  -- Also enumerate generated-module axioms that are not reached from the roots.
  -- Reject a non-native axiom even if currently unused in an approved module.
  let mut importedNative : Array Name := #[]
  for (name, info) in env.constants do
    if allowedNativeModules.contains (owner env name) then
      if info matches .axiomInfo _ then
        if standard.contains name then continue
        let _ ← nativeRecord env allowedNativeModules name
        importedNative := importedNative.push name
  importedNative := importedNative.qsort Name.lt
  let runtime ← runtimeReport env expressions
  let report := Json.mkObj [
    ("status", toJson "passed"),
    ("native_axiom_provenance", toJson "stock-native naming, Boolean equality shape, source-module allowlist; generator source identity checked separately"),
    ("standard_axioms_reachable", toJson ((reached.toArray.filter standard.contains).qsort Name.lt |>.map Name.toString)),
    ("axioms_by_declaration", Json.mkObj rootRecords.toList),
    ("native_axioms_reachable", toJson native.size),
    ("native_axioms", toJson records),
    ("native_axioms_imported", toJson (importedNative.map Name.toString)),
    ("native_axioms_unused", toJson ((importedNative.filter (!reached.contains ·)).map Name.toString)),
    ("runtime", runtime)]
  liftIO <| IO.FS.writeFile path report.pretty

end FQCNativeAudit
