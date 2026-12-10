"""Uniform native evaluation of the pinned full Photochemistry construction.

The legacy explicit-certificate route remains reproducible via `check.sh full`.
This route uses the same integration workspace; materialization switches the
generated sources and invalidates only affected Lake traces.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

import full
import full_setup
import native_sources
import run as base
import source

RESULTS = source.ROOT / "results/native"
RUNTIME = source.ROOT / "integration/FQCNative"
S1 = source.MODULE + "TopHadStage1Tab1Shard0NativeDefs"
S2 = source.MODULE + "TopHadStage1Tab2Shard0NativeDefs"


def runtime_sources():
    import re
    mapping = {
        "FQCExternal.Vendor.Stream": source.MODULE + "TopHadCbvStreamCore",
        "FQCExternal.Vendor.Stage1": S1,
    }
    result = {}
    for stem in ["Entry", "Exec", "Exec2"]:
        raw = (source.ROOT / "FQCExternal" / (stem + ".lean")).read_text()
        for old, new in mapping.items():
            raw = raw.replace(old, new)
        raw = raw.replace("FQCExternal", "FQCNative")
        raw = re.sub(r"^import ", "public import ", raw, flags=re.M)
        end_import = list(re.finditer(r"^public import [\w.]+\n", raw, re.M))[-1].end()
        raw = "module\n" + raw[:end_import] + "\n@[expose] public section\n" + raw[end_import:]
        result["FQCNative." + stem] = raw.encode()
    return result


def sources():
    manifest, local = full.locked()
    rendered = native_sources.render(manifest, local)
    rendered.update(runtime_sources())
    for name in ["Backend", "Audit"]:
        path = RUNTIME / (name + ".lean")
        if path.exists():
            rendered["FQCNative." + name] = path.read_bytes()
    return manifest, local, rendered


def source_report(manifest, local, rendered):
    # No direct numerical axioms or custom admission tactics in this route.
    from full_oracle import code_only
    import re
    native_modules, native_calls = [], 0
    for module, raw in rendered.items():
        code = code_only(raw.decode())
        if re.search(r"\baxiom\s|\bfqc_checked\s", code):
            raise ValueError(f"Direct numerical assumption/admission remains: {module}")
        if re.search(r"\bimport FQCOracle\.", code):
            raise ValueError(f"Legacy admission import remains: {module}")
        if re.search(r"^(?:public )?(?:meta )?import[ \t]+all[ \t]*$", code, re.M):
            raise ValueError(f"Malformed import modifier in native source: {module}")
        if re.search(r"\bnative_decide\b", code):
            native_modules.append(module)
            native_calls += len(re.findall(r"\bnative_decide\b", code))
    expected = len(manifest["groups"]) + 6 + 59
    if native_calls != expected:
        raise ValueError(f"Native evaluation site inventory mismatch: {native_calls} != {expected}")
    target_raw = local[full.TARGET]
    if rendered[full.TARGET] != target_raw:
        raise ValueError("Final program and theorem source changed")
    return {
        "upstream": source.COMMIT,
        "policy": "Lean nativeEqTrue; compiler/runtime and registered implemented_by replacements trusted",
        "runtime_replacements": {
            "FQCNative.stage1": "FQCNative.checkBatch",
            "FQCNative.stage2": "FQCNative.Stage2.checkBatch"},
        "whole_runtime_correspondence": "trusted, not proved",
        "coverage_groups": len(manifest["groups"]),
        "coverage_batches": len(manifest["batches"]),
        "expected_native_calls": expected,
        "native_modules": sorted(native_modules),
        "sources": {n: source.sha(b) for n, b in sorted(rendered.items())},
        "original_modules": len(local),
        "byte_identical_original_modules": sum(rendered.get(n) == b for n, b in local.items()),
        "final_source": "byte-identical to pinned upstream",
    }


def materialize():
    manifest, local, rendered = sources()
    report = source_report(manifest, local, rendered)
    roundtrip = native_sources.verify_payload_roundtrip(manifest, local)
    for module, raw in rendered.items():
        path = full.INTEGRATION / (module.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        if not path.exists() or path.read_bytes() != raw:
            path.write_bytes(raw)
    RESULTS.mkdir(parents=True, exist_ok=True)
    (RESULTS / "sources.json").write_text(json.dumps(report, indent=2) + "\n")
    (RESULTS / "source-roundtrip.json").write_text(json.dumps(roundtrip, indent=2) + "\n")
    print(f"Native source policy: {len(rendered)} modules; {report['coverage_batches']} coverage inputs; no direct numerical axioms", flush=True)
    return manifest, local, rendered, report


def invoke(args, label):
    RESULTS.mkdir(parents=True, exist_ok=True)
    log_path = RESULTS / (label + ".log")
    start = time.monotonic()
    with log_path.open("w") as log:
        proc = subprocess.Popen(args, cwd=full.INTEGRATION, stdout=log,
            stderr=subprocess.STDOUT, env={**os.environ, "LEAN_NUM_THREADS": "1"})
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
    record = {"command": args, "exit_code": proc.returncode,
        "wall_seconds": time.monotonic() - start, "maxrss_kib": usage.ru_maxrss}
    print(f"{label}: exit={proc.returncode}, {record['wall_seconds']:.2f}s, {usage.ru_maxrss} KiB", flush=True)
    if proc.returncode:
        raise RuntimeError(f"{label} failed:\n{log_path.read_text()[-6500:]}")
    return record, log_path.read_text()


def build(target=None, resume=False):
    manifest, local, rendered, report = materialize()
    full_setup.setup(verify_only=True)
    ordered, visited = [], set()
    def visit(module):
        if module not in rendered or module in visited:
            return
        visited.add(module)
        for parent in full.imports(rendered[module].decode()):
            visit(parent)
        ordered.append(module)
    visit(target or full.TARGET)
    path = RESULTS / "build.json"
    previous = json.loads(path.read_text()) if resume and path.exists() else {}
    completed = []
    if previous.get("target") == (target or full.TARGET):
        for module, record in zip(ordered, previous.get("modules", [])):
            if record["module"] != module or record["exit_code"] != 0:
                break
            completed.append(record)
    status = {"status": "building", "target": target or full.TARGET,
        "modules": completed, "resumed_modules": len(completed)}
    if completed:
        print(f"Resuming after {len(completed)} successful module checks; dependency traces remain validated by Lake", flush=True)
    for index, module in enumerate(ordered[len(completed):], start=len(completed)):
        print(f"[{index+1}/{len(ordered)}] {module}", flush=True)
        path.write_text(json.dumps(status, indent=2) + "\n")
        result, _ = invoke(["lake", "build", "+"+module+":olean"], "build-"+module)
        status["modules"].append({"module": module, **result})
    # Even an entirely reused prefix must validate the current full target's
    # dependency traces. Previous success records are not proof attestations.
    if completed:
        result, _ = invoke(["lake", "build", "+"+(target or full.TARGET)+":olean"], "resume-target-traces")
        status["resume_target_trace_check"] = result
    status["status"] = "built"
    path.write_text(json.dumps(status, indent=2) + "\n")


def audit():
    manifest, local, rendered = sources()
    report = source_report(manifest, local, rendered)
    if json.loads((RESULTS / "sources.json").read_text()) != report:
        raise ValueError("Native source identity report stale")
    for module, raw in rendered.items():
        if (full.INTEGRATION / (module.replace(".", "/") + ".lean")).read_bytes() != raw:
            raise ValueError(f"Native materialization mismatch: {module}")
    build_status = json.loads((RESULTS / "build.json").read_text())
    if build_status["status"] != "built" or build_status["target"] != full.TARGET:
        raise ValueError("Complete native target not built")
    spec = "QuantumComputationSpecs.Algorithms.Photochemistry"
    spec_path = spec.replace(".", "/") + ".lean"
    raw = full.upstream(spec_path)
    lock = json.loads((source.ROOT / "provenance/photochemistry-spec.json").read_text())
    if lock["sha256"] != source.sha(raw):
        raise ValueError("Reference spec identity mismatch")
    (full.INTEGRATION / spec_path).write_bytes(raw)
    # Refresh the complete target's Lake traces as well: matching generated
    # source bytes alone must not allow importing stale compiled artifacts.
    invoke(["lake", "build", "+"+full.TARGET+":olean", "+Audit.Export:olean",
        "+FQCNative.Audit:olean", "+"+spec+":olean"], "audit-deps")
    for label, module in [("reference", spec), ("solution", full.TARGET)]:
        output = RESULTS / ("types-"+label+".json")
        text = f"import {module}\nimport Audit.Export\n"
        if label == "solution":
            text += "import FQCNative.Audit\nset_option maxHeartbeats 0\nset_option maxRecDepth 10000\n"
            roots = "#[" + ", ".join("`"+n for n in manifest["final_theorems"]) + "]"
            modules = "#[" + ", ".join("`"+n for n in report["native_modules"]) + "]"
            text += f"run_cmd FQCNativeAudit.exportReport {json.dumps(str(RESULTS / 'axioms.json'))} {roots} {modules}\n"
            text += "#print axioms FQCNative.stage1_sound\n#print axioms FQCNative.stage2_sound\n"
        text += f"run_cmd FQCAudit.exportTypes {json.dumps(str(output))}\n"
        path = full.CACHE / ("NativeTypes" + label.title() + ".lean")
        path.write_text(text)
        _, output_text = invoke(["lake", "env", "lean", "-M4800", "-j1", str(path)], "audit-"+label)
        if label == "solution":
            for name in ["FQCNative.stage1_sound", "FQCNative.stage2_sound"]:
                if not base.axiom_list(output_text, name) <= base.STANDARD:
                    raise ValueError(f"Generic checker soundness depends on native assumptions: {name}")
    reference = json.loads((RESULTS / "types-reference.json").read_text())
    solution = json.loads((RESULTS / "types-solution.json").read_text())
    frozen = json.loads((source.ROOT / "provenance/photochemistry-types.json").read_text())
    if not reference == solution == frozen:
        raise ValueError("Public elaborated type identity failed")
    axioms = json.loads((RESULTS / "axioms.json").read_text())
    if (axioms["native_axioms_reachable"] != report["expected_native_calls"] or
            axioms["native_axioms_unused"]):
        raise ValueError("Native computation registry has missing, extra or unused entries")
    (RESULTS / "audit.json").write_text(json.dumps({"status": "passed", **report,
        "public_types": "reference = native solution = frozen canonical elaborated types"}, indent=2)+"\n")
    print("PASS: original public types, native axiom registry and runtime policy", flush=True)


def negative_tests():
    """Exercise the actual wrapper and audit rejection paths in isolated processes."""
    invoke(["lake", "build", "+FQCNative.Audit:olean"], "negative-deps")
    header = ("import FQCNative.Backend\nimport FQCNative.Audit\n"
        "open QuantumComputation.Specs.PhotochemistrySolution.TopHad.Synth\n"
        "set_option maxHeartbeats 0\n")
    path = full.CACHE / "NativeNegative.lean"
    # The trusted runtime and the unchanged logical reference both reject these
    # empty-dictionary certificates; no large successful kernel replay is needed.
    path.write_text(header + "\n".join(
        f"example : {fn} (cl1 1 0 0) e0 (bc1 1) = false := by {method}"
        for fn, method in [("FQCNative.stage1", "native_decide"),
            ("FQCNative.stage2", "native_decide"),
            ("evalS1Batch", "decide +kernel"),
            ("evalS2Batch460", "decide +kernel")]) + "\n")
    good, _ = invoke(["lake", "env", "lean", "-M4800", "-j1", str(path)], "negative-empty-dictionary")
    cases = {
        "foreign-axiom": ("axiom foreign : True\ntheorem extra : True := foreign\n",
            "#[`extra] #[]", "Unexpected reachable axiom"),
        "rogue-replacement": ("def fast (_ : Nat) : Bool := true\n"
            "@[implemented_by fast] def rogue (_ : Nat) : Bool := false\n"
            "theorem bad : rogue 0 = true := by native_decide\n",
            "#[`bad] #[`_stdin]", "Unregistered runtime replacement"),
        "unregistered-module": ("theorem bad : (1 : Nat) = 1 := by native_decide\n",
            "#[`bad] #[]", "unregistered module"),
        "false-check": ("example : FQCNative.stage1 (cl1 1 0 0) e0 (bc1 1) = true := by native_decide\n",
            None, "false"),
    }
    records = {"empty_dictionary_reference_and_runtime": good}
    for label, (body, call, message) in cases.items():
        target = full.CACHE / ("NativeReject_"+label.replace("-", "_")+".lean")
        if call:
            body += f'run_cmd FQCNativeAudit.exportReport "/tmp/fqc-native-rejected.json" {call}\n'
        target.write_text(header+body)
        start = time.monotonic()
        result = subprocess.run(["lake", "env", "lean", "-M4800", "-j1", str(target)],
            cwd=full.INTEGRATION, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (RESULTS / ("reject-"+label+".log")).write_text(result.stdout)
        if result.returncode == 0 or message not in result.stdout:
            raise ValueError(f"Negative test {label} failed for an unexpected reason: {result.stdout[-1500:]}")
        records[label] = {"status": "rejected", "wall_seconds": time.monotonic()-start}
    (RESULTS / "negatives.json").write_text(json.dumps(records, indent=2)+"\n")
    print("PASS: malformed inputs, false native goal, foreign axiom and unregistered runtime replacement rejected", flush=True)


def smoke():
    """Prove the first real source group of each stage through the native interface."""
    manifest = json.loads((source.ROOT / "provenance/photochemistry.json").read_text())
    records = {}
    for stage, module in native_sources.STAGE_MODULES.items():
        raw = full.upstream(module.replace(".", "/") + ".lean")
        if source.sha(raw) != manifest["sources"][module]["sha256"]:
            raise ValueError("Smoke input source identity mismatch")
        _, _, name, declaration = next(full.declarations(raw.decode(), stage))
        text = (f"import FQCNative.Backend\nopen {source.NS}\nnamespace {source.NS}\n"
            "set_option maxHeartbeats 0\nset_option maxRecDepth 10000\n" +
            native_sources.coverage_group(declaration, stage, name) +
            f"\n#print axioms {name}\nend {source.NS}\n")
        path = full.CACHE / f"NativeSmoke{stage}.lean"
        path.write_text(text)
        record, out = invoke(["lake", "env", "lean", "-M2500", "-j1", str(path)], f"smoke{stage}")
        axes = base.axiom_list(out, source.NS+"."+name)
        external = axes - base.STANDARD
        if len(external) != 1 or not all("_native.native_decide.ax" in ax for ax in external):
            raise ValueError("Smoke theorem did not use exactly one standard native evaluation")
        records[str(stage)] = {**record, "source": module, "theorem": name,
            "axioms": sorted(axes), "native_calls": 1}
    (RESULTS / "smoke.json").write_text(json.dumps(records, indent=2)+"\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", default="all", choices=["materialize", "build", "audit", "negative", "smoke", "all"])
    parser.add_argument("--target")
    parser.add_argument("--resume", action="store_true",
        help="reuse recorded successful prefix; Lake still validates current dependency traces")
    args = parser.parse_args()
    base.toolchain()
    RESULTS.mkdir(parents=True, exist_ok=True)
    full.CACHE.mkdir(parents=True, exist_ok=True)
    if args.mode == "materialize": materialize()
    elif args.mode == "build": build(args.target, args.resume)
    elif args.mode == "audit": audit()
    elif args.mode == "negative": negative_tests()
    elif args.mode == "smoke": smoke()
    else:
        started = time.monotonic()
        status_path = RESULTS / "all-status.json"
        status_path.write_text(json.dumps({"status": "running"})+"\n")
        build(resume=args.resume)
        audit()
        negative_tests()
        status_path.write_text(json.dumps({"status": "passed",
            "wall_seconds": time.monotonic()-started,
            "policy": "nativeEqTrue with registered runtime implementations"}, indent=2)+"\n")
        (RESULTS / "failure.json").unlink(missing_ok=True)


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        RESULTS.mkdir(parents=True, exist_ok=True)
        (RESULTS / "failure.json").write_text(json.dumps({"status": "failed", "error": str(error)})+"\n")
        raise
