"""Source-preserving native-evaluation variant of the full Photochemistry closure.

The reference Boolean checkers and their original soundness proofs stay in the
logical environment. Coverage payloads are accepted by native computation of
wrappers whose registered runtime implementations are explicitly trusted.
No external coverage proposition is asserted by this renderer.
"""
from __future__ import annotations

import re

import full
import full_cauchy
import full_family
import full_midtap
import full_oracle
import source


STAGE_MODULES = {
    1: source.MODULE + "TopHadStage1Tab1Shard0",
    2: source.MODULE + "TopHadStage1Tab2Shard0",
}
DEFINITIONS = {stage: name + "NativeDefs" for stage, name in STAGE_MODULES.items()}


def add_imports(text: str, modules: list[str]) -> str:
    """Insert imports in the module header, before its public section."""
    section = text.index("@[expose] public section")
    header_imports = list(re.finditer(
        r"^(?:public )?(?:meta )?import (?:all )?[\w.]+\n", text[:section], re.M))
    if not header_imports:
        raise ValueError("Missing module imports in native source")
    # Some source partitions put `open` commands before their public section.
    # Imports must precede those commands as well, not merely the section.
    point = header_imports[-1].end()
    existing = set(re.findall(r"^(?:public )?(?:meta )?import (?:all )?([\w.]+)", text, re.M))
    header = "".join(f"public import {name}\n" for name in modules if name not in existing)
    # A native_decide thunk needs interpreter IR, not only ordinary signatures.
    parents = re.findall(r"^(?:public )?import (?:all )?([\w.]+)", text[:point], re.M)
    parents += [name for name in modules if name not in existing]
    meta = set(re.findall(r"^(?:public )?meta import (?:all )?([\w.]+)", text, re.M))
    header += "".join(f"meta import {name}\n" for name in dict.fromkeys(parents)
                      if name not in meta)
    return text[:point] + header + "\n" + text[point:]


def definitions(local: dict[str, bytes]) -> dict[str, bytes]:
    result = {}
    for stage, module in STAGE_MODULES.items():
        text = local[module].decode()
        start = next(full.declarations(text, stage))[0]
        prefix = text[:start]
        if stage == 1:
            prefix = prefix.replace(STAGE_MODULES[2], DEFINITIONS[2])
        result[DEFINITIONS[stage]] = (
            prefix + f"\nend {source.NS}\n\nend\n").encode()
    return result


def _conjunction(terms: list[str]) -> str:
    result = terms[-1]
    for term in reversed(terms[:-1]):
        result = f"({term} && {result})"
    return result


def _projection(name: str, index: int, count: int) -> str:
    result = name
    for _ in range(index):
        result = f"(Bool.and_eq_true_iff.mp {result}).2"
    if index < count - 1:
        result = f"(Bool.and_eq_true_iff.mp {result}).1"
    return result


def coverage_group(declaration: str, stage: int, name: str) -> str:
    """Retain original soundness applications and replace only closed computation."""
    checker = "evalS1Batch_sound" if stage == 1 else "evalS2Batch460_sound"
    _, batches = full.extract_group(declaration, stage, 0)
    # Share the large data between native check and soundness application. These
    # private definitions contain the exact original constructor terms once;
    # CellList literals stay inline so public coverage types need no new aliases.
    data, checks = [], []
    for index, batch in enumerate(batches):
        cells, words, stream = batch["_terms"]
        words_name, stream_name = f"{name}_words{index}", f"{name}_stream{index}"
        data.append(f"private def {words_name} : BTree Nat := {words}\n\n")
        data.append(f"private def {stream_name} : BitChain := {stream}\n\n")
        checks.append(f"(FQCNative.stage{stage} {cells} {words_name} {stream_name})")
    native_name = name + "_native"
    prefix = ("/-- Native execution of the finite checks; original soundness is reused below. -/\n"
              + "".join(data) +
              f"private theorem {native_name} : {_conjunction(checks)} = true := by\n"
              "  native_decide\n\n")
    edits = []
    for index, match in enumerate(re.finditer(checker, declaration)):
        parser = source.Parser(declaration[match.end():])
        for argument in range(3):
            start = parser.pos
            parser.term()
            if argument:
                # Retain the argument's original leading whitespace.
                whitespace = len(parser.text[start:parser.pos]) - len(parser.text[start:parser.pos].lstrip())
                replacement = f"{name}_words{index}" if argument == 1 else f"{name}_stream{index}"
                edits.append((match.end() + start + whitespace,
                              match.end() + parser.pos, replacement))
        proof = re.match(r"\s*(\(by\s+decide\s+\+kernel\s*\))", parser.text[parser.pos:])
        if proof is None:
            raise ValueError("Unexpected coverage computation proof")
        start = match.end() + parser.pos + proof.start(1)
        stop = match.end() + parser.pos + proof.end(1)
        edits.append((start, stop, f"({_projection(native_name, index, len(batches))})"))
    if len(edits) != 3 * len(batches):
        raise ValueError("Coverage proof replacement lost a batch")
    for start, stop, replacement in sorted(edits, reverse=True):
        declaration = declaration[:start] + replacement + declaration[stop:]
    return prefix + declaration


def coverage_sources(local: dict[str, bytes]) -> dict[str, bytes]:
    result = definitions(local)
    for stem, stage in full.FAMILIES.items():
        module = source.MODULE + stem
        original = local[module].decode()
        text = original
        declarations = list(full.declarations(original, stage))
        for start, stop, name, declaration in reversed(declarations):
            text = text[:start] + coverage_group(declaration, stage, name) + text[stop:]
        if module == STAGE_MODULES[stage]:
            # The definitions moved without changing their bodies or visibility.
            # Keep only the original header/scope/options and the theorem suffix.
            first_doc = original.index("/--")
            transformed_first = text.index("/-- Native execution of the finite checks;")
            text = original[:first_doc] + text[transformed_first:]
            if stage == 1:
                # Stage 1 needs Stage 2's decoder definitions, not its coverage
                # proofs. The final bridge imports all Stage 2 coverage shards
                # independently, so retain that target closure without forcing
                # a Stage 1 build to elaborate the Stage 2 certificates first.
                text = text.replace(STAGE_MODULES[2], DEFINITIONS[2])
        text = add_imports(text, ["FQCNative.Backend", DEFINITIONS[stage]])
        result[module] = text.encode()
    return result


def verify_payload_roundtrip(manifest: dict, local: dict[str, bytes]) -> dict:
    """Reparse shared data and bind all generated coverage arguments to upstream.

    This checks source identity and input wiring, not the correctness of the
    trusted runtime implementation. It deliberately consumes the exact same
    pinned constructor grammar as the independent baseline inventory.
    """
    groups, batches, literals = 0, 0, 0
    by_group = {(g["module"], g["name"]): g for g in manifest["groups"]}
    for stem, stage in full.FAMILIES.items():
        module = source.MODULE + stem
        text = local[module].decode()
        checker = "evalS1Batch_sound" if stage == 1 else "evalS2Batch460_sound"
        for _, _, name, declaration in full.declarations(text, stage):
            _, original_batches = full.extract_group(declaration, stage, 0)
            generated = coverage_group(declaration, stage, name)
            group = by_group[(module, name)]
            if len(original_batches) != len(group["batches"]):
                raise ValueError("Native group-to-inventory batch count changed")
            calls = list(re.finditer(checker, generated))
            if len(calls) != len(original_batches):
                raise ValueError("Original coverage soundness applications changed")
            for index, batch in enumerate(original_batches):
                for suffix, ty, original in [
                    ("words", "BTree Nat", batch["_terms"][1]),
                    ("stream", "BitChain", batch["_terms"][2]),
                ]:
                    header = f"private def {name}_{suffix}{index} : {ty} := "
                    if generated.count(header) != 1:
                        raise ValueError("Native packed input missing or duplicated")
                    start = generated.index(header) + len(header)
                    parser = source.Parser(generated[start:])
                    parser.term()
                    if parser.text[:parser.pos] != original:
                        raise ValueError(f"Packed input changed: {module}.{name}.{suffix}{index}")
                    if not parser.text[parser.pos:].startswith("\n\n"):
                        raise ValueError("Unexpected packed input suffix")
                call = source.Parser(generated[calls[index].end():])
                start = call.pos
                call.term()
                if call.text[start:call.pos].strip() != batch["_terms"][0]:
                    raise ValueError("Native soundness application changed its cells")
                wiring = re.match(r"\s+(\w+)\s+(\w+)\s", call.text[call.pos:])
                if wiring is None or wiring.groups() != (
                    f"{name}_words{index}", f"{name}_stream{index}"
                ):
                    raise ValueError("Native soundness application uses wrong packed input")
                batches += 1
            if generated.count("0x") != declaration.count("0x"):
                raise ValueError("Native coverage duplicated or lost hexadecimal literals")
            literals += declaration.count("0x")
            groups += 1
    if groups != len(manifest["groups"]) or batches != len(manifest["batches"]):
        raise ValueError("Native coverage payload inventory incomplete")
    return {
        "status": "passed", "groups": groups, "batches": batches,
        "hexadecimal_literals_preserved_once": literals,
        "word_stream_constructor_terms": "exact original source slices",
        "coverage_soundness_applications": "same original names, count, cells and packed-input wiring",
    }


def _native_scalar_axioms(text: str, names: set[str]) -> tuple[str, int]:
    """Only the six registered Boolean predicates can change from axiom to proof."""
    replaced = 0
    pattern = re.compile(r"^axiom (\w+) : (.*?)(?=\n(?:axiom |end External))", re.M | re.S)
    def replace(match):
        nonlocal replaced
        if match.group(1) not in names:
            return match.group(0)
        replaced += 1
        return f"theorem {match.group(1)} : {match.group(2)} := by native_decide"
    return pattern.sub(replace, text), replaced


def render(manifest: dict, local: dict[str, bytes]) -> dict[str, bytes]:
    """Return exact generated modules; materialization and auditing belong to caller."""
    rendered = full.rendered_sources(manifest, local)
    rendered.update(coverage_sources(local))
    scalar_names = {f["name"] for f in full_cauchy.facts()}
    scalar_names.add(full_midtap.fact()["name"])
    scalar_names |= {s["axiom_name"] for s in full_family.specifications().values()}
    scalar_count, oracle_count = 0, 0
    for module, raw in list(rendered.items()):
        text = raw.decode()
        text, count = _native_scalar_axioms(text, scalar_names)
        scalar_count += count
        # Mask comments/strings so examples and provenance text cannot be changed.
        code = full_oracle.code_only(text)
        sites = list(re.finditer(r"\bfqc_checked\s+FQCOracle\.Checked\.\w+", code))
        oracle_count += len(sites)
        for match in reversed(sites):
            text = text[:match.start()] + "native_decide" + text[match.end():]
        # A source partition with no selected goal can still inherit the old
        # module's admission import. Strip it from every partition, not only
        # those whose tactic calls were replaced above.
        text = re.sub(r"^(?:public )?(?:meta )?import FQCOracle\.(?:Tactic|Policy)\n",
                      "", text, flags=re.M)
        if count or sites:
            text = add_imports(text, [])
        rendered[module] = text.encode()
    if scalar_count != 6 or oracle_count != 59:
        raise ValueError(f"Native site inventory mismatch: {scalar_count} scalar, {oracle_count} oracle")
    # The old named-axiom admission policy is absent from the native import closure.
    rendered.pop("FQCOracle.Policy", None)
    return rendered
