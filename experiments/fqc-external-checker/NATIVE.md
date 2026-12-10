# Photochemistry with a uniform native computation policy

This variant replaces the explicit external-fact admission interface with Lean
4.35.0's `native_decide` / `nativeEqTrue` path. The selected calculations execute outside
kernel reduction. The kernel checks their subsequent mathematical uses under
the resulting native computation axioms.

The policy trusts Lean's compiler/runtime and the registered executable coverage
implementations. It does **not** claim that the kernel checked those calculations
or that the complete executable decoders have proved correspondence.

## Reproduce

Use the exact Lean 4.35.0 toolchain, including its native compiler, on Linux/WSL2.
For a standalone installation, set
`FQC_TOOLCHAIN_DIR=/absolute/path/to/lean-4.35.0-linux`.

```bash
cd experiments/fqc-external-checker
bash scripts/setup.sh full
bash scripts/check.sh native
```

Individual resumable steps:

```bash
bash scripts/check.sh native materialize
bash scripts/check.sh native build
bash scripts/check.sh native audit
bash scripts/check.sh native negative
```

After an interrupted build, `bash scripts/check.sh native --resume` reuses the
recorded successful module prefix and continues the pipeline. Lake still checks
dependency traces for the remaining targets and the complete final target; the
final audit checks the current generated sources. Earlier measurements are
carried forward and are not fresh execution timings. Changed dependencies may
rebuild during trace validation.

The legacy experiment remains available as `bash scripts/check.sh full`. Both
routes use `integration/`; materialization selects the generated variant and
invalidates affected Lake traces. Do not run the two routes concurrently.
Generated sources and reports are ignored; native reports live in
`results/native/`. Measured results belong in `STATUS.md` after an actual run.

Native checks execute when their theorem modules compile. Valid Lake traces
can reuse compiled results. The axiom/runtime audit inspects these results and
their registered implementations; it does not independently rerun every native
calculation. Compilation measurements and audit measurements are recorded apart.

## Logical definitions and runtime implementations

| Layer | Source | Responsibility |
|---|---|---|
| Original Boolean definitions and soundness | Two generated `TopHadStage1Tab[12]Shard0NativeDefs` modules | Preserve the original checker bodies, types and soundness proofs |
| Runtime ports | Generated `FQCNative.Entry`, `Exec`, `Exec2` | Reuse the executable implementation with imports mapped to the original types |
| Native interface | `integration/FQCNative/Backend.lean` | Give the original Boolean checkers registered `implemented_by` implementations |
| Finite coverage checks | Generated six original coverage-module paths | Check each group's conjunction natively, then project results into the original soundness applications |
| Final result | Original Photochemistry module | Retain the original program and correctness/cost theorem source |

The registered project replacements are:

```text
FQCNative.stage1  → FQCNative.checkBatch
FQCNative.stage2  → FQCNative.Stage2.checkBatch
```

In logic, `stage1` is the original `evalS1Batch`, and `stage2` is the original
`evalS2Batch460`. Runtime evaluation substitutes the executable ports. This lets
the original `evalS1Batch_sound` and `evalS2Batch460_sound` consume the resulting
Boolean equalities by definitional equality. Their geometric and quantum
semantic conclusions remain ordinary Lean derivations.

The whole runtime-to-reference correspondence is trusted. Even a correct Lean
compiler cannot establish that an incorrectly supplied replacement matches its
logical definition. Existing small bridge lemmas do not establish the complete
decoder correspondence.

## Typed inputs and check organization

Each packed word tree and bit stream appears once as a private Lean definition,
with its exact original constructor term. The native check and original
soundness application reference that same typed value. Cell-list literals stay
inline, preserving the original public coverage propositions. No JSON result is
converted into an asserted coverage proposition in this route.

`scripts/native_sources.py` derives the source transformation from the pinned
upstream snapshot and existing frozen inventories. Its
`verify_payload_roundtrip(manifest, local)` function reparses the generated
private data and checks exact original source slices, complete group/batch
coverage, and the argument wiring into soundness applications. This verifies
source/input binding; it does not prove the executable algorithm correct.

Expected native calls:

| Kind | Calls | Scope |
|---|---:|---|
| Coverage | 415 | Group conjunctions containing all 1,656 Stage 1/2 certificate batches |
| Other numerical checks | 6 | Three Cauchy predicates, one borrow-wire enumeration, and the pair/ULP batches |
| Remaining closed goals | 59 | Original fixed source sites previously using the named evaluator |
| Total | **480** | Stock native computation calls |

The old route had 480 individually registered external assumptions. The native
route can still introduce one computation axiom per call. The architectural
change is a uniform computation interface and trust policy, not a numerical
reduction in assumptions. A wrapper theorem does not erase transitive axiom
dependencies. The original `top1D73_cov` proof and two small finite-case proofs
remain kernel computations.

## Evidence and limits

The checks keep the following evidence separate:

- **Source:** exact upstream pins and frozen inventories, generated-source
  identity, original final-module bytes, and complete typed input binding.
- **Compilation:** sequential integration builds, exit statuses, wall time and
  process peak RSS. A blocked or failed build is not successful verification.
- **Public types:** isolated reference/solution exports compared with each other
  and the frozen canonical elaborated types. The reference's intentional
  placeholders are not imported by the solution.
- **Axioms:** transitive dependencies of the final theorems, stock native naming
  and closed Boolean-equality shape, approved source-module ownership, and
  imported but unused native computation axioms. Naming is provenance evidence,
  not authentication by itself.
- **Runtime:** conservative traversal of logical declaration bodies and
  `implemented_by` edges, including both registered project replacements and
  pinned library replacements/`extern` declarations. This is necessary because
  ordinary axiom collection does not expose runtime substitutions.
- **Negative cases:** empty/invalid certificates and false native goals, plus
  audit rejection of foreign axioms, unregistered native modules and unregistered
  project runtime replacements.

Runtime discovery does not model all compiler transformations or recursively
inspect the foreign libraries behind `extern` symbols. Source transformation,
dependency provenance and runtime implementations remain part of the trust
story. The original upstream Comparator's three-axiom whitelist is not this
policy. No speedup, RAM reduction, or equal-trust performance comparison follows
from this reorganization alone; those require measurements with stated cache and
build conditions.
