# Quantum library reuse

Each study compares Lean proofs of a common mathematical statement. The reports
distinguish mathematical arguments, library interface work, and proof engineering.
The counts describe specific implementations and depend on how each proof is written.

| Study | Target | Libraries | Recorded evidence |
|---|---|---|---|
| [Layden 2022](Layden2022/README.md) | [First-order Trotter error, Eqs. (12)–(14)](Layden2022/stock/LaydenSpec.lean) | [Qatlib](Layden2022/stock/QProof.lean) and [FQFP](Layden2022/stock/FProof.lean) | [Report](Layden2022/RESULTS.md) · [Line classifications](Layden2022/evidence/proof-lines.csv) · [Direct replay](Layden2022/direct/README.md) |

For Layden 2022, both proofs were checked on Lean and Mathlib 4.37.0.
The study documents the Qatlib compatibility patch and distinguishes this run
from the untested original toolchain configurations. There is no shared Lake
project in this directory.
