# Proof structure and `calc`

[Study notes and findings in Chinese](REPORT.md) · [Round 1](evidence/round-1/design.json) · [Round 2](evidence/round-2/design.json) · [Round 3 protocol](evidence/round-3/protocol.md)

This December 2026 archive tracks how proof-writing instructions affect the
placement of mathematical steps in Lean. It covers **220 new final proofs**
across 32 generation contexts, eight original proofs, 470 submissions with
Lean feedback and anonymous model assessments. The study used Lean **4.36.0**.
It has no Lake target in this repository.

## Read the proofs

From `experiments/proof-structure`, run the following with Python 3.11+.
Only the standard library is needed.

```sh
python3 scripts/archive.py --html
```

Open `.cache/round-1.html`, `.cache/round-2.html` or `.cache/round-3.html` locally.
Each page includes its own data. Keep the files together for navigation between
rounds. The interface, prompts and reviewer explanations are in Chinese.
In round 3, open `#proof-5-1-13-0` for a comparison of two ways to prove the
operator norm bound. The third page also supports comparing all four conditions.

Optional Node checks exercise the rendered views with a mock DOM.

```sh
node scripts/test-round-1.cjs
node scripts/test-round-2.cjs
node scripts/test-round-3.cjs
```

## Evidence

Each `evidence/round-N/design.json` contains the question bank, task boundaries,
prompt variants, context order and comparative reviews. The `plan` and `facts`
fields in round 3 correspond to the files named in the original protocol.
The accompanying `review.md` records the historical instructions for anonymous
model readers. Paths in prompts have been generalized.

Each context file contains one row per target. For example, [k58](evidence/round-3/k58.json)
and [a93](evidence/round-3/a93.json) are the two contexts in the example above.

| Field | Interpretation |
|---|---|
| `w`, `i`, `r`, `g`, `m` | Context, target number, batch, guide and, when applicable, workflow |
| `snippet`, `sha`, `full` | Final replacement text, its SHA-256 and the SHA-256 of the full checked module |
| `attempts` | Ordered submissions and diagnostic text. An omitted trial text uses the final snippet. Failed trials and provisional skeletons are historical. |
| `decls`, `chains` | Declaration metrics in source order, followed separately by the parsed `calc` chains and their steps |
| `count`, `main`, `hb` | New private helpers, nonblank main proof lines excluding comments and signature, raw heartbeats over all final declarations |
| `pre`, `post`, `opened`, `a1`, `a2` | First and revised answers, helpers opened and independent grading of each answer |
| `locate`, `loc` | Two anonymous annotations and the agreed location of the specified mathematical step in round 3 |

The first round includes its later B″C extension. The other pages reference
the eight original proofs and twenty earlier regeneration trials by identity.
The archive omits build products, duplicated module copies, temporary reader
directories and hosted-site metadata. Generated files stay in the ignored
`.cache` directory.

## Verification scope

- **Source identity.** [Pinned upstream](https://github.com/google-deepmind/formal-papers-2026/tree/b2d9128b4da902729bf0aec3df36784667cc8305/arxiv/2602.10589)
  and [SHA-256 manifest](evidence/upstream.json) cover nine Lean modules, the
  toolchain, Lake configuration and dependency lock. Mathlib is pinned at
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Compilation.** Each final was checked separately in its original module,
  with no incremental snapshot and no diagnostics. Applying several fragments
  at once was outside the study. Each `check` field records the exit code and
  size of the diagnostic log from the historical run.
- **Interface and axioms.** The offline check compares each final signature
  against the original, including visibility. It checks the stored axiom lists
  against `propext`, `Classical.choice` and `Quot.sound`. [Probes](probes/)
  preserve the historical Lean instrumentation. The separate measurement runs
  disabled asynchronous elaboration. Heartbeats exclude imports and failed
  attempts. Model reasoning tokens were not measured.
- **Comparison.** No external proof comparator or independent kernel replay
  of the full dependency graph was run. The reader rankings are model judgments.

Running `python3 scripts/archive.py` alone checks the recorded evidence and prints
the tables. For stronger source verification, point `BASE` at a local copy of
the pinned upstream subdirectory. This verifies all original file hashes and
reconstructs every full module in memory. The optional export writes just the
selected module beneath `.cache`.

```sh
BASE=/path/to/formal-papers-2026/arxiv/2602.10589
python3 scripts/archive.py --upstream "$BASE" --module a93 5
```

To elaborate that module again, provide Lean 4.36.0 on `PATH` and absolute
`LEAN_PATH` entries for the precompiled imports from the locked environment.
Append `--recheck` to the export command. The script reads the Lean options
from TOML and invokes `lean` directly. It neither installs packages nor executes
upstream project scripts. The optional recheck does not repeat measurements,
generation or reader assessments.

## Attribution

The original formalization is from Google DeepMind's
[formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026)
under [Apache 2.0](UPSTREAM-LICENSE). These experimental versions modify
proofs and add private lemmas. The formalization adapts
[Block encoding of sparse matrices with a periodic diagonal structure](https://arxiv.org/abs/2602.10589v1),
© 2026 Alessandro Andrea Zecchi, Claudio Sanavio, Luca Cappelli, Simona Perotto,
Alessandro Roggero and Sauro Succi. The paper is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), provided without
warranties. No endorsement is implied. The original attribution is retained
in the `attr` field of each design file and in the viewers' Lean downloads.
