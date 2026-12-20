# Brief: build the paper from the openai/math Lean "bones"

You are one of two scouts working on the newest openai/math release (the repository
`github.com/openai/math`, checkout at commit `25d68c0`, 20 Dec 2026). Your job is to **build a
paper** — a self-contained exposition, with exact statements and a proof architecture — out of the
"bones that work" in the Lean formalization: the definitions, theorem statements, and proof files
that actually exist in the checkout. You are not proving anything new and you must not edit any repo
file; write everything in your own directory under `.ultramath/`.

## Where things are

Sparse checkout (read-only for you):
`/workspace/nucleus/work/projects/p-870b05c7d9a34cc6a7491c6863177ba6/repo/.ultramath/openai-math/lean`

- `docs/386.md` — scope of the Birch–Swinnerton-Dyer / Tate–Shafarevich family (Dec 19, 2026).
- `docs/385.md` — scope of the Beal / powerful-progressions family (Dec 14, 2026).
- `ComparatorChallenges/*.lean` — the comparator statements (short, `sorry`-bodied): the
  "bones" in statement form. E.g. `BSD.lean`, `ShaFiniteness.lean`, `ShaAV.lean`,
  `FunctionFieldBSD.lean`, `TateDivisorsSurface.lean`; `Beal.lean`, `FermatLastTheorem.lean`.
- `OAI/NumberTheory/BSD/**` (family 386) and `OAI/NumberTheory/Beal/**` (family 385) — the proof
  files. These are the "bones that work".
- `OAI/AlgebraicGeometry/FunctionFieldBSD/**` (not in the sparse checkout unless fetched;
  `git -C .../openai-math sparse-checkout add lean/OAI/AlgebraicGeometry/FunctionFieldBSD` if you
  need it and disk allows — check `df -h` first; keep under ~300 MB).
- `OAI.lean`, `lakefile.lean`, `lean-toolchain` (`leanprover/lean4:v4.34.1`) at `lean/` top level.

The machine's Lean is 4.35.0 (Mathlib 4.35.0 at /opt/mathlib) and the openai/math repo is pinned at
4.34.1 with 50k+ files — do NOT try to `lake build` the whole repository (no time, no disk, no
prebuilt cache). Reading files, grepping, counting, and small isolated checks are the tools.

## Rules

* **Read only.** Do not modify the checkout or `$REPO`. Write only in your own working directory
  (`.ultramath/<swarm>/<you>/`). Do not run `git checkout`/`clean` in the checkout.
* **Check before claiming.** Quote exact file paths and line numbers. If you quote a theorem, quote
  its statement exactly. If you claim a file has no `sorry`, grep it and say so.
* **No fabrication.** If something is not there, say so. A clean negative is a result.
* **Be concrete**: every finding has a path (file:line) and, where relevant, the Lean declaration
  name.

## Deliverable: `paper.md` in your working directory

A document a mathematician can read without opening the Lean, built strictly from the bones:

1. **The result** — the main theorem statement(s) as the comparator file states them (quote the
   Lean exactly, and translate to English).
2. **The architecture** — the module dependency skeleton: which top-level files exist, what each
   contributes, the dependency chain from definitions to the main theorem. Say how many `.lean`
   files are in the tree and name the 10–15 load-bearing ones.
3. **The proof spine** — the 10–20 key lemmas/definitions in order, each with its exact Lean
   statement (or a faithful paraphrase plus file:line), and one line on its role.
4. **What is assumed** — axioms, `sorry`, `native_decide`, `admit`, external inputs, `formalization.yaml`
   entries. Grep for them and report counts and locations.
5. **What is not formalized / caveats** — from `docs/386.md` or `docs/385.md` and from what you see
   in the code.
6. **Your assessment** — does the comparator statement look like the theorem the paper claims? What
   are the weakest points of the formalization as a reader would see them?

Also save a short `report.md` (≤ 30 lines) summarising the top findings and pointing to `paper.md`.
