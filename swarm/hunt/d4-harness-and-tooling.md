# Hunt d4 — other projects' harnesses, process, tooling, and Coxeter notes

## Scope and evidence conventions

`$R` is `/workspace/nucleus/work/projects/p-870b05c7d9a34cc6a7491c6863177ba6/repo`.
The other roots used below are:

* `$YM`: `/workspace/nucleus/work/projects/p-25520b736a92449c940413b9fcf5e0fc/repo`
* `$CORPUS`: `/workspace/nucleus/work/projects/p-1a2a89cbacc54db8957f2340adeb1234/repo`
* `$LLL`: `/workspace/nucleus/work/projects/p-53201fa78a4546d781a31ed3f7a486be/repo/.scratch/delivery-base`
* `$ATLAS`: `/workspace/nucleus/work/projects/p-804007b577d9454b89e9e8f5f17e112e/repo`
* `$ELEMENT`: `/workspace/nucleus/work/projects/p-6a02f755ee2144a38d350b8fb1431f6f/repo`

I distinguish **ran here** from **read in another project's record**. Every local Lean run was with
`Lean 4.35.0` (`lean --version`), while `$R` pins `4.33.0`; none is a pin-exact reproduction.
I did not modify any external source. A Python import accidentally created one `__pycache__` file
under `$R/scripts`; I removed it and immediately confirmed `git status --short` was empty. An
independently created untracked `swarm/hunt/` appeared later and was left untouched.

## Top findings, ranked

### 1. `--partial` accepts a submission proving zero targets — fix before adding more manifest rows

**What/where.** `$R/scripts/gate.py:294` sets
`parity_ok = not changed and (args.partial or not missing)`, so `--partial` also allows *all* targets
to be missing. `$R/scripts/verify.py:173-181` uses that mode for every `gate` manifest row, while the
manifest's `claim` column is only free text.

**Ran here.** I submitted an import-only file, [`EmptySubmission.lean`](EmptySubmission.lean), with
isolated work/report paths. The unchanged gate exited 0 and printed `PASS` and
`targets covered: 0/25`. [`empty-gate-report.json`](empty-gate-report.json) records
`statement_parity.ok = true`, `covered = 0`, and `axioms.audited = {}`.

**Copy/adapt.** Require positive coverage even in `--partial`, then add an explicit comma-separated
`targets` column to `swarm/submissions/MANIFEST.tsv`. After each gate run, compare the report's
covered-name set to that column, not merely to a positive count. Record `covered_names` in the gate
JSON. The SU(3) project's `complete_files` mechanism (#3) is the relevant pattern: evidence must be
complete for a declared set, rather than inferred from prose.

### 2. Eighteen public lemmas are outside the library axiom inventory

**What/where.** `$R/scripts/verify.py:47-49` recognises `theorem`, not `lemma`. Applying its real
extractor and a `theorem|lemma` variant to the three configured modules gave 69 current names versus
87 with public lemmas, all 18 omissions being in `RankTwoClassification.lean`. Examples include
`step_sq_char`, `tits_posDef_imp_le_three`, `tits_semidef_imp_le_four`, `titsForm_shift`, and
`iter_five`; [`AuditPublicLemmas.lean`](AuditPublicLemmas.lean) names all 18.
`$ELEMENT/results/referee-repairs.md` §1 documents the identical bug (23 missed lemmas) and its
one-regex repair. `$ELEMENT/results/ej-audit/AUDIT.md` also demonstrates that a same-count rename
passes a count-only guard.

**Ran here.** I rebuilt the three rank-two modules in a private directory and ran `#print axioms` on
all 18 omitted names. [`audit-public-lemmas.out`](audit-public-lemmas.out) has 18 successful reports;
every one is within `{propext, Classical.choice, Quot.sound}`. A separate same-count rename mutation
preserved the current extractor's count of 22 in `RankTwoCertificate` while replacing `U2_period`.
This is a coverage gap, **not** an allegation that those 18 proofs are unsound.

**Copy/adapt.** Change the inventory regex to `(?:theorem|lemma)`, update the expected registry, and
use an exact expected-name set (or #3's frozen-name map), not just `expected_theorems = 69`.
Private helper axioms remain covered transitively through public consumers.

### 3. Port SU(3)'s whole-library statement freeze and fast `--gate-only` pass

**What/where.** `$YM/scripts/verify.py:136-195` plus `$YM/scripts/frozen_statements.json` implements
what `$R` currently lacks after acceptance: a per-file/per-declaration frozen statement map,
`complete_files` requiring every theorem/lemma in a listed file to be frozen, banned-token checks on
all top-level Lean sources, and `--freeze` / `--gate-only` maintenance modes. A new unlisted helper in
a `complete_files` file fails rather than bypassing parity. `$YM/research/spectrum_dictionary_2026_11_10/dictionary.md`
records the motivating failed control: editing an initially unfrozen `slope_far_le_near` passed;
`complete_files` was the repair, with weakened/new/clean cases tested.

**Ran here.** In `$YM`, `python3 scripts/verify.py --gate-only` exited 0:
`no banned tokens, 1201 frozen statements match`. The JSON has 44 file entries and 1201 statements.

**Copy/adapt.** Freeze `$R`'s built proof modules, not only candidate submissions, and run the
no-Lean `--gate-only` check before the expensive build. This simultaneously detects statement drift
and same-count renames. The parser is still textual (first `:=`, whitespace normalisation), exactly
like `$R`'s current gate; it is an incremental lock, not an elaborated-expression fingerprint.

### 4. A general Schur-inertia proof is directly reusable for rank-three Tits forms

**What/where.** `$LLL/results/formal/Joins.lean:235` proves
`Fit.SchurInertia.inertia_add_schur`: for real finite block matrices with `A.PosDef`, both `sigPos`
and `sigNeg` of `[[A,B],[Bᵀ,D]]` add those of `A` and its Schur complement
`D - Bᵀ A⁻¹ B`. Supporting declarations `schur_congruence`, `schurIsometryEquiv`,
`weightedSumSquaresSumIsometryEquiv`, and `ncard_sumElim` are in the same file. This is substantially
more general than another rank-two computation.

**Ran here.** [`CheckJoins.lean`](CheckJoins.lean) is a self-contained `import Mathlib` extract of the
boost and Schur sections. Its copied range matches the corresponding `$LLL` source text exactly. It elaborated here;
[`check-joins.out`](check-joins.out) confirms `inertia_add_schur` uses only the three standard axioms
(one style-linter warning, no error).

**Use in `$R`.** This is the natural induction engine for rank-three/positive-leading-minor cases:
reduce the signature and positive-definiteness question to a lower-rank form and explicit Schur
complements. It can serve `A₃` immediately and then `B₃/C₃/H₃`, instead of developing separate
three-by-three diagonalisation arguments.

### 5. The same file already proves the Coxeter-step/boost trace dictionary and obstruction

**What/where.** `$LLL/results/formal/Joins.lean` contains:

* `cosh_log_sqrt` (:24): `2 cosh(log z / 2) = sqrt z + 1/sqrt z` for `z > 0`;
* `gamma_sq_of_trace` (:99): `Γ = tanh(ℓ/2)` and `t = 2 cosh(ℓ/2)` imply `Γ² = 1 - 4/t²`;
* `no_integral_step_matches_log_five`: no integers satisfy `ab - 2 = 6/√5`;
* `no_integral_step_conj_log_five_boost` (:61): unequal traces rule out matrix conjugacy for every
  matrix `step` of trace `ab - 2` and `boost` of trace `2 cosh(log 5 / 2)`.

**Ran here.** All four corresponding declarations in `CheckJoins.lean` elaborated; the printed axiom
sets in `check-joins.out` are standard. The positive dictionary and conjugacy obstruction are thus
portable code, not just an analogy recorded in prose.

**Use in `$R`.** Reuse for a small `HyperbolicBridge.lean` and as a template for further trace
obstructions. To apply the matrix theorem literally to `$R`'s function-valued `step`, one still
needs its real two-by-two matrix/trace bridge; that remaining dictionary should not be silently
assumed.

### 6. Mutation-test the checker, independently of the people who wrote it

**What/where.** `$CORPUS/harness/rounds/r8/checker-mutation-m6.md` and
`$CORPUS/harness/rounds/r5/checker_holes.md` record an unusually useful review practice: a fifth
member attacked the checker itself. The original accepted 11/11 deliberately false real-corpus rows;
the strict replacement rejected all 11, passed 40/40 positive and 400/400 random true rows, and
rejected the six intended failures among seven file mutants (the seventh was the untouched control).
`$ATLAS/atlas-review-v1/integration/adversarial.py` similarly constructs isolated black-box packets
with expected exit codes for malformed schema, path escape, stale hashes, incomplete manifests,
duplicate ids, and good controls.

**Evidence.** I read the scripts, mutant tables, and raw records; these particular verdict counts are
the other projects' recorded runs, not reruns by me.

**Copy/adapt.** Add a small `$R` test suite that mutates only private copies and asserts rejection of
(1) zero-target submissions, (2) a same-count rename, (3) a new public lemma carrying `sorryAx`,
(4) a post-freeze hypothesis edit, (5) an altered archived file/hash, and (6) a false control failing
from imports rather than mathematics. Include one untouched positive control. This would have caught
#1 and #2 automatically.

### 7. Give archived submissions byte identity; hash checking needs both directions

**What/where.** `$R/swarm/submissions/MANIFEST.tsv` has only `file`, `status`, and free-text `claim`.
`archived` files are deliberately not re-gated, so their bytes have no continuing mechanical identity
check. `$ATLAS/atlas-review-v1/ATLAS_GATE.md` rule A3 requires every packet file to appear in
`SHA256SUMS`, every listed path to exist, and each hash to match. Its worked EX4 shows a naive gate
accepting an incomplete manifest. `$ATLAS/tools/checks/check_manifests.py` supplies the hash-at-ref
implementation, while A3 supplies the important disk-to-manifest completeness direction.

**Copy/adapt.** Add a SHA-256 column for every `$R` manifest row, including `archived`, and verify
both `manifest → disk` and `disk → manifest`. Keep `gate` status for mathematical replay and hashes
for historical identity; neither substitutes for the other. This also pinpoints which accepted bytes
a `RESULT.md` route describes.

### 8. Provenance entries should name the compiled module/file, not just a fully qualified theorem

**What/where.** `$CORPUS/harness/rounds/r8/m5-trust-report.md` and the raw
`m5-axioms-run.txt` distinguish two declarations named
`OperatorFirst.CoxeterRankTwo.tits_signature_above_four`: `RankTwoClassification` has the standard
axioms, while `swarm/Statements` has `sorryAx`. The report notes that the name occurs seven times in
that repository. Its method compiles each row's in-repository import closure into a private olean
directory and audits that exact module.

**Copy/adapt.** Make `$R/swarm/PROVENANCE.md`'s extraction output a machine-readable
`(module, source path, declaration, source hash, axiom set)` table and check it in CI. In narrative
rows, always link the source file. A theorem name alone is not evidence when frozen `sorry` skeletons
intentionally share names with proved declarations.

### 9. There is a small exact A2 Weyl/root oracle, plus a concrete SU(3) bridge note

**What/where.** `$YM/research/2026-11-12/harness/auditor/audit_a1.py` provides exact-integer
`weights` (Gelfand–Tsetlin patterns), `to_dominant` (iterated A2 simple reflections with wall
handling), and `tensor` (Racah–Speiser), all standard-library Python. Its `selftest` checks dimension
sums and commutativity for all 2401 label pairs with `p,q ≤ 6`, plus three small tensor products.
`$YM/research/spectrum_dictionary_2026_11_10/dictionary.md:70-79` separately records the A2 inverse
Cartan/Casimir formula and the intended `DihedralBridge m = 1` connection to the order-six SU(3) Weyl
group.

**Ran here.** Executing the extracted definitions and `selftest()` printed exactly:
`self-test: dimension sum and commutativity on 2401 pairs with p,q<=6; 3x3, 3x3bar, 8x8 correct`.

**Use in `$R`.** Use the routine as an independent executable oracle when constructing finite A2
Weyl/root data or testing a future formal S3 identification. It is an algorithm with finite tests,
not a Lean proof. The dictionary's group identification is likewise a useful target note, not a
formal bridge that can be imported.

## What does not exist / was not verified

* I found **no Lean theorem in `$YM`** identifying `(CoxeterMatrix.I 1).Group`,
  `DihedralGroup 3`, and `Equiv.Perm (Fin 3)`. The SU(3) Weyl-group connection is currently a prose
  note in `dictionary.md`; the tensor/reflection Python is not that missing proof.
* Neither `$R` nor the SU(3) freeze uses hashes of elaborated theorem types. Their statement parity
  is regex/text based. Porting #3 does not solve parser-equivalent reformulations or maliciously
  crafted `:=` cases; such expressions are out of scope for the current frozen statements.
* The E8 note at `/workspace/nucleus/work/projects/p-34ccad7b313f4b519c7038835ce9728a/repo/archive/private-dev-2026-12-06/records/session-record-2026-12-05/SESSION_RECORD_2026-12-05.md`
  reports root shells 240/2160/6720, Coxeter element order 30, and `det(c^10-I)=81`. I did not locate
  its generating script in the paths searched, did not replay it, and found no Lean proof of it. It
  is not offered as reusable checked evidence here.
* I did not audit the separately discovered `openai-math` Coxeter checkout. Accordingly, this report
  makes no corpus-wide claim that other Coxeter formalizations are absent.
* Local replay was under Lean/Mathlib 4.35.0, not `$R`'s 4.33.0 pin. I did not rerun GitHub CI or
  run `lake build` in any external project. I read but did not execute the ATLAS adversarial driver;
  its expected integration layout in the checked-out directory differed from its command-line brief.

## Suggested next theorem

Freeze the general Schur-inertia statement as the next library addition, before specialising it to a
rank-three Cartan matrix:

```lean
open scoped Matrix
open QuadraticMap

theorem inertia_add_schur
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    (hA : A.PosDef) :
    let S := D - Bᵀ * A⁻¹ * B
    let H := Matrix.fromBlocks A B Bᵀ D
    sigPos H.toQuadraticForm' =
        sigPos A.toQuadraticForm' + sigPos S.toQuadraticForm' ∧
      sigNeg H.toQuadraticForm' =
        sigNeg A.toQuadraticForm' + sigNeg S.toQuadraticForm'
```

This is the right size because the complete proof and four supporting declarations already elaborate
in the checked extract, with no extra axioms, yet it is general enough to unlock rank-three signature
computations rather than merely recording another rank-two exception. Freeze it under the project's
namespace and add the `A₃` signature as the first downstream control.

## Sources actually opened

* `$R/swarm/HUNT-BRIEF.md`, `HARNESS.md`, `scripts/gate.py`, `scripts/verify.py`,
  `scripts/config.json`, `swarm/submissions/MANIFEST.tsv`, `.github/workflows/build.yml`, and the
  rank-two source modules used in the two audits.
* `$YM/scripts/verify.py`, `scripts/frozen_statements.json`, `.github/workflows/build.yml`,
  `research/spectrum_dictionary_2026_11_10/dictionary.md`,
  `research/2026-11-12/harness/auditor/{AUDIT.md,audit_a1.py}`, and
  `research/gauge_support_2026_11_10/FREEZE-LOG.md` excerpts.
* `$ELEMENT/results/referee-repairs.md`, `results/ej-audit/AUDIT.md`, and `scripts/verify.py`.
* `$CORPUS/harness/rounds/r8/{README.md,checker-mutation-m6.md,m5-trust-report.md,m5-axioms-run.txt}`
  and `harness/rounds/r5/checker_holes.md`.
* `$LLL/results/formal/Joins.lean`. I initially read another copy under
  `p-34ccad7b313f4b519c7038835ce9728a/repo/.ultramath/smx8gwtv3/`; that campaign directory was
  cleaned during this run. The surviving `$LLL` copy's extracted text is identical to
  `CheckJoins.lean`, which I compiled.
* `$ATLAS/atlas-review-v1/{ATLAS_GATE.md,integration/adversarial.py}` and
  `tools/checks/check_manifests.py`.
* The E8 session-record excerpt named above.

No web source was used. Standard names such as “S3”, “A2”, and “Racah–Speiser” supplied only
mathematical interpretation, not evidence of a local declaration or checked computation.
