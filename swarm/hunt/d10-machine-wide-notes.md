# d10 — machine-wide notes and records

## Scope and path abbreviations

I searched the 47 project directories under `/workspace/nucleus/work/projects/` for notes-like Markdown/text/log/JSON files and `.ultramath` records mentioning Coxeter, Tits forms, Cartan, Weyl groups, root systems, signatures, invariant forms, and reflection models. I followed the useful hits into source files to check them. I did not modify any project.

The highest-value hits all converge on one local checkout, called `$TC` below:

```
/workspace/nucleus/work/projects/p-472749bb4358451b8ceb6d10cf6e455c/repo/.scratch/dirac-time-memory-kernels/shared-source/TauCeti
```

Its `lean-toolchain` says `leanprover/lean4:v4.37.0-rc1`. A prior receipt, `.ultramath/smxiqid8u/m4/REPORT.md:114` in that project, records `PINS OK` with Tau Ceti `f98bd9c3c208db35fc8f57a4d28b8c152fb83008` and Mathlib `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`. Thus **these are source-level findings, not drop-in lemmas for this repository's Lean 4.33.1**. I found no built `.olean` for the cited Coxeter modules and did not perform a long build. I checked the quoted source lines and scanned the cited files for `sorry`, `axiom`, and `native_decide` (none found).

## Top findings

### 1. The exact Cartan dictionary and faithful nonsymmetric realization already exist

**Location.** `$TC/TauCeti/LinearAlgebra/RootSystem/Coxeter/Matrix.lean:176-186,195-205` and `$TC/TauCeti/LinearAlgebra/Matrix/Cartan/Realization/CoxeterSystem.lean:14-36,305-309`.

**Checked evidence.** The dictionary is a real `CoxeterMatrix`, with the off-diagonal rule:

> `if i = j then 1 else if A i j * A j i < 4 then coxeterOrder (A i j * A j i) else 0`

and the faithful-action theorem is:

> `theorem coxeterHom_injective : Function.Injective (R.coxeterHom hA hzero)`

The module explicitly says that symmetrizability, nonsingularity, and finite type are not needed, and that affine infinite Weyl groups are allowed. The finite-order values are checked at lines 94-106: `0,1,2,3 ↦ 2,3,4,6`.

**Use in `$REPO`.** This is the strongest lead for the open “reflection model is faithful” frontier. Instantiate the standard root-lattice realization for `cartan b a` (the transpose convention is documented in `RankTwoTargets.lean`), identify its simple reflections with `s1 a` and `s2 b`, and apply `coxeterHom_injective`. The small missing repository-specific work is the realization/action identification, not a new Tits argument.

### 2. General finite group iff positive-definite canonical form

**Location.** `$TC/TauCeti/GroupTheory/Coxeter/Geometric/Finite.lean:248-272,295-344`.

**Checked evidence.**

> `theorem finite_iff_geometricForm_posDef :`
> `    Finite W ↔ Finite I ∧ M.geometricForm.toQuadraticMap.PosDef :=`

The source supplies both directions: `geometricForm_posDef_of_finite` by averaging a coordinate inner product, and `finite_of_geometricForm_posDef` by disjoint chamber translates of equal positive measure in a bounded set. This is a theorem about an arbitrary Coxeter system, not merely a rank-two statement.

**Use in `$REPO`.** Backporting this file and its dependencies, or moving the Coxeter development onto this Tau Ceti pin, would replace the entire general “finite type iff Tits form positive definite” proof search. For rank three it reduces the finite half to explicit `PosDef` computations. The dependency/toolchain cost must be measured before choosing backport versus upgrade.

### 3. Full finite-type Cartan classification, with a particularly close rank-two theorem

**Location.** `$TC/TauCeti/LinearAlgebra/RootSystem/FiniteType/Classification.lean:84-91`; `$TC/TauCeti/LinearAlgebra/RootSystem/RankTwo.lean:249-264`.

**Checked evidence.** The general statement is:

> `theorem existsUnique_dynkinType (h : IsFiniteType A) (hconn : (diagramGraph A).Connected) :`
> `    ∃! t : DynkinType, t.Valid ∧`
> `      ∃ e : B ≃ Fin t.rank, ∀ i j, A i j = t.cartanMatrix (e i) (e j) :=`

The rank-two specialization `existsUnique_dynkinType_of_card_eq_two` uses precisely the current repository's invariant `A i j * A j i`, separating products `1,2,3` into `A₂,B₂,G₂` and handling edge orientation by a simultaneous relabelling.

**Use in `$REPO`.** Reuse the general theorem for crystallographic rank three (`A₃,B₃,C₃`) instead of building a new induction, and use the rank-two file as a much shorter dictionary proof for `cartan a b`. It also clarifies that `C 2` is deliberately excluded as a duplicate name for transpose-`B 2`.

### 4. Noncrystallographic finite reflection groups are also given Coxeter presentations

**Location.** `$TC/TauCeti/LinearAlgebra/RootSystem/Finite/Coxeter.lean:12-53,234-252`.

**Checked evidence.** The header explicitly removes the crystallographic hypothesis and names `H₃`, `H₄`, and dihedral groups. It defines:

> `noncomputable def simpleSystemCoxeterSystem (hf : ∀ k, f (P.root k) ≠ 0) :`
> `    CoxeterSystem (P.simpleSystemCoxeterMatrix f) P.weylGroup :=`

with `simpleSystemCoxeterSystem_simple`, right-descent, length, and reflection-characterization theorems.

**Use in `$REPO`.** This is the route to rank-three `H₃`, which finding 3 does not cover: construct the finite real root pairing/simple system, then obtain the Coxeter presentation directly. It avoids trying to force `H₃` into an integral Cartan/root-lattice model.

### 5. Chebyshev formulas for every real rank-two geometric representation

**Location.** `$TC/TauCeti/GroupTheory/Coxeter/Geometric/RankTwo.lean:50-97,118-151`; faithfulness is in `Geometric/Sign.lean:104-127`.

**Checked evidence.**

> `theorem dihedralCoeff_eq_sin_div {i j : I} (hm : 2 ≤ M i j) (n : ℕ) :`
> `    M.dihedralCoeff i j n = sin (n * (π / M i j)) / sin (π / M i j) :=`

`geometricRepresentation_alternatingWord` gives the exact two-basis-coefficient formula, `dihedralCoeff_of_eq_zero` gives linear growth at an infinite entry, and `Sign.lean:117` proves `geometricRepresentation_injective` for every Coxeter system.

**Use in `$REPO`.** For an `H₂ = I₂(5)` model, specialize `M i j = 5`; the sine formula and `4*cos(π/5)^2` identity already in `$REPO` give a direct exact-period computation. The same two files also supply an independent route to rank-two faithfulness and the affine drift, rather than extending the integer recurrence case-by-case.

### 6. Affine simply-laced matrix classification is present

**Location.** `$TC/TauCeti/LinearAlgebra/RootSystem/AffineDynkinType/Classification.lean:213-243,244-260`.

**Checked evidence.** `Matrix.exists_affineDynkinType_of_mulVec_eq_zero` classifies a connected symmetric integral matrix with diagonal `-2`, nonnegative off-diagonal entries, and a positive primitive null vector. The following theorem removes primitivity and returns the gcd times the affine marks.

**Use in `$REPO`.** This is directly reusable for the affine `Ã₂` matrix/null-vector side of rank three and for recognizing affine ADE diagrams, including their marks. It does **not** settle non-simply-laced `C̃₂` or `G̃₂`; those need separate sources.

### 7. A short, tested Sylvester-radical pattern for explicit rank-three signatures

**Location.** `/workspace/nucleus/work/projects/p-1a2a89cbacc54db8957f2340adeb1234/repo/harness/lean/Signature.lean:322-396`; provenance note `harness/NOT_READY.md:217-219`.

**Checked evidence.** The proof constructs a `QuadraticMap.Equivalent` to `weightedSumSquares` and closes with:

> `rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares hEq, ncard_pos]`
> `rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hEq, ncard_neg]`

It then obtains trivial radical from `sigPos_add_sigNeg_add_radical`. I ran `lean` on this file under the active Lean 4.33.1: exit 0 in 4.23 s; both printed axiom lists were exactly `[propext, Classical.choice, Quot.sound]` (only linter/deprecation warnings).

**Use in `$REPO`.** Once a rank-three Tits form is diagonalized, package the diagonalizer as an isometry equivalence to `weightedSumSquares`, rather than repeating signature theory pointwise. The radical calculation then comes from the same three-line cardinality identity. This file is orthogonal to the Tau Ceti version mismatch and works in the repository's current environment.

### 8. Existing SU(3)/A₂ cross-check for the dihedral bridge

**Location.** `/workspace/nucleus/work/projects/p-25520b736a92449c940413b9fcf5e0fc/repo/research/spectrum_dictionary_2026_11_10/dictionary.md:70-80`.

**Checked evidence.**

> `DihedralBridge m=1 = Mathlib CoxeterMatrix.I m (m+2 off-diagonal) → I₂(3), order 6, SU(3) Weyl group.`

The same project's `research/2026-11-12/harness/auditor/AUDIT.md:17` records independent tensor-multiplicity checks using Racah–Speiser reflection with the `A₂` Weyl group.

**Use in `$REPO`.** This is a ready-made external semantic test for any new `cartan`/Coxeter/root-system dictionary: the `(a,b)=(1,1)` branch must recover the order-six `A₂`/SU(3) Weyl group, with no orientation error. It is a cross-check, not a new Lean theorem about Coxeter groups.

## What does not exist (or must not be miscited)

1. **The local full finite-Coxeter-type classification is a roadmap target, not a proof.** In `/workspace/nucleus/work/projects/p-c25b599fca144d46ba82bfb20ca31d62/repo/.scratch/tauceti-roadmap/TauCetiRoadmap/RepresentationTheory/RootSystems/Suggested.lean:174-200`, `FiniteCoxeterType.connected_graph_and_posDef`, `existsUnique_finiteCoxeterType`, and `finite_iff_forall_connectedComponent` all end in `sorry`. A search of `$TC/TauCeti` found no native `FiniteCoxeterType` declaration. Do not confuse this with finding 2 (proved finite iff positive definite) or finding 3 (proved Cartan–Killing classification).

2. **The suggestive commit titles are not Mathlib commits.** `p-804007b577d9454b89e9e8f5f17e112e/repo/.ultramath/smxmh651o/m5/.scratch-all-log.txt:2994,3460` says “RootSystems: finiteness criterion and classification of finite Coxeter groups (#2212)” and “faithful standard Coxeter geometric representation (#1278)”. The Mathlib URL for `8c39af014` returned 404; GitHub's commit API located `03a683f697...` in `TauCetiProject/TauCetiRoadmap`, whose message also describes acceptance statements. These records are pointers to Tau Ceti, not evidence that active Mathlib has the results. `/opt/mathlib/Mathlib/GroupTheory/Coxeter/Basic.lean:79` still lists “Classify the finite Coxeter groups” as future work.

3. **No compiled Tau Ceti evidence for the cited modules was found locally.** The successful 6,774-job build recorded in `p-472.../.ultramath/smxiqid8u/m4/REPORT.md` was a Laplace-transform import closure, not these Coxeter files. My findings rely on quoted Tau Ceti source, its pin receipt, and placeholder scans; replay/porting remains to be done.

4. **No independent `H₂` geometry proof appeared in the notes searched.** Hits for `order_five_forces_golden_trace` and `no_integral_period_five` outside `$REPO` were copies/replays of this same repository (principally `p-e83e9260e97547f7bd74006cb6b6328f/.../.scratch/coxeter-gate-replay/`). Finding 5 is new reusable infrastructure, but I found no separate completed `H₂` period certificate or hyperbolic-geometry model.

5. **No second independent rank-two repository proof was validated.** `/workspace/nucleus/work/projects/p-804007b577d9454b89e9e8f5f17e112e/repo/audit-logs/2026-12-16-consolidation/reports/smxpcwa9p-m2-REPORT.md:171` labels the older `research/coxeter-rank2-2026-09-10` and `upstream/mathlib-i2-dihedral` packets “STRANDED” and “compilation not measured”. They look like provenance variants of the current work, not a fresh proof to import.

6. **Generic keyword hits were mostly unrelated or derivative.** `invariant form` often meant Lorentz/KKS/trace forms; `Cartan` often meant differential geometry; `Weyl group` often meant Weyl's law or a literature abstract. The usable non-Tau-Ceti formal artifact I replayed was finding 7. The older `p-6a02f...` PR audit says Mathlib PR #43703 was then open with errors, whereas newer README records say it was closed unmerged; use the newer status, not the stale audit.

## Suggested next theorem

Freeze the small dictionary before attempting the faithful-action bridge:

```lean
open OperatorFirst.CoxeterRankTwo

 theorem coxeterMatrixOfGeneralizedCartanMatrix_cartan (a b : ℤ) :
     (a * b = 0 →
       TauCeti.coxeterMatrixOfGeneralizedCartanMatrix (cartan a b) = CoxeterMatrix.I 0) ∧
     (a * b = 1 →
       TauCeti.coxeterMatrixOfGeneralizedCartanMatrix (cartan a b) = CoxeterMatrix.I 1) ∧
     (a * b = 2 →
       TauCeti.coxeterMatrixOfGeneralizedCartanMatrix (cartan a b) = CoxeterMatrix.I 2) ∧
     (a * b = 3 →
       TauCeti.coxeterMatrixOfGeneralizedCartanMatrix (cartan a b) = CoxeterMatrix.I 4) ∧
     (4 ≤ a * b → ∀ i j : Fin 2, i ≠ j →
       TauCeti.coxeterMatrixOfGeneralizedCartanMatrix (cartan a b) i j = 0)
```

This is the right size because it is finite `Fin 2` extensionality plus the checked `coxeterOrder` equations, yet it removes the indexing offset (`I m` has order `m+2`) from every later statement. It also records that product at least four maps to Mathlib's infinite-order entry `0`. Prove this before the realization theorem, and keep the separate convention fact `s1 a, s2 b ↔ cartan b a` explicit in the bridge.

## Sources

**Opened and checked locally:** `HUNT-BRIEF.md` in full; the Tau Ceti files cited above; `RepresentationTheory/RootSystems/README.md` and `Suggested.lean`; `p-1a2.../harness/lean/Signature.lean` (also elaborated), `CORPUS_MAP.md`, and `NOT_READY.md`; `p-25520.../research/spectrum_dictionary_2026_11_10/dictionary.md`; `p-804.../.ultramath/smxmh651o/m5/.scratch-all-log.txt` and its consolidation reports; active `/opt/mathlib/Mathlib/GroupTheory/Coxeter` and root-system sources; and the notes-like search hits across all 47 project directories.

**Opened externally:** GitHub's public commit API for `03a683f6976d1f33967a38240e467b6089c0acf2`, and the Mathlib commit URL returning 404. Both configured web-search providers returned HTTP 402 (`web_search_payment_required`), so no broader literature search was used.

**Recalled only:** none of the claims above depends on unverified recall.
