# The hunt: ten scouts, what came back

Ten single-member swarms were sent out on distinct directions (`swarm/HUNT-BRIEF.md`) to find
material that could advance this repository — Mathlib APIs, other projects on the machine, literature,
tactics, prior notes. Five reported and were accepted (d2, d4, d6, d8, d10); five exhausted their
budget without a report (d1, d3, d5, d7, d9) — three of those left compiled Lean files that were
salvaged. Reports live in [`hunt/`](hunt/); every claim below was re-checked here (I compiled the
prototype files and `#check`ed the named lemmas) before being written down.

## The two defects the hunt found in our own harness — both fixed

1. **`--partial` accepted a file proving nothing.** `gate.py` set
   `parity_ok = not changed and (args.partial or not missing)`, so an import-only submission passed
   with `0/25` targets covered. Reproduced (`import Targets` → PASS), fixed: partial requires
   `len(covered) > 0`; the report now records `covered_names`.
2. **`verify.py` skipped every `lemma`.** The inventory regex matched `theorem` only, so 18 public
   lemmas in `RankTwoClassification.lean` (and 2 private ones, excluded by design) were never
   axiom-audited: 69 counted vs 87 public declarations. Fixed: regex is `(?:theorem|lemma)`,
   `expected_theorems` is 87, README table/badge updated.

Both reported by d4; both tested by breaking them.

## What the scouts found, by direction

### d2 — Mathlib RootSystem / CartanMatrix / signature API (accepted; files `Bridge.lean`, `Next.lean`, `Rank3.lean`, `Checks.lean`)

- `Matrix.IsFiniteCartan.toRootPairing` turns a finite-Cartan matrix into a general-rank reduced
  crystallographic root system (`Matrix/Cartan/Realisation.lean`).
- `Module.reflection`'s Chebyshev power API (`reflection_mul_reflection_pow_apply`,
  `reflection_reflection_iterate`) matches our `s1`/`s2` exactly — `Bridge.lean` proves the reflection
  identities and the affine drift as a special case.
- `Next.lean` compiles `(cartan a b).IsFiniteCartan ↔ a * b ≤ 3` (for `1 ≤ a,b`).
- `Rank3.lean` compiles `(CartanMatrix.A 3).PosDef` and `.IsFiniteCartan` via
  `x₀² + (x₀−x₁)² + (x₁−x₂)² + x₂²`.
- Negatives: no `IsFiniteCartan` instance for named Cartan matrices in Mathlib; no Cartan↔Coxeter
  dictionary; no general finite/affine classification.

### d4 — other projects' harness and tooling (accepted; `report.md`, `CheckJoins.lean`)

- The two harness defects above.
- `$LLL/results/formal/Joins.lean` (project p-53201f…): `inertia_add_schur` — general Schur-inertia
  theorem (block matrix with `A.PosDef`: `sigPos`/`sigNeg` add those of `A` and its Schur
  complement), extracted and compiled in `hunt/d4-CheckJoins.lean`; plus trace/boost dictionary
  lemmas (`no_integral_step_conj_log_five_boost`).
- SU(3) project's `frozen_statements.json` + `complete_files` + `--gate-only`: freezes every
  theorem/lemma in a file, not only submissions.
- Practices to copy: mutation-testing the checker; SHA-256 per manifest row; provenance naming the
  module as well as the theorem name.

### d6 — tactics and Mathlib lemmas in this toolchain (accepted)

- **The VM now runs Lean 4.35.0 with Mathlib `56a0058`** (it was 4.33.1 in the previous session);
  the gate still passes 25/25 under it.
- `polyrith` is dead (service shut down) — use `grobner` or `linear_combination`.
- `QuadraticMap.weightedSumSquares` (not `QuadraticForm.*`); `sigPos_of_equiv_weightedSumSquares`,
  `sigNeg_of_equiv_weightedSumSquares`, `finrank_radical_of_equiv_weightedSumSquares` give
  signature + radical in one step from a diagonalisation.
- Compiled reusable lemma: `no_int_root_of_no_zmod_root` (`ℤ[X]` non-root from a `ZMod n` non-root).

### d8 — faithfulness and the Coxeter presentation (accepted; `Prototype.lean`)

- `integralRepresentation : Representation ℤ M.Group V := M.toCoxeterSystem.lift ⟨integralSimple a b, h⟩`;
  `IsLiftable` proved for all six finite models (`I 0`, `I 1`, `I 2` both orientations, `I 4` both).
- Short rank-two faithfulness route: dihedral normal form + determinant parity (−1 for the odd
  coset) + exact period for the even one.
- Mathlib has no Tits/geometric representation, no root-system→Coxeter bridge; `CoxeterMatrix.I m`
  cannot encode infinite order.

### d10 — machine-wide notes and records (accepted)

- A local **Tau Ceti checkout** (9.4 GB, Lean `v4.37.0-rc1`) at
  `p-472749…/repo/.scratch/dirac-time-memory-kernels/shared-source/TauCeti` contains:
  `coxeterHom_injective` (faithful action from a generalised Cartan matrix),
  `finite_iff_geometricForm_posDef`, `existsUnique_dynkinType` (finite-type Cartan classification),
  `coxeterMatrixOfGeneralizedCartanMatrix`, noncrystallographic `H₃`/`H₄`, affine simply-laced
  classification. Source-level only (different Lean pin, 9.4 GB).
- `p-1a2a…/repo/harness/lean/Signature.lean` — tested rank-3 signature pattern under this Lean.
- Negatives: Tau Ceti roadmap `FiniteCoxeterType` theorems are `sorry`; Mathlib commit URLs 404.

### Exhausted without a report, but with salvage

- **d1** (Mathlib Coxeter API): `hunt/d1-checks-general-m.lean` compiles — `orderOf (coxRot m) = m+2`,
  `Nat.card (IGroup m) = 2*(m+2)`, `c0 ≠ c1`; `hunt/d1-checks-A3-S4.lean` compiles —
  `CoxeterMatrix.A 3` ≅ `Equiv.Perm (Fin 4)` surjective via adjacent swaps.
- **d5** (literature): `refs/` folder (Humphreys, Davis, arXiv, wiki texts); `check_local.out`
  confirms `CoxeterMatrix.H₃`, `Matrix.IsFiniteCartan.det_pos` exist, `RootPairing.cartanMatrix`
  names do not.
- **d9** (rank-3 candidates): `hunt/d9-rank3-candidates-draft.lean` — definitions `cartan3`, `A3`,
  `B3`, `C3`, affine `affineA2/C2/G2`, `H3`; determinants proved; 19 `sorry` on positivity.
- **d3, d7**: no report; d7 left small Weyl-matrix check files only.

## Candidate next frozen statements (all prototyped and compiling)

| candidate | source | status |
|---|---|---|
| `cartan_isFiniteCartan_iff` : `(cartan a b).IsFiniteCartan ↔ a*b ≤ 3` | d2 `Next.lean` | proved in file |
| `A3_isFiniteCartan` : `(CartanMatrix.A 3).IsFiniteCartan` | d2 `Rank3.lean` | proved in file |
| `A2IntegralFaithfulnessTarget` : injectivity of `integralRepresentation 1 1 …` | d8 `Prototype.lean` | definition compiles; proof open |
| `orderOf_coxRot_eq` : `orderOf (coxRot m) = m + 2`, `nat_card_IGroup` | d1 `Checks3.lean` | proved in file |
| `inertia_add_schur` : block Schur inertia | d4 `CheckJoins.lean` | proved in file |
| `no_int_root_of_no_zmod_root` | d6 | proved in file |

Suggested order: `cartan_isFiniteCartan_iff` (smallest, interfaces the existing library with
Mathlib's root-system API), then `A3_isFiniteCartan`, then `A2IntegralFaithfulnessTarget`
(the faithfulness frontier), then `inertia_add_schur` as the rank-three engine.

## What was not done

- Nothing in this hunt is in the library yet; the candidates above need to be frozen in
  `swarm/Statements.lean` and proved through the gate before they count.
- The Tau Ceti material is quoted source from a different Lean pin; nothing backported or built.
- d3, d7 produced no report; d5's and d9's reports were not written.
- The literature search hit HTTP 402 from both search providers during the hunt, so external
  citations are limited to what scouts fetched with curl.
