# d2 report: Mathlib RootSystem / CartanMatrix / Reflection / QuadraticForm

All Lean claims below were tested with the installed Lean 4.33.1 and Mathlib under `/opt/mathlib`.
The test files are `Checks.lean`, `Bridge.lean`, `Next.lean`, and `Rank3.lean`; all four elaborate
successfully. `Next.lean` has only linter/deprecation warnings. No repository file was modified.

## Top findings

### 1. A finite-Cartan matrix already produces a general-rank root system

**Where.** `/opt/mathlib/Mathlib/LinearAlgebra/Matrix/Cartan/Realisation.lean`:
`Matrix.IsFiniteCartan.toRealisation` (578), `toRootPairing` (597), instances `IsReduced` (599),
`IsCrystallographic` (602), `IsRootSystem` (605), and `isIrreducible_toRootPairing` (609).

For `hA : A.IsFiniteCartan` and a characteristic-zero field `k`, `hA.toRootPairing k` is indexed by
the finite root-orbit type of the canonical realisation. Independently, an anonymous instance at
line 334 proves finiteness of the realisation's Weyl group, and line 385 gives finiteness of its
root index set.

**Evidence.** `#check` output is captured by the successful `Checks.lean`. The final examples in
both `Next.lean` and `Rank3.lean` construct `.toRootPairing ℝ` and successfully infer all three
root-system typeclasses.

**Use in `$REPO`.** This is the shortest route from a rank-two or rank-three matrix positivity
certificate to the existing general-rank root-system theory. It avoids implementing root closure,
reducedness, or crystallographic pairings by hand. It does **not** identify the resulting Weyl group
with a `CoxeterMatrix.Group`; that is a separate bridge.

### 2. The reflection-power API matches the repository's exact model

**Where.** `/opt/mathlib/Mathlib/LinearAlgebra/Reflection.lean`:
`Module.reflection`/`reflection_apply` (97–103), Chebyshev power formulas
`reflection_mul_reflection_pow_apply` (179) and `_pow_apply_self` (306), the affine special case
`reflection_reflection_iterate` (401), and `infinite_range_reflection_reflection_iterate_iff` (416).

**Evidence.** `Bridge.lean` compiles and proves all of the following for definitions copied exactly
from the repository:
* `s1 a` is reflection in `(1,0)` for `f_a(x,y) = 2*x-a*y`;
* `s2 b` is reflection in `(0,1)` for `g_b(x,y) = 2*y-b*x`;
* the custom `iter` equals `Function.iterate` by a three-line induction;
* `reflection_reflection_iterate` gives the repository's `a*b=4` drift on `(0,1)`.

**Use.** `s1_involution`/`s2_involution` become `Module.involutive_reflection`; `affine_iterate` is
a specialization of the power formula (with only the `t=2` Chebyshev simplification left to package),
and `iter_five` is the `m=5` special case. The general operator formula also avoids redoing powers in
future proofs. The checked affine replacement is currently for the special witness, not the full
all-`v` frozen statement.

### 3. General-rank positive-definite symmetrisation is already proved

**Where.** `/opt/mathlib/Mathlib/LinearAlgebra/RootSystem/CartanMatrix.lean`:
* `RootPairing.Base.cartanMatrix_mul_diagonal_eq` (180): the Cartan matrix times the positive
  diagonal of squared root lengths is twice the symmetric positive form's matrix;
* `exists_cartanMatrix_mul_diagaonal_posDef` (191) and
  `exists_cartanMatrix_diagaonal_mul_posDef` (205) (misspelling `diagaonal` is in the real names);
* `cartanMatrix_isFiniteCartan` (409): packages diagonal, off-diagonal, zero-symmetry, and PosDef;
* `det_four_sub_cartanMatrix_ne_zero` (213): excludes eigenvalue `4`. The stronger underlying
  spectral theorem is `Matrix.lt_two_mul_of_mul_diagonal_posDef_of_for_le_of_hasEigen` in
  `/opt/mathlib/Mathlib/LinearAlgebra/Matrix/ZMatrix.lean:44`, giving `ρ < 2*μ` under its
  positive-diagonal-symmetriser hypotheses.

All declarations were `#check`ed in `Checks.lean`.

**Use.** This carries the root-system-to-form direction of the general “finite type iff positive
definite” statement, rather than another `Fin 2` calculation. In rank two,
`det_four_sub_cartanMatrix_ne_zero` reduces to the exclusion of `a*b=4` for the relevant root-system
model. Conversely, finding 1 supplies a root system from a finite-Cartan certificate.

### 4. A rank-three `A₃` finite-Cartan certificate is small and has been prototyped

**Where.** New file `Rank3.lean`; existing inputs are `CartanMatrix.A_three` in
`/opt/mathlib/Mathlib/LinearAlgebra/Matrix/Cartan/Basic.lean:206` and
`Matrix.PosDef.of_dotProduct_mulVec_pos` in `Matrix/PosDef.lean:470`.

**Evidence.** `Rank3.lean` compiles and proves
`A3_posDef : (CartanMatrix.A 3).PosDef` and
`A3_isFiniteCartan : (CartanMatrix.A 3).IsFiniteCartan`, then uses finding 1. The whole positivity
calculation is the sum-of-squares identity
`x₀² + (x₀-x₁)² + (x₁-x₂)² + x₂²`; symmetrisation uses the all-ones diagonal.

**Use.** This is a ready template for rank-three `A₃` and, with different square identities/diagonal
weights, `B₃` and `C₃`. It demonstrates that the missing ingredient is certificates for named
matrices, not new root-system infrastructure.

### 5. The repository's rank-two positivity is exactly a finite-Cartan certificate

**Where.** New file `Next.lean`; API inputs are `Matrix.IsFiniteCartan` in
`Matrix/Cartan/Basic.lean:461–468`, `Matrix.IsFiniteCartan.det_pos` (473), and
`Matrix.PosDef.of_dotProduct_mulVec_pos`.

**Evidence.** `Next.lean` compiles the complete statement
`(cartan (a:ℤ) (b:ℤ)).IsFiniteCartan ↔ a*b ≤ 3` for `1≤a,b`.
The `IsFiniteCartan → bound` implication is exactly `hA.det_pos` plus `cartan_det`. The
`bound → IsFiniteCartan` implication uses `d = ![b,a]`, so `diagonal d * cartan` is literally the
Gram matrix underlying `titsQF`. The existing completing-square argument transfers to integer
vectors without a new determinant criterion.

**Use.** This directly turns `tits_positive_definite` into the input required by finding 1. It also
clarifies what is genuinely reusable and what is only a scalar-cast issue in the current proof.

### 6. Cartan matrices determine root systems up to equivalence

**Where.** `RootPairing.Base.equivOfCartanMatrixEq`,
`/opt/mathlib/Mathlib/LinearAlgebra/RootSystem/CartanMatrix.lean:356` (checked in `Checks.lean`).
Given reduced finite root systems with bases and an index equivalence matching Cartan entries, it
returns `P.Equiv P₂` (this direction needs no equality of root-index sets). `map_equiv_cartanMatrix`
at 378 provides the covariance statement.

**Use.** Once rank-three models have finite-Cartan certificates, matching a model's base matrix to
`A₃`, `B₃`, or `C₃` should replace explicit root-by-root equivalence constructions. This is a
classification lemma for **root systems**, not a proof of the finite Coxeter-group classification.

### 7. The finite crystallographic pair/product bounds already exist in general rank

**Where.** `/opt/mathlib/Mathlib/LinearAlgebra/RootSystem/Finite/Lemmas.lean`:
`RootPairing.coxeterWeightIn_le_four` (46),
`coxeterWeightIn_mem_set_of_isCrystallographic` (75), and
`pairingIn_pairingIn_mem_set_of_isCrystallographic` (92). Also
`RootPairing.Base.cartanMatrix_mem_of_ne` in `RootSystem/CartanMatrix.lean:136` confines distinct
base entries to `{-3,-2,-1,0}`.

All three types were checked. In particular, the weight theorem says the integer Coxeter weight is
in `{0,1,2,3,4}`; the pairing theorem explicitly lists the allowed integer pairs, including the
non-reduced `(−4,−1)` cases.

**Use.** These replace fresh arithmetic enumeration when the repository moves to a genuine
`RootPairing`. They do not apply to the raw arbitrary-`(a,b)` model above the finite/affine boundary,
so they cannot circularly prove its trichotomy.

### 8. Signature theory can shorten future proofs most effectively after explicit diagonalisation

**Where.** `/opt/mathlib/Mathlib/LinearAlgebra/QuadraticForm/Signature.lean`:
`sigPos_weightedSumSquares` (190), `sigNeg_weightedSumSquares` (205),
`sigPos_add_finrank_le_of_nonpos` (146), and `sigPos_add_sigNeg_add_radical` (232).
`QuadraticForm/Real.lean:87` supplies `equivalent_one_zero_neg_one_weighted_sum_squared`.
`QuadraticForm/Radical.lean:138` gives `radical_eq_ker_associated`; line 48 gives
`mem_radical_iff'`. `Matrix/PosDef.lean:517–530` converts between matrix and quadratic-map PosDef.

**Evidence and duplication audit.** All names above were checked. The repository already uses the
low-level signature bounds, `le_sigPos_of_posDef`, `le_sigNeg_of_negDef`, the inertia identity, and
`mem_radical_iff'`; those are **not** duplicated library theorems. The remaining opportunity is to
turn the completing-square identities in `tits_positive_definite` into an explicit
`QuadraticMap.Equivalent` to `weightedSumSquares`, after which the two computation lemmas count signs
directly. That equivalence was not constructed in this hunt, so this is a proof plan, not a tested
one-line replacement.

### 9. Named rank-three matrices and specialised `G₂` material are available, but incomplete

**Where.** `CartanMatrix.A`, `B`, `C`, `D`, `E`, `F₄`, `G₂` and their small-case/transpose/determinant
lemmas are in `/opt/mathlib/Mathlib/LinearAlgebra/Matrix/Cartan/Basic.lean`; notably `A_three`,
`B_transpose`, `C_transpose`, `G₂_det`, and `F₄_det`.
`CoxeterMatrix.H₃` is in `GroupTheory/Coxeter/Matrix.lean:260`.
`RootSystem/Finite/G2.lean` contains `IsG2`, `EmbeddedG2`, explicit roots, invariant-form formulas,
and `EmbeddedG2.card_index_eq_twelve` (579).

**Use.** `A₃` and `B₃/C₃ = (B₃)ᵀ` need not be redefined. The `G₂` file is the only substantial
ready-made rank-two root model found and may guide the crystallographic rank-three cases. It has a
TODO at lines 39–40/538 to upgrade its distinguished basis to `RootPairing.Base`, so it is not yet a
complete plug-in replacement for the repository's rank-two Cartan model.

## What does not exist (scoped negative results)

* **No ready finite-Cartan certificates for the named classical matrices.** Searching all 15
  occurrences of `IsFiniteCartan` under `/opt/mathlib/Mathlib` found only its definition/general
  lemmas, the realisation constructor, and `RootPairing.Base.cartanMatrix_isFiniteCartan`. In
  particular, no `CartanMatrix.A_isFiniteCartan`, `B_isFiniteCartan`, etc. `Rank3.lean` fills the
  `A₃` instance locally, but is not a Mathlib change.
* **No Cartan/Coxeter dictionary or faithfulness theorem.** `rg 'CoxeterMatrix|CoxeterSystem'` over
  `LinearAlgebra/RootSystem`, `LinearAlgebra/Matrix/Cartan`, and `LinearAlgebra/Reflection.lean`
  returned nothing. Thus finding 1 neither transfers `DihedralBridge` nor proves a Tits
  representation faithful.
* **No general finite/affine Coxeter classification here.** `GroupTheory/Coxeter/Matrix.lean:22–23`
  explicitly says the asserted classification is not proved in that file; searching that directory
  for affine/PosDef/Tits found no classification development. The Cartan route is crystallographic
  and leaves `H₃` outside its immediate scope.
* **No direct two-by-two signature-by-determinant theorem found** in `QuadraticForm/**`, and no
  ready `PosDef` scalar-base-change lemma from integer matrices to real matrices was found in
  `Matrix/PosDef.lean`. This is why `Next.lean` repeats the square argument over `ℤ` rather than
  claiming a cast lemma.
* **No general-rank affine-Cartan counterpart to `Realisation.lean` was found** in the requested
  directories. `det_four_sub_cartanMatrix_ne_zero` is a finite-root-system obstruction, not an
  affine classification.

## Suggested next theorem

Freeze this first, because it is a small exact interface between existing proved work and the
new general-rank API (and its complete proof is already prototyped in `Next.lean`):

```lean
theorem cartan_isFiniteCartan_iff (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (cartan (a : ℤ) (b : ℤ)).IsFiniteCartan ↔ a * b ≤ 3
```

It has one new mathematical ingredient (package the existing positivity as matrix PosDef over `ℤ`)
and an immediate high-value corollary: `(hA.toRootPairing ℝ)` with its three root-system instances.
The natural following rank-three target is `A3_isFiniteCartan`; `Rank3.lean` shows that it is also
appropriately small, without prematurely freezing the whole rank-three classification.

## Sources

### Opened and checked

* `$REPO/swarm/HUNT-BRIEF.md` in full; `$REPO/RankTwoTargets.lean`;
  `$REPO/RankTwoCertificate.lean`; `$REPO/RankTwoClassification.lean` (including all declaration
  locations and the signature/radical proofs); `$REPO/swarm/Statements.lean`.
* `/opt/mathlib/Mathlib/LinearAlgebra/Matrix/Cartan.lean` and `Cartan/{Basic,Realisation}.lean`.
* `/opt/mathlib/Mathlib/LinearAlgebra/RootSystem/{CartanMatrix,Defs,Base,Reduced,Finite/Lemmas,
  Finite/Nondegenerate,Finite/CanonicalBilinear,Finite/G2}.lean`, by the quoted sections and
  declaration inventories.
* `/opt/mathlib/Mathlib/LinearAlgebra/{Reflection,Matrix/PosDef,Matrix/ZMatrix}.lean`.
* `/opt/mathlib/Mathlib/LinearAlgebra/QuadraticForm/{Basic,Signature,Real,Radical}.lean`.
* `/opt/mathlib/Mathlib/GroupTheory/Coxeter/{Matrix,Basic}.lean` for the exact negative bridgework
  and classification searches.
* Local checks: `Checks.lean` (all named declarations), `Bridge.lean` (exact reflection identities),
  `Next.lean` (rank-two certificate iff), `Rank3.lean` (`A₃` certificate). Commands run:
  `lean Checks.lean`, `lean Bridge.lean`, `lean Next.lean`, `lean Rank3.lean`; all exit `0`.

### Recalled but not used as evidence

No web sources or recalled theorem names are relied on. The square identities and all proposed Lean
statements were derived and checked locally.
