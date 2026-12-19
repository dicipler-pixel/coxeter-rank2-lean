# Hunt d6: tactics and Mathlib lemmas

## Test environment

All commands below were actually run in this directory. The active executable is **not** the version named in the hunt:

```text
$ lean --version
Lean (version 4.35.0, ...)
$ readlink -f /opt/mathlib
/opt/mathlib.4.35.0-56a005855ea1
$ git -c safe.directory=/opt/mathlib.4.35.0-56a005855ea1 -C /opt/mathlib rev-parse HEAD
56a005855ea17e0b0958f73ec801ae140b0a1679
```

Thus the results are checked for this installed Lean 4.35.0/Mathlib, not independently checked on 4.33.1. `import Mathlib` was used, as in the target repository.

* `lean tactic_probes.lean` — **exit 0**; output and suggestions are in `tactic_probes.out`.
* `lean library_probes.lean` — **exit 0**; all `#check` types are in `library_probes.out`.
* `lean polyrith_unavailable.lean` — **exit 1**, intentionally; exact error in `polyrith_unavailable.out`.

## Top findings

### 1. A reusable modular non-root theorem works, including the golden polynomial

**Location:** `library_probes.lean`, theorem `no_int_root_of_no_zmod_root`; supporting library lemmas `Polynomial.eval_map_apply`, `Polynomial.eval_map`, and `Polynomial.eval₂_at_apply` in `/opt/mathlib/Mathlib/Algebra/Polynomial/Eval/Defs.lean`.

The following compiled in full:

```lean
open Polynomial

theorem no_int_root_of_no_zmod_root (p : ℤ[X]) (n : ℕ)
    (h : ∀ z : ZMod n, (p.map (Int.castRingHom (ZMod n))).eval z ≠ 0)
    (a : ℤ) : p.eval a ≠ 0 := by
  intro ha
  apply h (a : ZMod n)
  simpa [ha] using
    (Polynomial.eval_map_apply (p := p) (Int.castRingHom (ZMod n)) a)

example (a : ℤ) : (X ^ 2 - C 3 * X + C 1 : ℤ[X]).eval a ≠ 0 := by
  apply no_int_root_of_no_zmod_root _ 2 _ a
  have hz : ∀ z : ZMod 2, z ^ 2 - 3 * z + 1 ≠ 0 := by decide
  intro z
  simpa [Polynomial.eval_map] using hz z
```

The companion `ZMod`/divisibility bridges also compiled (`ZMod.intCast_zmod_eq_zero_iff_dvd` and `ZMod.natCast_eq_zero_iff` in `/opt/mathlib/Mathlib/Data/ZMod/Basic.lean`):

```lean
example (a : ℤ) (h : (a : ZMod 2) = 0) : (2 : ℤ) ∣ a := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h

example (a : ℕ) (h : (a : ZMod 2) = 0) : 2 ∣ a := by
  exact (ZMod.natCast_eq_zero_iff a 2).mp h
```

**Use in the repo:** this packages the argument in `RankTwoClassification.lean:no_integral_period_five` and can be reused for the next trace polynomial without repeating `congrArg`/`push_cast`. `eval_map_apply` is the useful one-step transport lemma: `eval (f x) (map f p) = f (eval x p)`.

### 2. Sylvester/inertia computations from an explicit diagonalization are already available

**Location:** `/opt/mathlib/Mathlib/LinearAlgebra/QuadraticForm/Signature.lean`; `#check`ed in `library_probes.lean`.

* `QuadraticForm.sigPos_of_equiv_weightedSumSquares`: from `QuadraticMap.Equivalent Q (weightedSumSquares 𝕜 w)`, computes `sigPos Q = {i | 0 < w i}.ncard`.
* `QuadraticForm.sigNeg_of_equiv_weightedSumSquares`: computes `sigNeg Q = {i | w i < 0}.ncard`.
* `QuadraticForm.finrank_radical_of_equiv_weightedSumSquares`: computes the radical finrank as `{i | w i = 0}.ncard` (with `[NeZero 2]`).
* Without a diagonalization, the bounds used by the repo are also present: `QuadraticForm.sigPos_add_finrank_le_of_nonpos`, `le_sigPos_of_posDef`, `le_sigNeg_of_negDef`, and `QuadraticForm.sigPos_add_sigNeg_add_radical`.

A worked signature example compiled:

```lean
noncomputable example :
    sigPos (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 1 => (1 : ℝ))) = 1 ∧
    sigNeg (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 1 => (1 : ℝ))) = 0 := by
  rw [QuadraticForm.sigPos_weightedSumSquares,
    QuadraticForm.sigNeg_weightedSumSquares]
  norm_num
```

**Use in the repo:** once a rank-three Tits form is diagonalized, these replace separate positive/negative subspace upper-bound arguments by counting signs. They could also shorten the existing rank-two signature proofs if an explicit `QuadraticMap.Equivalent` is constructed from completing the square. Note the namespace: `QuadraticMap.weightedSumSquares`, not `QuadraticForm.weightedSumSquares`.

### 3. `grobner` is a working local polynomial-consequence tactic; `polyrith` is not

**Location:** `tactic_probes.lean`, `library_probes.lean`, and `/opt/nucleus/docs/modules/Mathlib.Tactic.Polyrith.md`.

This compiled:

```lean
example (x y : ℝ) (h : x + y = 2) : x ^ 2 + 2 * x * y + y ^ 2 = 4 := by
  grobner
```

If an explicit replayable certificate is preferable, this also compiled:

```lean
example (x y : ℝ) (h : x + y = 2) : x ^ 2 + 2 * x * y + y ^ 2 = 4 := by
  linear_combination (x + y + 2) * h
```

**Use in the repo:** `ring` handles the unconditional completing-square identities; `grobner` is the next tool to try when a polynomial target also needs hypotheses such as `a*b = 4`. `linear_combination` is preferable when the coefficient is obvious and a short deterministic proof is wanted.

### 4. The finrank API needed for lines, coordinate spaces, and equality of submodules is confirmed

**Location and checked lemmas:**

* `Module.finrank_fin_fun` (`Mathlib.LinearAlgebra.Dimension.Constructions`): `Module.finrank R (Fin n → R) = n`.
* `finrank_span_singleton` (`Mathlib.LinearAlgebra.FiniteDimensional.Basic`): for `v ≠ 0`, `Module.finrank K (K ∙ v) = 1`.
* `Submodule.eq_of_le_of_finrank_eq`: inclusion plus equal finranks gives submodule equality.
* `QuadraticForm.sigPos_add_sigNeg_add_radical`: signature terms plus radical finrank equal ambient finrank.

Both of these worked examples compiled:

```lean
example : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
  exact Module.finrank_fin_fun ℝ

example (v : Fin 2 → ℝ) (hv : v ≠ 0) : Module.finrank ℝ (ℝ ∙ v) = 1 := by
  exact finrank_span_singleton hv
```

**Use in the repo:** these are exactly the reusable ingredients for rank-three positive/negative lines and radical dimensions. The existing `tits_radical_eq_span_at_four` already demonstrates the `eq_of_le_of_finrank_eq` pattern.

### 5. Matrix positivity and quadratic-form positivity can be transported in both directions

**Location:** `/opt/mathlib/Mathlib/LinearAlgebra/Matrix/PosDef.lean`; `#check`ed in `library_probes.lean`.

* `QuadraticForm.posDef_of_toMatrix' : Q.toMatrix'.PosDef → Q.PosDef`.
* `QuadraticForm.posDef_toMatrix' : Q.PosDef → Q.toMatrix'.PosDef`.
* The same file has `Matrix.posDef_diagonal_iff` and `Matrix.posDef_iff_dotProduct_mulVec`.

**Use in the repo:** for a rank-three form defined through `Matrix.toQuadraticForm'`, matrix-level positivity proofs can be lifted to `QuadraticMap.PosDef` and then fed to `le_sigPos_of_posDef`; diagonal forms can bypass coordinate expansion with `Matrix.posDef_diagonal_iff`. I verified these declarations' types, but did not construct a new rank-three example using the bridge.

### 6. The offline reference is useful for tactics and evaluation lemmas, but stale for the new signature API

**Location:** `/opt/nucleus/docs/README.md`, `TOPICS.md`, `lookup.tsv`, and selected module pages.

Useful opened pages:

* `modules/Mathlib.Tactic.Module.md`: explains that `module` normalizes vector atoms and calls `ring` on scalar coefficients.
* `modules/Mathlib.Tactic.LinearCombination.md`: documents coefficients over commutative rings and inequalities over ordered objects.
* `modules/Mathlib.Tactic.Linarith.Frontend.md`: explains the linear-arithmetic preprocessing and oracle.
* `modules/Mathlib.Tactic.NormNum.RealSqrt.md`: the `norm_num` square-root extension.
* `modules/Mathlib.Tactic.Polyrith.md`: explicitly says the Sage service was shut down and recommends `grobner`.
* `modules/Mathlib.Algebra.Polynomial.Eval.Defs.001.md` (`eval₂_at_apply`) and `.002.md` (`eval_map`, `eval_map_apply`).
* `modules/Mathlib.Data.ZMod.Basic.002.md`: `ZMod.intCast_zmod_eq_zero_iff_dvd` and `ZMod.natCast_eq_zero_iff`.

The reference describes Lean 4.27.0/Mathlib `a3a10db…` (see `PROVENANCE.md`), so active `#check` remains authoritative.

## Requested tactic test matrix

Every successful example below occurs verbatim in `tactic_probes.lean` unless otherwise noted.

| Command | Result in this environment | Worked example / checked behaviour |
|---|---|---|
| `nlinarith` | **works** | `example (x y : ℝ) : 0 ≤ x^2 - 2*x*y + y^2 := by nlinarith [sq_nonneg (x-y)]` |
| `linarith` | **works** | `example (a b : ℝ) (h : a*b ≤ 3) : 0 < 4 - a*b := by linarith` (the monomial `a*b` is one atom). |
| `polyrith` | **present but unusable** | The example in `polyrith_unavailable.lean` fails immediately: `` `polyrith` is no longer available, as the external service it relied on has been shut down.`` Use `grobner` or `linear_combination`. |
| `positivity` | **works** | `example (a x : ℝ) (ha : 0 < a) : 0 < 2*a*(x^2+1) := by positivity` |
| `linear_combination` | **works** | `example (a b x : ℤ) (h : a*x+b=0) : 2*a*x+2*b=0 := by linear_combination 2*h` |
| `module` | **works** | `example (a b : ℝ) (u v : ℝ × ℝ) : (a+b) • (u+v) = a•u+a•v+b•u+b•v := by module` |
| `ring` | **works** | `example (a b : ℤ) : 2*2 - (-a)*(-b) = 4-a*b := by ring`; `library_probes.lean` also proves the `!![2,-a;-b,2]` determinant by `simp [Matrix.det_fin_two]`. |
| `norm_num` | **works** | `example : (Real.sqrt 5)^2 = 5 := by norm_num` (the exact extension needed by `golden_product_eq_four_cos_sq`). |
| `omega` | **works** | `example (n : ℕ) (h : 2*n+1=7) : n=3 := by omega` |
| `decide` | **works on raw finite goals** | `example : ∀ x : ZMod 2, x^2 - 3*x + 1 ≠ 0 := by decide` |
| `aesop` | **works** | `example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by aesop` |
| `simp?` | **works and prints a suggestion** | On `(!![2,-a;-a,2] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -a`, it suggested `simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]`. |
| `exact?` | **works and closes the goal** | `example (x : ℝ) : 0 ≤ x^2 := by exact?`; suggested `exact sq_nonneg x`. |
| `apply?` | **works and closes this goal** | The same square-nonnegativity goal; suggested `exact sq_nonneg x`. |
| `grobner` (extra) | **works locally** | The hypothesis-using polynomial example in finding 3. |

Practical tactic division of labour for this repository: `simp`/`ring` for matrix and quadratic-form expansion, `positivity` for explicit products of nonnegative terms, `nlinarith` only after supplying square facts, `linarith` for margins such as `4-a*b`, `module` for iterate/drift identities, `omega` for the final natural-number signature bounds, and `decide` for a small `ZMod` exclusion.

## What does not exist / does not work as hoped

1. **The `polyrith` backend does not exist any longer.** This is both an actual compiler error here and the statement of `Mathlib.Tactic.Polyrith.md`; it is not a network problem to retry.
2. **`QuadraticForm.weightedSumSquares` does not exist under that name.** The active compiler reported `unknownIdentifier`; use `QuadraticMap.weightedSumSquares`.
3. **`decide` did not reduce the mapped-polynomial goal directly.** At `∀ z : ZMod 2, (p.map (Int.castRingHom (ZMod 2))).eval z ≠ 0`, reduction got stuck in `eval`/`map`. First expose the raw finite expression with `simpa [Polynomial.eval_map]`, as in finding 1; then `decide` succeeds.
4. **The offline collection lacks the signature-computation API, but not diagonalization material.** A direct search of `lookup.tsv`, `names.tsv`, and `decls-full.tsv` finds `QuadraticMap.weightedSumSquares` and `QuadraticForm.equivalent_weightedSumSquares`, but no `sigPos`/`sigNeg` entries; `modules/Mathlib.LinearAlgebra.QuadraticForm.Signature.md` is also absent. Thus the older reference still helps construct a diagonalization (see `QuadraticForm.IsometryEquiv`), while the current source and `#check` are required for the signature computations in finding 2. This is a documentation-snapshot gap, **not** a Mathlib gap.
5. I did not find a specialized **2×2 leading-principal-minors `PosDef` iff test** in the current `Matrix/PosDef.lean`. The file instead provides diagonal, dot-product, nondegeneracy, and quadratic-form bridge results. This was a declaration/source search, not an exhaustive proof that no differently named lemma exists elsewhere.

## Suggested next theorem

Freeze this small, Coxeter-independent helper (already kernel-checked in `library_probes.lean`):

```lean
open Polynomial

theorem no_int_root_of_no_zmod_root (p : ℤ[X]) (n : ℕ)
    (h : ∀ z : ZMod n, (p.map (Int.castRingHom (ZMod n))).eval z ≠ 0)
    (a : ℤ) : p.eval a ≠ 0
```

It is the right size because its transport proof is only three tactic lines, it isolates the reusable mathematical content of `no_integral_period_five`, and each subsequent integral trace-polynomial obstruction becomes a finite `decide` problem after simplification. It does not enlarge the repository's geometric claims.

## Sources actually opened

* Target repository: `swarm/HUNT-BRIEF.md`, `RankTwoTargets.lean`, `RankTwoClassification.lean`, `swarm/Statements.lean`, `LIMITATIONS.md`.
* Active Mathlib source: `LinearAlgebra/QuadraticForm/Signature.lean`, `LinearAlgebra/QuadraticForm/Radical.lean` (targeted declaration search), `LinearAlgebra/Matrix/PosDef.lean`, `Data/ZMod/Basic.lean`, and `LinearAlgebra/FiniteDimensional/Basic.lean` (targeted declaration search).
* Offline reference: `README.md`, `PROVENANCE.md`, `TOPICS.md`, `INDEX.md`, `topics/Mathlib.Tactic.md`, `lookup.tsv`, `names.tsv`, `decls-full.tsv`, and every module page linked in finding 6.
* Local proof artifacts: `tactic_probes.lean`, `library_probes.lean`, `polyrith_unavailable.lean` and their `.out` files.

No web sources were used. No recalled-only theorem name is reported as verified; claims about declarations were checked by `#check`, by compilation, or by quoted current source.
