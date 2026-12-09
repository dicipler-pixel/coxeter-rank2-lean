# Radical of the rank-two Tits form at `a*b = 4` — completing-the-square route

Deliverable: `Submission.lean` (namespace `OperatorFirst.CoxeterRankTwo`, `import Targets`),
proving both frozen targets with no `sorry`.

## Argument

Everything rests on one identity. For `a*b = 4`:

```
b * titsForm a b x y = 2 * (b*x - 2*y)^2
```

Expanding, `b*(2b x² - 2ab xy + 2a y²) = 2b²x² - 2ab²xy + 2ab y²` and
`2(bx-2y)² = 2b²x² - 8bxy + 8y²`; the difference is `(ab-4)(2y² - 2bxy) = 0`.
In Lean this is `titsQF_mul_eq_sq`, proved from `titsQF_apply` by `push_cast` and then
`linear_combination (2 * v 1 ^ 2 - 2 * b * v 0 * v 1) * hab_real` (the `nlinarith` fallback is
flakier here). Since `1 ≤ b` gives `(b:ℝ) ≠ 0`, `Q v = 0 ↔ φ v = 0` for the functional

```
covec b v = b * v 0 - 2 * v 1,        covec b (![(a:ℝ), 2]) = ab - 4 = 0.
```

* `radical_eq_ker_covec : radical (titsQF a b) = ker (covec b)`.
  `⊆`: `Q v = 0` gives `2 (φ v)² = 0`.
  `⊇`: `φ v = 0` gives `Q v = 0` and `Q (v+n) = c (φ v + φ n)² = Q n`; membership is then
  `QuadraticMap.mem_radical_iff'`, so no polar form is ever unfolded.
* `finrank_ker_covec : finrank ℝ (ker (covec b)) = 1`. `covec b` is onto `ℝ` (`b ≠ 0`), so
  `range = ⊤`, and `LinearMap.finrank_range_add_finrank_ker` plus `finrank_top`,
  `Module.finrank_self` and `Module.finrank_fin_fun ℝ` give `1 + finrank ker = 2`.
* `ker_covec_eq_span`: `(a,2) ∈ ker (covec b)` and `(a,2) ≠ 0` (`1 ≤ a`), so the line
  `ℝ ∙ ![(a:ℝ),2]` sits inside the kernel, and both have `finrank 1`
  (`Submodule.eq_of_le_of_finrank_eq`, `finrank_span_singleton`).

The two targets are then one `rw` each: `finrank` from `finrank_ker_covec`, the span equality
from `ker_covec_eq_span`.

## What was delicate

1. The identity must be stated *multiplied by `b`*, not divided: no case split on `b = 0`, no
   `field_simp`, and the `linear_combination` coefficient is then a plain polynomial.
2. `QuadraticMap.radical` unfolds to `Q x = 0 ∧ polarBilin Q x = 0`, so the `⊆` direction only
   needs the `Q v = 0` half; the `⊇` direction is cheapest through `mem_radical_iff'`.
3. `radical_eq_ker_polarBilin` needs `[Invertible (2:R)]`; not used here.

## Verification

* `lean Submission.lean` (Lean 4.33.1, `import Targets` from the repo's frozen definitions): clean.
* `#print axioms` on both targets: `{propext, Classical.choice, Quot.sound}`.
* `python3 $REPO/scripts/gate.py --submission Submission.lean --partial` → `verdict: PASS`
  (banned tokens, statement parity, compile, `leanchecker` kernel replay, axiom audit, false controls).

## Observation about the frozen file

While this run was in progress `swarm/Statements.lean` lost the target
`tits_radical_eq_span_at_four` (it is absent from the current working tree and from `HEAD`), so
the gate reports that theorem as an `extra` name and `targets covered: 1/22`. Its statement here is
the one the task states (and the one the file carried when first read):
`radical (titsQF (a:ℤ) (b:ℤ)) = ℝ ∙ (![(a:ℝ), 2] : Fin 2 → ℝ)`. The gate still PASSes with
`--partial`; the theorem compiles and is axiom-audited.
