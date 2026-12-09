# Route (a): signature of the rank-two Tits form above the affine boundary

Deliverable: `Submission.lean` (compiles, gate PASS, kernel replay + axiom audit clean).

## Statement

`tits_signature_above_four (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 4 < a * b) :
  sigPos (titsQF (a:ℤ) (b:ℤ)) = 1 ∧ sigNeg (titsQF (a:ℤ) (b:ℤ)) = 1`

## Proof

Work with `A B : ℤ` (the target follows from the ℤ-version by `exact_mod_cast`) and set
`Q := titsQF A B` on `M := Fin 2 → ℝ`, `finrank ℝ M = 2`.

Witness vectors: `v1 = ![1,0]`, `v2 = ![(A:ℝ),2]`.

* `Q v1 = 2B > 0` (from `1 ≤ B`);
* `Q v2 = 2A(4 - AB) < 0` (from `1 ≤ A`, `4 < AB`);
* both are nonzero, so `finrank ℝ (span ℝ {v}) = 1` (`finrank_span_singleton`).

Two elementary line lemmas (`quadratic form on a line`): if `Q v = t` then
`Q (c • v) = c*c*t` (`QuadraticMap.map_smul` + `smul_eq_mul`), hence

* `0 < t` → `(Q.restrict (span ℝ {v})).PosDef`;
* `t < 0` → `((-Q).restrict (span ℝ {v})).PosDef`;
* `t ≤ 0` → `∀ x ∈ span ℝ {v}, Q x ≤ 0`.

Then four bounds:

| bound | tool |
|---|---|
| `1 ≤ sigPos Q` | `le_sigPos_of_posDef` on `span {v1}` |
| `sigPos Q ≤ 1` | `QuadraticForm.sigPos_add_finrank_le_of_nonpos` on `span {v2}` (Q ≤ 0), `sigPos + 1 ≤ 2` |
| `1 ≤ sigNeg Q` | `le_sigNeg_of_negDef` on `span {v2}` |
| `sigNeg Q ≤ 1` | `sigPos_add_finrank_le_of_nonpos` on `-Q` over `span {v1}` (Q ≥ 0), `sigPos(-Q) + 1 ≤ 2` |

No Sylvester/`weightedSumSquares` and no radical computation needed.

## Gotchas

* `sigPos`/`sigNeg`/`le_sigPos_of_posDef`/`le_sigNeg_of_negDef` are at the **root** namespace;
  `sigPos_add_finrank_le_of_nonpos` and `sigPos_add_sigNeg_add_radical` are in `QuadraticForm`.
* `sigNeg Q` is `sigPos (-Q)` by definition: `change sigPos (-(titsQF A B)) = 1` to switch.
* `QuadraticMap.map_smul` gives `Q (c • v) = (c*c) • Q v` (not `c^2 * Q v`); finish with
  `smul_eq_mul`.
* The `SMul` on `↥(span ℝ {v})` does not reduce definitionally well: rewrite the *value* with
  `hc.symm : ↑x = c • v` rather than equating subtype elements.
* `QuadraticMap.neg_apply` is deprecated; use root `neg_apply`.
