# `tits_signature_above_four` — solved via an explicit Sylvester reduction

Target (frozen in `swarm/Statements.lean`, T5):

```lean
theorem tits_signature_above_four (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 4 < a * b) :
    sigPos (titsQF (a : ℤ) (b : ℤ)) = 1 ∧ sigNeg (titsQF (a : ℤ) (b : ℤ)) = 1
```

Solution file: `Submission.lean` (this directory). It compiles with no warnings under Lean 4.33.1
and passes `python3 $REPO/scripts/gate.py --submission .../Submission.lean --partial`
(verdict PASS: banned tokens, statement parity, compile, kernel replay, axioms, false controls).
`#print axioms tits_signature_above_four` = `[propext, Classical.choice, Quot.sound]`.

## The mathematics

Completing the square in `titsForm a b x y = 2b x² − 2ab·xy + 2a y²` (here `a, b : ℤ` are first
promoted to reals):

```
2b·(x − (a/2)y)² + (a(4 − ab)/2)·y²
  = 2b x² − 2ab xy + (a²b/2) y² + (2a − a²b/2) y²
  = 2b x² − 2ab xy + 2a y² .
```

So with the shear `S_c(x, y) = (x − c y, y)` (`c = a/2`) and the weight vector
`titsW a b = ![2b, a(4 − ab)/2]`,

```
weightedSumSquares ℝ (titsW a b) (S_{a/2} v) = titsQF a b v     (v : Fin 2 → ℝ)
```

which is exactly the `map_app'` field of a `QuadraticMap.IsometryEquiv`, i.e.
`QuadraticMap.Equivalent (titsQF a b) (weightedSumSquares ℝ (titsW a b))`.

Sylvester's law of inertia in Mathlib form, `QuadraticForm.sigPos_of_equiv_weightedSumSquares`
(resp. `QuadraticForm.sigNeg_of_equiv_weightedSumSquares`), computes the signature of any form
equivalent to a weighted sum of squares as the *number of positive (resp. negative) weights*.
Under `0 < a`, `0 < b`, `4 < a*b`:

* `titsW a b 0 = 2b > 0`,
* `titsW a b 1 = a(4 − ab)/2 < 0`,

so the positive-weight set is `{0}` and the negative-weight set is `{1}`, each of `ncard` 1.
Hence `sigPos = 1` and `sigNeg = 1`.

## Where it was easy and where it was not

* The only real work is the `LinearEquiv` `shear c` and the single algebraic identity
  `weightedSumSquares_shear_titsW`, discharged by `simp only [...]`, `push_cast`, `ring`.
* API gotchas worth knowing (`sigPos` lives at the *root* of `Mathlib.LinearAlgebra.QuadraticForm.Signature`,
  but everything about it lives in `namespace QuadraticForm`):
  * `sigPos`, `sigNeg` — root-level; `QuadraticForm.sigPos` does **not** exist, so dot notation
    `(titsQF a b).sigPos` fails; the frozen statement's bare `sigPos (titsQF a b)` is the right form.
  * `QuadraticForm.sigPos_of_equiv_weightedSumSquares`, `QuadraticForm.sigNeg_of_equiv_weightedSumSquares`,
    `QuadraticForm.sigPos_weightedSumSquares`, `QuadraticForm.sigNeg_weightedSumSquares`,
    `QuadraticForm.sigPos_add_finrank_le_of_nonpos`, `QuadraticForm.sigPos_add_sigNeg_add_radical`.
  * `Equivalent` and `IsometryEquiv` are `QuadraticMap.Equivalent` / `QuadraticMap.IsometryEquiv`;
    `weightedSumSquares` is `QuadraticMap.weightedSumSquares`.
  * `IsometryEquiv.map_app' : ∀ m, Q₂ (f m) = Q₁ m` — the *new* form on the *image*; getting this
    direction backwards is the natural mistake.
  * `QuadraticMap.weightedSumSquares_apply : weightedSumSquares 𝕜 w x = ∑ i, w i • (x i)^2`.
* Reusable pieces for other targets: `shear` (a linear equivalence), `titsW`, and the identity
  `weightedSumSquares_shear_titsW`, which is precisely the diagonalisation of the Tits form; the
  same completed-square identity gives `tits_positive_definite` (`ab ≤ 3` → both weights positive),
  `tits_semidefinite_at_four` (weights `2b > 0`, `0`), and `tits_negative_above_four`.
