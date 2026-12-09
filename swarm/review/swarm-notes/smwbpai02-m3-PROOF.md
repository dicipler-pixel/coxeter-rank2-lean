# `I₂(5)` is not crystallographic — a modulus-4 obstruction

Targets: `order_five_forces_golden_trace`, `no_integral_period_five`
(`import Targets`, namespace `OperatorFirst.CoxeterRankTwo`).
File: `Submission.lean` (compiles; `scripts/gate.py --partial` prints PASS).

## The observation

`step a b` is linear with coordinate formula

  `step a b (x, y) = ((a*b - 1) * x - a * y, b * x - y)`,

so its matrix is `A = !![a*b - 1, -a; b, -1]` and `det A = 1`.

**Key point: `iter (step a b) 5 = id` is not merely restrictive, it is impossible over `ℤ`.**
Reduce mod 4. The reduced step `step4 a b` on `(ZMod 4)²` is again given by the same
formula, and reduction commutes with the step and hence with iteration
(`red_step`, `red_iter`, both by induction / coordinate computation). So `T^5 = id`
over `ℤ` would give `F^5 = id` on the 16-element set `(ZMod 4)²`, where
`F = step4 (a mod 4) (b mod 4)`.

Now check all 16 residue pairs `(a, b) ∈ (ZMod 4)²`: none of them makes `F^5` the
identity (`step4_not_five`, discharged by `decide`; independently confirmed by a
brute-force script over `(ZMod 4)²`). The structural reason: `F^5 = id` forces `F = 1`
because `|GL₂(ℤ/4)| = 96` has no factor `5`; then `a ≡ b ≡ 0 (mod 4)` and yet
`a*b - 1 ≡ 1 (mod 4)` requires `a*b ≡ 2 (mod 4)` — impossible.

Hence `step_not_five : ∀ a b : ℤ, ¬ ∀ v, iter (step a b) 5 v = v`.

## Consequences for the two targets

* `no_integral_period_five`: the first conjunct of `HasExactPeriod` is already
  refutable, so the whole conjunction is.
* `order_five_forces_golden_trace`: its hypothesis implies the refuted conjunct, so
  the implication holds vacuously.

Both statements are therefore established, but *not* by deriving
`(a*b)² - 3(a*b) + 1 = 0` from an assumed period: that equation is vacuous here.
The integrality obstruction `t² + t - 1 = 0` (equivalently `t^4 - 3t² + 1 = 0` for
`t = a*b - 2`) is what the other members' routes exhibit directly; this route only
needs that no integer solution exists.

## Verification

* `lean -o Submission.olean Submission.lean` — no errors, no `sorry`.
* `python3 scripts/gate.py --submission .../Submission.lean --partial` —
  `verdict: PASS` (banned_tokens, statement_parity, compile, kernel_replay, axioms,
  false_controls all ok; 2/25 targets, partial allowed).
* No `sorry`/`admit`/`native_decide`/`axiom`/`unsafe`/`opaque`/`maxHeartbeats`;
  `decide +revert` is kernel-checked and the axiom audit is clean.
