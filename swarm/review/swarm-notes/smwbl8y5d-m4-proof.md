# The radical of the rank-two Tits form at `a*b = 4`, by coordinates

Member `m4`, swarm `smwbl8y5d`. Direction: direct coordinate computation (route (d) of the task,
with the radical-vs-polar-kernel identity used only to translate membership into pointwise
vanishing).

Deliverable: `Submission.lean` (this directory). Gate:
`python3 $REPO/scripts/gate.py --submission .ultramath/smwbl8y5d/m4/Submission.lean --partial`
prints **PASS** (banned tokens ok, statement parity ok, compile ok, kernel replay ok, axiom audit ok,
false controls ok). Axioms of both targets: `{propext, Classical.choice, Quot.sound}`.
`RankTwoClassification.lean` was not opened.

## Objects

`titsQF a b` is the quadratic form of the symmetric matrix `!![2b, -ab; -ab, 2a]`,

  `titsQF a b v = titsForm a b (v 0) (v 1) = 2b x² - 2ab xy + 2a y²`,  `x = v 0`, `y = v 1`,

and `titsBilin a b (x,y) (x',y') = 2b xx' - ab(xy' + yx') + 2a yy'`.

## Step 1 — the polar form in coordinates

`QuadraticMap.polar Q u v = Q(u+v) - Qu - Qv`, so for `Q = titsQF a b` the mixed terms of the
three evaluations give

  `polarBilin (titsQF a b) u v = 2 * titsBilin a b (u 0, u 1) (v 0, v 1)`.

Note the factor `2`: `titsBilin` is the bilinear form of
`Q(u+v) = Qu + Qv + B(u,v)`, not the polar form. (In the library's own terms
`titsBilin v v = titsForm v`, and `polar v v = 2 Q v`.) In Lean this is one `ring` after
`titsQF_apply`. The factor is irrelevant for a kernel, but the identity has to be stated with it or
the rewrite fails.

Since `2` is invertible in `ℝ`, `QuadraticMap.radical_eq_ker_polarBilin` gives

  `(titsQF a b).radical = ker (polarBilin (titsQF a b))`,

i.e. `v` is in the radical exactly when `titsBilin a b (v 0, v 1) w = 0` for every `w`.
(For the forward inclusion the weaker `QuadraticMap.radical_le_ker_polarBilin` is used instead, so
that direction does not even need `Invertible 2`.)

## Step 2 — `(a, 2)` is in the radical when `a*b = 4`

Expanding,

  `titsBilin a b ((a,2), (x,y)) = 2ab x - ab(ay + 2x) + 4a y = a y (4 - ab)`.

With `ab = 4` this is zero for every `(x,y)`. Hence the line spanned by `(a,2)` lies in the radical
(`Submodule.span_singleton_le_iff_mem`). Note `(a,2) ≠ 0` always, because its second coordinate is
`2` — no hypothesis on `a` is needed for that.

## Step 3 — every radical vector is a multiple of `(a, 2)`

Only the pairing with `(1, 0)` is needed:

  `titsBilin a b ((x,y), (1,0)) = 2b x - ab y = b (2x - a y)`.

If `(x,y)` is in the radical this is `0`, and `b ≥ 1` gives `2x = a y`, i.e.
`x = (y/2) * a` and `y = (y/2) * 2`. So `(x, y) = (y/2) • (a, 2)` and
`radical ≤ ℝ ∙ (a,2)` by `Submodule.mem_span_singleton`. This step uses neither `a*b = 4` nor
`1 ≤ a`.

## Step 4 — the two frozen targets

* `tits_radical_eq_span_at_four` is `le_antisymm` of steps 2 and 3.
* `tits_radical_finrank_at_four` rewrites with that equality and applies
  `finrank_span_singleton` to the nonzero vector `(a,2)`, giving `finrank ℝ (ℝ ∙ (a,2)) = 1`.

The dimension statement is therefore obtained without the inertia identity: no `sigPos`, `sigNeg`
or `QuadraticForm.sigPos_add_sigNeg_add_radical` occurs anywhere in the file.

## Where the friction was

1. The polar form is **twice** `titsBilin`, not equal to it (a first statement of Step 1 without
   the factor `2` is simply false; `ring` refuses it).
2. After `fin_cases i : Fin 2`, the index appears as `⟨0, ⋯⟩`, which `simp only
   [Matrix.cons_val_zero]` does *not* reduce — `![a,2] ⟨0,⋯⟩` stays put. Plain `simp` does reduce
   it, so the coordinate goal is closed by `funext i; fin_cases i <;> simp` followed by one
   `linear_combination`.
3. `((a : ℤ) * (b : ℤ) : ℝ) = 4` has to be transported from `a * b = 4` in `ℕ` explicitly
   (`push_cast at h ⊢`), and `(b : ℝ) ≠ 0` from `1 ≤ b` (`exact_mod_cast`), before any
   division by `2` or cancellation of `b`.

## Note on the frozen statements

At the start of this run `$REPO/swarm/Statements.lean` contained both targets; commit `30dfb2a`
(03:59) briefly dropped the span statement (its message calls it "frozen-but-held"); during the
run it was re-added and the file is now at 23 statements, with

```
theorem tits_radical_eq_span_at_four (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * b = 4) :
    QuadraticMap.radical (titsQF (a : ℤ) (b : ℤ)) = ℝ ∙ (![(a : ℝ), 2] : Fin 2 → ℝ)
```

(the task prompt's `[(a : ℝ), 2]` is this `![…]` vector). The gate compares statements up to
whitespace and reports both targets unchanged and covered: `targets covered: 2/23`,
`statement_parity ok`, `compile ok` with `sorry_warnings: 0`, `kernel_replay ok`, `axioms ok`
(`{propext, Classical.choice, Quot.sound}` on both targets), `false_controls ok`, verdict **PASS**.

Everything above is checked under this VM's Lean 4.33.1; the repository pins 4.33.0, so the gate
prints its standard warning that a PASS here is not pin-exact. `#print axioms` was additionally run
directly on `tits_radical_eq_span_at_four`, `tits_radical_finrank_at_four` and
`tits_radical_eq_span_aux`: all three are `{propext, Classical.choice, Quot.sound}`.
