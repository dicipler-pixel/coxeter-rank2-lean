# Radical of the rank-two Tits form at `a*b = 4` — proof (member m1, direction d3: inertia/signature)

File: `Submission.lean` (namespace `OperatorFirst.CoxeterRankTwo`, `import Targets` only).
Verified with `lean` 4.33.1 and `scripts/gate.py --partial`: **PASS** (banned tokens, statement
parity, compile, kernel replay, axiom audit, false controls).

## 0. Setting

`Q := titsQF (a:ℤ) (b:ℤ) : QuadraticForm ℝ (Fin 2 → ℝ)`, with `Q v = titsForm a b (v 0) (v 1)`
(`titsQF_apply`). Throughout `a b : ℕ`, `1 ≤ a`, `1 ≤ b`, `a*b = 4`; then
`h : (a:ℝ)*(b:ℝ) = 4` (`cast_mul_eq`) and `0 < (b:ℝ)`.

## 1. Two scalar identities for `titsForm`

* `titsForm_one_zero`: `titsForm a b 1 0 = 2b`.
* `titsForm_shift`: `titsForm a b (a+x) (2+y) = titsForm a b x y + 2a(4 - ab)(1+y)`
  (`simp only [titsForm]; push_cast; ring` — a polynomial identity).

Specialising the second at `x = y = 0` and `ab = 4` gives `titsForm_at_ab`:
`titsForm a b a 2 = 2a(4 - ab) = 0`. In vector form: `Q (a,2) = 0` (`titsQF_at_ab`) and
`Q ((a,2) + v) = Q v` for every `v` (`titsQF_shift`).

## 2. `(a,2)` is in the radical

`QuadraticMap.mem_radical_iff'` characterises `m ∈ QuadraticMap.radical Q` as
`Q m = 0 ∧ ∀ n, Q (m + n) = Q n`, which is exactly §1. So `![(a:ℝ),2] ∈ QuadraticMap.radical Q`
(`mem_radical_at_four`), and `ℝ ∙ ![(a:ℝ),2] ≤ QuadraticMap.radical Q`. Also
`![(a:ℝ),2] ≠ 0` (second coordinate is `2`).

## 3. `sigPos Q = 1` from the two lines

* `Q(e₀) = 2b > 0` (`e₀ = ![1,0]`), and `Q(t • e₀) = t²·Q(e₀) > 0` for `t ≠ 0`, i.e. `Q` is
  positive definite on the line `ℝ ∙ e₀` (`posDef_span_of_pos`). Then
  `le_sigPos_of_posDef` gives `1 = finrank (ℝ ∙ e₀) ≤ sigPos Q` (`one_le_sigPos`).
* `Q(a,2) = 0`, and `Q(t • (a,2)) = t²·Q(a,2) = 0 ≤ 0`, so `Q ≤ 0` on the line `ℝ ∙ (a,2)`
  (`nonpos_span_of_nonpos`). Then `QuadraticForm.sigPos_add_finrank_le_of_nonpos` gives
  `sigPos Q + 1 ≤ finrank (Fin 2 → ℝ) = 2`, i.e. `sigPos Q ≤ 1` (`sigPos_le_one`).

Hence `sigPos Q = 1`.

## 4. Finrank of the radical

The radical contains the nonzero vector `(a,2)`, so it is a nontrivial `ℝ`-module and
`0 < finrank (radical Q)` (`finrank_radical_pos`, from `Module.finrank_pos`).
Sylvester's inertia identity `QuadraticForm.sigPos_add_sigNeg_add_radical` reads
`sigPos Q + sigNeg Q + finrank (radical Q) = finrank (Fin 2 → ℝ)`, i.e. after §3
`1 + sigNeg Q + finrank (radical Q) = 2` with `0 < finrank (radical Q)`; `omega` concludes
`finrank (radical Q) = 1` (and `sigNeg Q = 0`).

## 5. The radical is exactly the line `ℝ ∙ (a,2)`

`ℝ ∙ (a,2) ≤ radical Q` by §2 and both sides have `ℝ`-finrank `1`
(`finrank_span_singleton`, §4), so `Submodule.eq_of_le_of_finrank_eq` gives
`radical Q = ℝ ∙ ![(a:ℝ),2]`.

## 6. A second, inertia-free proof of the finrank statement

`tits_radical_finrank_at_four_dimcount`: the radical is not `⊥` (§4) and not `⊤`
(`radical_ne_top`: if it were `⊤` then `Q e₀ = 2b > 0` would have to vanish). Since
`finrank (Fin 2 → ℝ) = 2`, `Submodule.finrank_lt` gives `finrank (radical Q) < 2`, and `omega`
closes. This proof uses no signature theory at all; it is kept in the file so the finrank
statement does not rest on the inertia identity.

## Notes

* Independence: only `Targets` is imported; `RankTwoClassification.lean` was never opened, and
  nothing from the library's proofs (`tits_semidefinite_at_four`, `tits_radical_at_four`, ...) is
  used. Every ingredient above is either a Mathlib lemma or proved here.
* The second target is stated with `![(a : ℝ), 2]`. The task text renders it `[(a : ℝ), 2]`, which
  does not elaborate as `Fin 2 → ℝ` in this toolchain (it is a `List`); the repository's own frozen
  copy of the statement (verification/build/Statements.lean) spells it `![(a : ℝ), 2]`, which is
  what is used, so the statement is literally the intended one.
* `swarm/Statements.lean` in the repository currently freezes only the finrank target, so the gate
  reports the span target as an *extra* declaration — it is still compiled, kernel-replayed and
  axiom-audited (no axioms beyond `propext`, `Classical.choice`, `Quot.sound`).
