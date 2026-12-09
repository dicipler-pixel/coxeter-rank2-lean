# Period five in the rank-two reflection model — proof note (member m1, direction d4)

Targets (namespace `OperatorFirst.CoxeterRankTwo`, all kernel-checked in `Submission.lean`):

1. `order_five_forces_golden_trace (a b : ℕ) (h : HasExactPeriod (step a b) 5) :
      ((a*b : ℕ) : ℤ)^2 - 3*((a*b : ℕ) : ℤ) + 1 = 0`
2. `no_integral_period_five (a b : ℕ) : ¬ HasExactPeriod (step (a : ℤ) (b : ℤ)) 5`

Gate: `python3 scripts/gate.py --submission .ultramath/smwbpai02/m1/Submission.lean --partial`
prints PASS (banned tokens, statement parity, compile, kernel replay, axioms, false controls all ok;
targets covered 2/25, partial mode).

## Route actually used

Write `T = step a b`, `t = a*b - 2` (so `tr T = t`, `det T = 1`). The library's `step_sq_char`
is *not* available in `Targets`' import closure, so it is reproved here (`simp [step,s1,s2]; ring`).

1. **Fifth iterate, computed.** `step_iter_five` : for all `x y : ℤ`,
   `iter (step a b) 5 (x,y) = (s*((t+1)*x - a*y) - u*x, s*(b*x - y) - u*y)` with
   `s = t^4 - 3*t^2 + 1`, `u = t^3 - 2*t`. (Since `t+1 = a*b-1`, this is the operator identity
   `T^5 = s·T - u·1` in coordinates.) Obtained by unfolding the five applications, then `ring`.
2. **Two coordinates.** `h.1` gives `T^5 v = v` for every `v`.
   * `v = (0,1)`, `T v = (-a,-1)`: second coordinate gives `s + u = -1`.
   * `v = (1,0)`, `T v = (t+1,b)`: first coordinate gives `s*(t+1) = 1 + u`.
3. **The `t = -2` branch dies on its own.** Combining 2: `s*(t+2) = 0`. If `t = -2` then
   `s = 5`, `u = -4`, contradicting `s + u = -1` (`1 ≠ -1`). Hence `s = 0` and (from step 2)
   `u = -1`. No case split on `(a,b) = (0,0)` is needed; that degenerate pair is excluded by the
   same two equations.
4. **Golden relation on `t`.** `s - t*u = -t^2 + 1` (a `ring` identity), so `0 + t = -t^2 + 1`,
   i.e. `t^2 + t - 1 = 0`. Since `((a*b : ℕ) : ℤ) = t + 2`, target 1 is
   `t^2 + t - 1 = 0` (`nlinarith`).
5. **No integral solution.** `N^2 - 3*N + 1 = N*(N-1) - 2*N + 1` and `N*(N-1)` is even
   (`Int.even_mul_pred_self`), so the value is odd, hence nonzero. Applying this to
   `N = ((a*b : ℕ) : ℤ)` refutes target 1's conclusion and proves target 2.

## Notes for the swarm

* `step_sq_char` is in `RankTwoClassification.lean` (which submissions may not read and which
  `Targets` does not import), not in `RankTwoCertificate.lean`; it must be reproved (one line).
* The trace-only variant of direction d4 is unnecessary: the two entrywise evaluations above are
  cheaper than setting up `LinearMap.trace`, and they already kill the `t = -2` branch without the
  `(a,b) = (0,0)` split.
