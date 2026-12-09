# Evidence file for audit of statement 12 (`golden_product_eq_four_cos_sq`)

Statement audited (`swarm/Statements.lean`, T6, no hypotheses, no docstring):

```lean
theorem golden_product_eq_four_cos_sq :
    4 * Real.cos (Real.pi / 5) ^ 2 = (3 + Real.sqrt 5) / 2
```

## 1. Formal check in the active Lean environment

`check12.lean` (this directory) restates the proposition verbatim and proves it, importing only Mathlib:

```
$ TMPDIR=$PWD/.scratch lean check12.lean
'golden_product_eq_four_cos_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(exit 0; the only other output was two `linter.unnecessarySeqFocus` style warnings on my own helper
examples). So the proposition is true with no `sorryAx` in its axiom list, under Mathlib's own
`Real.pi`, `Real.cos`, `Real.sqrt`.

The proof rewrites with Mathlib's `Real.cos_pi_div_five`
(`/opt/mathlib/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean:849`):

```
theorem cos_pi_div_five : cos (π / 5) = (1 + √5) / 4
```

i.e. Mathlib already records the literature value of cos(π/5) that the audit is against, and
statement 12 is its immediate square/multiply-up.

Definitions used, inspected in the installed Mathlib (no definitional trickery):

* `Real.pi` — `Analysis/SpecialFunctions/Trigonometric/Basic.lean:127`,
  `protected noncomputable def pi : ℝ := 2 * Classical.choose exists_cos_eq_zero`, with docstring
  "The number π = 3.14159265... Defined here using choice as twice a zero of cos in [1,2]"; pinned by
  `Real.cos_pi_div_two : cos (π/2) = 0` and the bounds lemmas.
* `Real.cos` — `Analysis/Complex/Trigonometric.lean:79`,
  `nonrec def cos (x : ℝ) : ℝ := (cos x).re` over `Complex.cos z = (exp (z*I) + exp (-z*I))/2`.
* `Real.sqrt` — the nonnegative real square root; `5` and `2` here are `(5:ℝ)`, `(2:ℝ)`, so both
  divisions are real division (no `ℕ`/`ℤ` truncation anywhere).

## 2. Arithmetic check (sympy)

```
4cos^2(pi/5) = 2.618033988749894848204586834365638117720
(3+sqrt5)/2  = 2.618033988749894848204586834365638117720
difference   = 0.e-171          exact difference simplified: 0
phi = (1+sqrt5)/2 = 1.6180339887...   phi^2 = phi+1 = 2.6180339887...
4cos^2(pi/5) - phi^2 = 0        2cos(pi/5) - phi = 0
4cos^2(pi/5) - (2 + 2cos(2pi/5)) = 0
ab := 4cos^2(pi/5) = (3+sqrt5)/2 = 2.6180339887...
ab - 2 = (sqrt5-1)/2 = 2cos(2pi/5)   (exact difference 0)
4 - ab = (5-sqrt5)/2 = 1.3819660112... > 0
ab is not an integer;  2 < ab < 3
```

The last lines are the H₂ consistency check that the statement itself does *not* make: the repo's
`step a b` has trace `a*b - 2` and determinant `1` (matrix `[[ab-1, -a],[b, -1]]`), so an order-5
step would require `ab = 2 + 2cos(2π/5)`, which is the same number `4cos²(π/5) = (3+√5)/2`.

## 3. Literature checks (quotes fetched 2026-xx-xx from the URLs given)

### (a) Exact value of cos(π/5) — Wikipedia, "Exact trigonometric values"

URL: https://en.wikipedia.org/wiki/Exact_trigonometric_values (raw wikitext, `action=raw`,
saved at `.scratch/etv.wiki`).

* Table "Common angles", row π/5 = 36°, cosine column: `<math>\frac{\sqrt5 + 1} {4}</math>`
  (raw lines 54-58).
* Section 4.3 "18°, 36°, 54°, and 72°", raw line 123: "Then
  `cos(36°) = (√5+1)/4 = φ/2`, where φ is the golden ratio." (also derives it from the regular
  pentagon / Ptolemy, raw lines 125-129).

### (b) Golden ratio — Wikipedia, "Golden ratio"

URL: https://en.wikipedia.org/wiki/Golden_ratio (raw wikitext, saved at `.scratch/gr.wiki`).

* Lead (raw line 17): "φ satisfies the quadratic equation φ² = φ + 1".
* Raw lines 40, 118: "φ + 1 = φ²", "φ² = φ + 1 = 2.618033...".
* Section "Pentagonal symmetry system / Pentagon and pentagram" (raw lines 307-313):
  `φ = 2cos(π/5) = 2cos 36°`.

Combining (a) and (b): `4cos²(π/5) = (2cos 36°)² = φ² = φ + 1 = (1+√5)/2 + 1 = (3+√5)/2`, which is
exactly the statement.

### (c) The H₂ = I₂(5) context

* Wikipedia, "Coxeter group" (raw wikitext at `.scratch/cg.wiki`), § "Finite Coxeter groups",
  footnote on naming: "`H₂ ≅ I₂(5)`"; and the list of finite connected-diagram groups includes the
  family `I₂(p)`, `p ≥ 5`, and the exceptional `H₃`, `H₄`.
* Magma Handbook, chapter "Finite and Affine Coxeter Groups",
  https://magma.maths.usyd.edu.au/magma/handbook/text/1180 (saved at `.scratch/magma.html`;
  fetched with `curl`, since a bare fetch returns 401):
  - "The only irreducible noncrystallographic finite Coxeter groups are H3, H4 and I2(m) for m = 5
    and m > 6."
  - `CartanMatrix` documentation: "By default, the crystallographic matrix is returned for
    crystallographic types; otherwise the Cartan matrix with `c_ij = -4cos²(π/m_ij)`, `c_ji = -1`
    when `m_ij ≠ 2` and `i < j` is returned. If the `Symmetric` flag is set `true`, the symmetric
    Cartan matrix with `c_ij = c_ji = -2cos(π/m_ij)` is returned."

  At `m = 5` both conventions give off-diagonal magnitudes whose product is
  `4cos²(π/5) = (3+√5)/2`: `4cos²(π/5)·1` in the default convention, `(2cos(π/5))² = φ²` in the
  symmetric one. So `4cos²(π/5)` is literally the standard formula for the H₂ Cartan entry, and
  the statement's LHS is that formula specialised to `m = 5`.

## 4. Not verified

* Humphreys, *Reflection Groups and Coxeter Groups*, Ch. 1 §1.1 / Ch. 2 §2.4 (`I₂(m)`, product of
  the two simple reflections is a rotation through `2π/m`), and Ch. 6 (crystallographic `⇒`
  `m ∈ {2,3,4,6}` for `I₂(m)`): **from memory, not verified** — I did not open the book. The
  crystallographic-restriction half is instead supported by the Magma Handbook quote above, and the
  rotation/trace statement by the explicit `2×2` computation in §2.
