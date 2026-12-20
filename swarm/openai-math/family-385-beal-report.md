# Report: family 385 — Beal / powerful progressions

Full exposition and source citations: [paper.md](paper.md).

- Inspected `docs/385.md`, both comparators, the arithmetic interfaces, the main assembly, and the analytic/signature dependency chain at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`.
- The completed `B/Main.lean:31-44` proves that every positive-natural Beal solution with exponents at least three has a common prime divisor.
- `B/GCD.lean:33-47` converts this to exactly the comparator’s `1 < Finset.gcd {A, B, C} id` statement.
- `B/FermatLastTheorem.lean:32-38` derives Mathlib’s `FermatLastTheorem` by reducing to coprime bases and applying Beal with equal exponents.
- The proof reduces exponents to four or odd primes, sorts them, and exhausts signatures using the bulk Pair case, TwoCubes, Edwards, and Mordell/Klein exclusions, together with `(3,3,3)`, `(3,3,4)`, and `(3,4,4)`.
- The analytic engine is `Spectral.inequality`; combined with `localBridge`, it yields a cyclic global height inequality and then RationalBounds, DegreeSix, and DegreeTwelve.
- Fifteen high-level load-bearing files and twenty spine declarations are documented with exact statements or faithful paraphrases and file:line references.
- Actual tree size is **655 Lean files / 98,128 lines**, not the prompt’s 67 entries; `Main.lean` reaches 653 Beal modules including itself.
- Whole-word scans across the Beal tree found zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or `run_tac` tokens. Each comparator has one intentional `sorry`.
- Both comparator JSON configurations permit only `propext`, `Quot.sound`, and `Classical.choice`; `formalization.yaml:1212-1214,1552-1554` points to the two completed endpoints.
- **Audit limitation:** 43 directly referenced OAI support modules are absent from the sparse checkout. Their contents and transitive dependencies were not audited.
- No build/comparator or `#print axioms` run was performed: the repository pins Lean 4.34.1, the available executable is 4.35.0, and a whole-repository build was ruled out by the brief.
- Python/NumPy/SymPy generated some certificate data, but finite checks in the source use kernel reduction, `decide +kernel`, and generated proof terms rather than `native_decide`.
- The comparator matches Beal’s usual positive-integer statement; FLT is a corollary, not an independent Wiles–Taylor formalization.
- `docs/385.md:14` explicitly says the Lean Beal proof differs from the first paper and that the other three papers’ main results are not covered. No powerful-progressions endpoint should be claimed.
- Weakest reading points are the custom analytic vocabulary, essential finite certificate chains (including 936 Mordell pieces), and the incomplete sparse dependency snapshot.
