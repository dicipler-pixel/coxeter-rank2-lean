# Papers built from the openai/math Lean bones

Two single-member swarms read the sparse openai/math checkout (commit `25d68c0`, 20 Dec 2026,
under `.ultramath/openai-math/`, gitignored) and built an exposition of each of the two newest
families from the Lean definitions and theorems that exist there.

| file | family | swarm | status |
|---|---|---|---|
| `family-385-beal-paper.md` | 385 — Beal's conjecture and powerful progressions (14 Dec 2026) | `smxvmkfaq`, kimi-k3.1-pro | submitted, accepted |
| `family-386-bsd-paper.md` | 386 — BSD rank conjecture and Tate–Shafarevich (19 Dec 2026) | `smxvmkf84`, deepseek-v4.1-flash | **exhausted without submitting**; the 1,820-line paper was on disk and is salvaged here |

Both are source-based expositions, not new proofs and not reports of a build: the repository pins
Lean 4.34.1 and the VM has 4.35.0, so no compilation was attempted.

What was checked here after the reports came in: the Beal tree is 655 `.lean` files / 98,128 lines
with 0 files containing `sorry`/`admit`/`native_decide`/`axiom`; the BSD tree is 11,816 files /
2,116,181 lines, also 0 files with `sorry`, an `axiom` declaration, or `native_decide`. In both
families the comparator files are the only `sorry` (their statement is a placeholder).

Caveats both papers flag: the sparse checkout is incomplete (the Beal paper names 43 directly
referenced support modules that are outside it; the BSD paper says the ShaFiniteness / ShaAV trees
were read through `git show` rather than checked out), so neither audit closes the dependency
cone; and no `#print axioms` or build was run.
