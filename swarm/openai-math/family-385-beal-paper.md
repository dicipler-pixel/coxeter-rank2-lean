# Beal’s conjecture: the proof exposed by the Lean bones

**Family 385, 14 December 2026.**  
**Source snapshot:** `openai/math` commit `25d68c071b4859f800ddbe07a3d51f37830104d2`.

This is a source-based exposition, not a new proof and not a report of a fresh build. Paths below are relative to the checkout’s `lean/` directory. I abbreviate `OAI/NumberTheory/Beal/` as **`B/`** and `ComparatorChallenges/` as **`C/`**. Lean snippets are copied exactly unless explicitly labelled a paraphrase.

## 1. The result

### 1.1 The Beal comparator

The comparator defines the target proposition at `C/Beal.lean:22-24`:

```lean
def bealConjecture : Prop := ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id
```

Its challenge theorem is deliberately only a placeholder (`C/Beal.lean:26-27`):

```lean
theorem beal_conjecture : bealConjecture := by
  sorry
```

In English: for nonzero natural numbers $A,B,C$ and natural exponents $x,y,z>2$,
$$A^x+B^y=C^z\quad\Longrightarrow\quad \gcd(A,B,C)>1.$$
Because $A$ is nonzero, this is equivalent to the existence of a prime dividing all three bases. The comparator therefore really is Beal’s conjecture in its usual positive-integer formulation, rather than a coprime-bases-only or asymptotic weakening.

### 1.2 The completed common-prime and gcd declarations

The substantive endpoint is stronger syntactically, though mathematically equivalent under the hypotheses. `B/Main.lean:31-35` states:

```lean
theorem conjecture :
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
    3 ≤ x → 3 ≤ y → 3 ≤ z →
    a ^ x + b ^ y = c ^ z →
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c
```

The completed comparator-shaped file repeats exactly the same `bealConjecture` definition at `B/GCD.lean:33-35` and declares the proof at `B/GCD.lean:38`:

```lean
theorem beal_conjecture : bealConjecture
```

The translation (`B/GCD.lean:39-47`) applies `Main.conjecture`, proves that the resulting prime divides `Finset.gcd {A, B, C} id` using `Finset.dvd_gcd_iff`, observes that the gcd is nonzero because $A\ne0$, and concludes $p>1$ and $p\mid\gcd(A,B,C)$. Thus $1<\gcd(A,B,C)$. The nonzero-base condition is used here; no additional coprimality hypothesis is smuggled into the target.

### 1.3 Fermat’s Last Theorem comparator

`C/FermatLastTheorem.lean:22-23` states exactly:

```lean
theorem fermatLastTheorem : FermatLastTheorem := by
  sorry
```

Here `FermatLastTheorem` is the imported Mathlib predicate, not a new family-specific definition. As the scope note puts it (`docs/385.md:12`), this says that $a^n+b^n=c^n$ has no positive-natural solution for any integer $n\ge3$.

The completed declaration is `B/FermatLastTheorem.lean:32`:

```lean
theorem fermatLastTheorem : FermatLastTheorem
```

Its proof (`B/FermatLastTheorem.lean:33-38`) first invokes Mathlib’s reduction `fermatLastTheoremWith_of_fermatLastTheoremWith_coprime`, so it suffices to treat coprime bases. It then applies the completed Beal theorem with all three exponents equal to $n$. Coprimality makes the finset gcd equal to $1$, contradicting Beal’s conclusion $1<\gcd$. This is a derivation of FLT **from** the formalized Beal theorem, not an independent formalization of the Wiles–Taylor argument.

## 2. Architecture

### 2.1 Size and shape of the checkout

The prompt’s “67 entries” does not describe the tree visible at this commit. A recursive filesystem count gives:

- **655 `.lean` files** below `B/`;
- **98,128 lines** in those files;
- **693 filesystem entries below the root**: 655 files and 38 directories (39 directories including the root).

Parsing internal `import` lines gives a Beal-module import closure of **653 files including `Main.lean` itself**; only the downstream `GCD.lean` and `FermatLastTheorem.lean` wrappers are not needed by `Main`. Conversely, the comparator-shaped FLT wrapper reaches all 655 Beal files. These figures describe the actual snapshot and should replace the outdated count when citing the architecture.

The main skeleton is:

```text
Mathlib and other OAI arithmetic/tensor modules
        │
        ├─ PrimeEstimate, Cone, Bose, Profile, Gauss, Degree,
        │  Sensor, Jets, Calibration, WindowPrice, NeutralSubstitution
        │                    │
        │                    ▼
        │       SpectralBound.Inequality : SpectralInequality
        │                    │
        └─ Cyclic.LocalEstimate : LocalBridge
                             │
                  global_of_spectral (Cyclic.Bridge)
                             │
                        Global Shape.Local
                             │
          ┌──────────────────┼───────────────────┐
          ▼                  ▼                   ▼
   RationalBounds        DegreeSix          DegreeTwelve
          └──────────────────┼───────────────────┘
                             │
          ┌──────────────────┼───────────────────┬──────────────┐
          ▼                  ▼                   ▼              ▼
      Pair.exclude       exclude33k        exclude345    exclude34 + finite347
          │                  │                   │              │
          └──────────────────┴───────────────────┴──────────────┘
                             │
        SmallSignatures → Signatures.conjecture_of_signature_families
                             │
                       Main.conjecture
                             │
                      GCD.beal_conjecture
                             │
                         FLT endpoint
```

### 2.2 Fifteen high-level, load-bearing modules

The basic arithmetic interfaces `PrimitiveSum.lean` and `ReducedPowers.lean`, the small-signature file, and the three final wrappers are discussed separately below. The following 15 files form the high-level proof skeleton.

| File | Contribution and immediate consumers |
|---|---|
| `B/Spectral.lean` | Defines flags, spectral inputs, their bound, and the universal `SpectralInequality` interface (`:21-131`). |
| `B/SpectralBound/Inequality.lean` | Proves that interface, assembling the analytic and prime-estimate packages (`:21-31`). |
| `B/Cyclic/Global.lean` | Defines `Global`, the abstract local-to-global height inequality (`:38-59`). |
| `B/Cyclic/LocalBridge.lean` | Defines the credible-flag/local-height bridge required by that inequality (`:37-49`). |
| `B/Cyclic/LocalEstimate.lean` | Proves `localBridge` by analyzing inactive, active, and light local cases (`:88-104`). |
| `B/Cyclic/Bridge.lean` | Combines spectral and local bridges to prove `Global Shape.Local` (`:35-67`). |
| `B/Cyclic/Rational.lean` | Specializes the global inequality to the three rational-height bounds (`:179-189`). |
| `B/Cyclic/DegreeSixBound.lean` | Establishes `DegreeSix`, including its archimedean and local estimates (`:316-349`). |
| `B/Cyclic/DegreeTwelveEstimate.lean` | Establishes all three `DegreeTwelve` bounds (`:45-60`). |
| `B/Pair.lean` | Handles the bulk signatures $i\ge4$ or $j\ge5$ (`:220-231`). |
| `B/TwoCubes/Main.lean` | Handles $(3,3,k)$ for prime $k\ge5$ (`:25-42`). |
| `B/Edwards/Main.lean` | Handles $(3,4,5)$ by descent and a finite search (`:15-20`). |
| `B/Mordell/Signature34.lean` | Reduces $(3,4,k)$, $k\ge7$, to $(3,4,7)$ or to a compiled finite exclusion (`:93-142`). |
| `B/Klein/Signature347.lean` | Supplies the finite $(3,4,7)$ height exclusion (`:18-23`). |
| `B/Signatures.lean` | Shrinks exponents, sorts them, and performs the exhaustive signature split (`:6-81`). |

The completed chain then consists of `B/Main.lean:31-44`, `B/GCD.lean:33-47`, and `B/FermatLastTheorem.lean:32-38`.

### 2.3 Inside the spectral assembly

The short body of `SpectralBound.Inequality` is the best index to the large analytic subsystem. At `B/SpectralBound/Inequality.lean:21-31` it performs the following steps:

1. Installs cone-cost laws (`Cone.costs`, `B/Cone.lean:10-40`).
2. Constructs Bose and universal-Bose data (`B/Bose/Existence.lean:15-20`).
3. Constructs profile rules (`B/Profile/Existence.lean:10`) and the degree-penalty theory (`B/Degree/Penalty.lean:68`).
4. Obtains a `WindowPrice.System K` from Gaussian existence and the sensor formula (`B/WindowPrice/Existence.lean:12-21`; the inputs are at `B/Gauss/Existence.lean:111-114` and `B/Sensor/Main.lean:17-20`).
5. Builds the local jet API (`B/JetBounds/LocalJets.lean:16-27`).
6. Uses the prime-number-estimate package `PrimeEstimate.result` (`B/PrimeEstimate/Main.lean:219-230`) in `NeutralSubstitution.rule` (`B/NeutralSubstitution.lean:44-45`), obtaining a warm-comparison source (`B/SpectralBound/WarmComparisons.lean:99-102`).
7. Closes the bound with that prime estimate, the warm source, and calibration (`B/SpectralBound/GlobalEstimate.lean:99-109`; `B/Calibration/Calibrate.lean:22-28`).

`PrimeEstimate/Main.lean:9-27` is unusually helpful as documentation: it identifies a classical de la Vallée Poussin error term, Laplace/contour machinery, a zero-free strip, desmoothing, and deductions about prime sums and primes in short intervals. This is a substantial formalized analytic input, not a black-box assumption in the statement of `SpectralInequality`.

## 3. Proof spine

The following 20 declarations or definition groups are the shortest route from arithmetic to the endpoint. Long interfaces are paraphrased only where reproducing all their fields would obscure the argument.

### 1. Primitive sums (`B/PrimitiveSum.lean:16-23`)

```lean
structure PrimitiveSum (a b c : ℕ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  ab : a.Coprime b
  bc : b.Coprime c
  ac : a.Coprime c
  eqn : a = b+c ∨ b = a+c ∨ c = a+b
```

This packages three positive, pairwise-coprime summands, any one of which may be the sum of the other two. The disjunction is essential: sorting exponents changes which power plays the role of $c$ in $a+b=c$.

### 2. Powerful numbers and logarithmic height (`B/PrimitiveSum.lean:25-28`)

```lean
def Full (k n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → k ≤ n.factorization p

def logHt (a b c : ℕ) : ℝ := log (max a (max b c) : ℕ)
```

`Full k n` says every prime divisor occurs with multiplicity at least $k$. For positive $a$, `Full.pow` proves `Full k (a^k)` (`:35-39`). The height is the logarithm of the largest of the three summands. These definitions explain the term “powerful” in the bounds; they do not by themselves formalize the paper on gaps in powerful progressions.

### 3. Reduced exponents and exclusions (`B/ReducedPowers.lean:10-14`)

```lean
def Exclude (i j k : ℕ) : Prop :=
  ∀ ⦃a b c : ℕ⦄, ¬PrimitiveSum (a^i) (b^j) (c^k)

/-- An exponent is reduced if it is an odd prime or four. -/
def ReducedExponent (i : ℕ) : Prop := 3 ≤ i ∧ (i.Prime ∨ i = 4)
```

Thus `Exclude i j k` excludes the equation in **all three sum configurations** encoded by `PrimitiveSum.eqn`, not merely $a^i+b^j=c^k$ in the displayed order. The exponent two is ruled out by $i\ge3$, so a reduced exponent is $4$ or an odd prime.

### 4. Exponent shrinking (`B/Signatures.lean:6-13`)

```lean
private lemma shrink (a : ℕ) {x : ℕ} (hx : 3 ≤ x) :
    ∃ i b : ℕ, ReducedExponent i ∧ a^x = b^i
```

For $x\ge3$, either $4\mid x$ or an odd prime divides $x$. Writing $x=qi$ gives $a^x=(a^q)^i$. Consequently, it suffices to exclude primitive sums with reduced exponents.

### 5. Reduction to sorted exclusions (`B/Signatures.lean:17-50`)

The exact input to `conjecture_of_sorted_exclusions` is

```lean
(H : ∀ i j k, ReducedExponent i → ReducedExponent j → ReducedExponent k →
  i ≤ j → j ≤ k → Exclude i j k)
```

and its conclusion is the common-prime form of Beal displayed in §1.2. If no common prime exists, equation and prime divisibility show that the three powers are pairwise coprime (`:25-35`). After shrinking all three exponents, the six permutation lemmas for `PrimitiveSum` put them in sorted order (`:36-50`). This is the proof’s central logical reduction.

### 6. The spectral predicate (`B/Spectral.lean:121-131`)

For a spectral input `s`, its bound is exactly

```lean
def Bound : Prop :=
  ∑ᶠ v, v.place.weight *
    ((s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v) ≤
  s.band.width * (s.j + 2 * s.band.len + 4 * theta s.band)
```

and the theorem interface is

```lean
def SpectralInequality : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (s : Input K), s.Bound
```

In words, a finite-place weighted sum of local gains, height corrections, and flag penalties is bounded by band width times a global matrix/embedding term plus two explicit band-error terms. A band has logarithmic length $\log(hi/lo)$ and reciprocal width $lo^{-1}-hi^{-1}$ (`B/Band.lean:47-60`). The detailed definitions of $j,S,\delta,\psi,\theta$ occupy `B/Spectral.lean:57-124`; retaining them as an interface is what keeps the arithmetic descent files independent of the analytic construction.

### 7. Proof of the spectral interface (`B/SpectralBound/Inequality.lean:21`)

```lean
public theorem inequality : SpectralInequality
```

This is the analytic engine. Its assembly is expanded in §2.3. It takes an arbitrary spectral input over a Galois, totally complex number field and produces the bound above.

### 8. The local bridge (`B/Cyclic/LocalEstimate.lean:88`)

```lean
theorem localBridge : LocalBridge
```

The `LocalBridge` interface (`B/Cyclic/LocalBridge.lean:37-49`) requires, at a square or hexagonal cyclotomic root and for each local inactive/active/light estimate, a bound on the height correction and a credible unimodular flag with the required pivot, cross, and jet properties. The proof dispatches those three constructors and uses the local slope/target-row analysis (`B/Cyclic/LocalEstimate.lean:89-104`).

### 9. Spectral plus local implies global (`B/Cyclic/Bridge.lean:35-36`)

```lean
public theorem global_of_spectral (hsi : SpectralInequality) (hlb : LocalBridge) :
    Global Shape.Local
```

The target `Global` inequality, under its finite-envelope, archimedean, and local hypotheses, ends as follows (`B/Cyclic/Global.lean:57-59`):

```lean
9 + primeSum cap ≤ A →
  primeSum g ≤
    A + s.delta + max 0 (log ((s.n : ℝ) * R.card / 2) + budget q)
```

The proof moves finitely many algebraic numbers into a finite Galois number field, chooses roots and a cyclic frame, and applies the spectral field bound through the local bridge (`B/Cyclic/Bridge.lean:37-66`).

### 10. Rational-height bounds (`B/Cyclic/RationalBounds.lean:14-25`; `B/Cyclic/Rational.lean:179`)

`RationalBounds` packages exactly three consequences:

```lean
structure RationalBounds : Prop where
  c4_lt {T U V : ℕ} :
    PrimitiveSum T U V → Full 4 T → Full 4 U → Full 4 V →
    max T (max U V) < 2^74
  c6 {T U V : ℕ} :
    PrimitiveSum T U V → Full 3 T → Full 5 U → Full 6 V →
    0.40026 * log T ≤
      log ((U : ℝ) ^ ((1:ℝ)/3) + (V : ℝ) ^ ((1:ℝ)/3)) + 3.002 + log U / 30

  c3_lt {T U V : ℕ} :
    PrimitiveSum T U V → Full 7 T → Full 3 U → Full 3 V →
    max U V ≤ 2*T → max T (max U V) < 2^112
```

The constructor is exactly `public theorem rationalBounds (global : Global Shape.Local) : RationalBounds` (`B/Cyclic/Rational.lean:179`). The proofs use finite-place factorization weights and archimedean square-root or real-power estimates (`:67-175`).

### 11. Degree-six package (`B/Cyclic/DegreeSix.lean:25-29`; `B/Cyclic/DegreeSixBound.lean:316`)

```lean
structure DegreeSix : Prop where
  bound {A J C a b : ℕ} {i j : ℝ} :
    PrimitiveSum A J C → ShortWeight a i → LongWeight b j →
    Full a A → Full b J → Full 3 C →
    i * log A + j * log J ≤ max (logHt A J C / 3) 10 + 2.333
```

with `public theorem degreeSix_of_global (hg : Global Shape.Local) : DegreeSix` (`B/Cyclic/DegreeSixBound.lean:316`). The available short weights are $(a,i)=(4,0.22362),(5,0.25609),(7,0.28297),(11,0.29906)$, and the long weights are $(4,0.08986),(5,0.11453),(7,0.13496),(11,0.14718)$ (`B/Cyclic/DegreeSix.lean:13-23`). The proof constructs square roots and uses a two-element inverse-stable envelope (`B/Cyclic/DegreeSixBound.lean:316-349`).

### 12. Degree-twelve package (`B/Cyclic/DegreeTwelve.lean:14-23`; `B/Cyclic/DegreeTwelveEstimate.lean:45`)

```lean
structure DegreeTwelve : Prop where
  bound {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    60 ≤ logHt T N Q →
    0.2001 * log T ≤ 4.39 + log (sqrt N + sqrt Q) / 3
  lt {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    max N Q ≤ 2*T →
    max T (max N Q) < 2^206
  sharp {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    256*N ≤ Q →
    max T (max N Q) < 2^191
```

The constructor is `theorem degreeTwelve_of_global (hg : Global Shape.Local) : DegreeTwelve`. A common bit-counting contradiction converts the global bound into explicit finite height thresholds (`B/Cyclic/DegreeTwelveEstimate.lean:13-60`).

### 13. The three smallest signatures (`B/SmallSignatures.lean:18,37,50`)

```lean
public theorem exclude333 : Exclude 3 3 3
public theorem exclude334 : Exclude 3 3 4
public theorem exclude344 : Exclude 3 4 4
```

The proof routes $(3,3,3)$ through Mathlib’s `fermatLastTheoremThree` (`:23-26`), $(3,3,4)$ through `Eisenstein.no_334` (`:43-48`), and $(3,4,4)$ through `QuarticCube.plus` or `.minus` according to the ordering (`:56-59`). For example, the exact signed Eisenstein target is $x^3+y^3\ne z^4$ for coprime nonzero $x,y$ and positive $z$ (`B/Eisenstein/Case334.lean:63-65`). The quartic-cube files similarly prove signed sum and difference exclusions (`B/QuarticCube/Plus.lean:83-84`; `B/QuarticCube/Minus.lean:59-60`).

### 14. Bulk signatures (`B/Pair.lean:220-222`)

```lean
public theorem exclude (rb : RationalBounds) (d6 : DegreeSix) (d12 : DegreeTwelve)
    ⦃i j k : ℕ⦄ (hi : ReducedExponent i) (hj : ReducedExponent j) (hk : ReducedExponent k)
    (ij : i ≤ j) (jk : j ≤ k) (h : i ≥ 4 ∨ j ≥ 5) : Exclude i j k
```

If $i\ge4$, the $2^{74}$ rational bound reduces the problem to rectangles with exponents capped at $73$ (`:105-125`); $(4,4,4)$ separately uses Mathlib’s `fermatLastTheoremFour` (`:95-110`). If $i=3$, the proof divides into $(3,5,5)$, $(3,5,k)$ with $k\ge7$, and $(3,j,k)$ with $7\le j\le k$ (`:223-231`). Height bounds followed by kernel-checked rectangle/sieve certificates cover these finite remainders (`:129-209`).

### 15. Two cubes and a higher prime power (`B/TwoCubes/Main.lean:25-26`)

```lean
public theorem exclude33k (global : Global Shape.Local)
    ⦃k : ℕ⦄ (hp : k.Prime) (hk : 5 ≤ k) : Exclude 3 3 k
```

The underlying signed statement is exclusion of $x^3+y^3=z^k$ for coprime nonzero $x,y$, positive $z$, and prime $k\ge5$ (`:16-19`). The proof normalizes such a solution, obtains its height bound from `global`, and applies `Sieve.impossible` (`:20-22`). The three primitive-sum orderings are handled by odd-power sign changes (`:27-42`).

### 16. The Edwards signature $(3,4,5)$ (`B/Edwards/Main.lean:15-16`)

```lean
public theorem exclude345 (d6 : Cyclic.DegreeSix) (d12 : Cyclic.DegreeTwelve) :
    Exclude 3 4 5
```

The proof calls `via_bad d6 d12`, applies descent to a hypothetical bad pair, and finishes with `Search.impossible` (`:17-20`). `B/Edwards/Sound.lean:286` exposes the soundness theorem `Search.impossible`; `B/Edwards/Search.lean` supplies the kernel-evaluated candidate tests.

### 17. Finite $(3,4,7)$ height exclusion (`B/Klein/HeightExclusion.lean:6-9`; `B/Klein/Signature347.lean:18`)

```lean
def HeightExclusion : Prop :=
  ∀ u v z : ℤ, u ^ 4 + v ^ 3 = z ^ 7 → u ≠ 0 → v ≠ 0 → z ≠ 0 →
  Int.gcd u v = 1 → (u ^ 4).natAbs ≤ 2 ^ 240 →
  (v ^ 3).natAbs ≤ 2 ^ 240 → (z ^ 7).natAbs ≤ 2 ^ 240 → False
```

and `theorem finite347 : HeightExclusion`. The implementation combines `physicalTheory`, `geometryTheory`, initial and sieve goals, and the verified elimination certificate (`B/Klein/Signature347.lean:19-23`).

### 18. The Mordell family $(3,4,k)$ (`B/Mordell/Signature34.lean:93-95`)

The exact type is

```lean
theorem exclude34 (klein : Klein.HeightExclusion) :
    ∀ ⦃k : ℕ⦄, k.Prime → 7 ≤ k → Exclude 3 4 k
```

given `(rat : RationalBounds) (d6 : DegreeSix) (d12 : DegreeTwelve)` as section variables (`:20`). The proof derives a coarse $2^{191}$ bound and a finer $2^{167}$ bound when `Full 11 J` (`:35-73`). It sends $k=7$ or unit base to Klein’s finite exclusion; larger prime exponents are at least $11$ and go to `finite : Problem`, which is `descent exclusion` (`:17-18`, `:106-142`). The large Mordell certificate is a kernel-checked finite exclusion (`B/Mordell/Certificate.lean:3121`).

### 19. Exhaustive signature split (`B/Signatures.lean:56-81`)

`conjecture_of_signature_families` accepts exactly these four inputs (`:57-61`):

```lean
(hbulk : ∀ ⦃i j k⦄, ReducedExponent i → ReducedExponent j → ReducedExponent k →
  i ≤ j → j ≤ k → (i ≥ 4 ∨ j ≥ 5) → Exclude i j k)
(h33 : ∀ ⦃k : ℕ⦄, k.Prime → 5 ≤ k → Exclude 3 3 k)
(h345 : Exclude 3 4 5)
(h34 : ∀ ⦃k : ℕ⦄, k.Prime → 7 ≤ k → Exclude 3 4 k)
```

and returns the common-prime Beal conclusion (`:62-65`). If the bulk condition fails, $i=3$ and $j\in\{3,4\}$. For $j=3$, $k$ is $3$, $4$, or at least $5$; for $j=4$, $k$ is $4$, $5$, $6$, or at least $7$. Reduced exponent $6$ is impossible. The small signatures and the four supplied families therefore exhaust every sorted reduced triple (`:66-81`).

### 20. Final assembly (`B/Main.lean:36-44`)

The proof body is only nine lines and is worth quoting in full:

```lean
have height := global_of_spectral @Spectral.inequality localBridge
have rationalHeightBound := rationalBounds height
have degreeSixBound := degreeSix_of_global height
have degreeTwelveBound := Cyclic.degreeTwelve_of_global height
exact conjecture_of_signature_families
  (Pair.exclude rationalHeightBound degreeSixBound degreeTwelveBound)
  (exclude33k height)
  (Edwards.exclude345 degreeSixBound degreeTwelveBound)
  (Mordell.exclude34 rationalHeightBound degreeSixBound degreeTwelveBound Klein.finite347)
```

Thus there is no hidden extra hypothesis at the top-level assembly: all four required exclusion families are constructed from the same global height theorem, with the extra finite Klein certificate for the last family.

## 4. What is assumed, and what was actually checked here

### 4.1 Placeholders and trust-related tokens

A whole-word scan of all 655 `B/**/*.lean` files found the following counts:

| Token | Occurrences |
|---|---:|
| `sorry` | 0 |
| `admit` | 0 |
| `axiom` | 0 |
| `native_decide` | 0 |
| `unsafe` | 0 |
| `implemented_by` | 0 |
| `extern` | 0 |
| `run_tac` | 0 |

In particular, these are textual absence results for the Beal tree, not an independently generated `#print axioms` report. The two comparator files each contain exactly one intentional `sorry`, at `C/Beal.lean:27` and `C/FermatLastTheorem.lean:23`; the solution declarations are the separate files under `B/`.

### 4.2 Comparator axioms and catalog metadata

Both comparator JSON files list precisely `propext`, `Quot.sound`, and `Classical.choice` under `permitted_axioms` (`C/Beal.json:8-13`; `C/FermatLastTheorem.json:8-13`). They point respectively to `OAI.NumberTheory.Beal.GCD` and `OAI.NumberTheory.Beal.FermatLastTheorem` (`C/Beal.json:2-5`; `C/FermatLastTheorem.json:2-5`). This records the repository’s intended trust policy; it is not a substitute for running the comparator.

`formalization.yaml` lists the source paper “Beal’s conjecture and primes of order three” at lines 332-335. Its main-result entries are:

- `BealConjecture.beal_conjecture` in `B/GCD.lean`, at `formalization.yaml:1212-1214`;
- `OAI.NumberTheory.Beal.fermatLastTheorem` in `B/FermatLastTheorem.lean`, at `formalization.yaml:1552-1554`.

The catalog also declares Mathlib and Lean itself as build dependencies (`formalization.yaml:1027-1033`).

### 4.3 Computation and external data

Finite computation is internal to Lean’s checked reduction rather than `native_decide`:

- `B/Main.lean:1-4` says the original computations used Python, NumPy, and SymPy, and that Lean checks the finite computations.
- `B/Numerics.lean:192-215` documents `beal_num`: rational interval certificates for real inequalities generate proof terms that the kernel checks. It is an elaborator, not an added axiom.
- `B/Klein/Verify.lean:323-332` checks leaves with `decide +kernel` and applies a proved soundness theorem.
- `B/Mordell/Certificate.lean:11-18` states that each tape is checked by kernel reduction and optimized-checker reflexivity; its Python generator is explanatory and is not needed to trust the Lean proof.

These are external **origins** of certificate data, not external logical premises visible in the statements. Auditing the correctness of the mathematical coverage still requires reading the associated soundness and coverage lemmas, not just observing large literals.

### 4.4 Missing sparse-checkout dependencies and build status

The Beal tree directly names **43 OAI support modules absent from this sparse checkout**. Examples include `OAI.NumberTheory.Transcendence.Arith.Place.Product` (`B/Weighted.lean:3`), `.FixedEmbedding` (`B/Spectral.lean:5`), ExtendedRiemannHypothesis price modules (`B/Cone/Batch.lean:3-4`), tensor and transcendence modules (`B/Degree/Action.lean:3-6`), and `OAI.SetTheory.CountableIncompleteness` (`B/SectorTap/Definitions.lean:5`). By import-path group, the 43 comprise 23 Transcendence modules, 15 ExtendedRiemannHypothesis modules, 3 ABC modules, one Combinatorics module, and one SetTheory module.

Consequences:

1. The zero-placeholder scan does **not** extend to those absent files or their transitive dependencies. Their names alone do not show that an unproved hypothesis (for example, ERH) is assumed, but their contents could not be audited here.
2. I did not run a repository build or comparator. The pinned toolchain is Lean `v4.34.1` (`lean-toolchain:1`), while the available executable is Lean `4.35.0`; the brief also rules out a whole-repository build. The results above are exact source inspection, not an independent kernel replay.
3. The syntactic import graph shows that these are genuine implementation dependencies, even though the final arithmetic propositions mention only natural-number arithmetic.

## 5. What is not formalized, and other caveats

The scope file lists four accompanying papers (`docs/385.md:3-8`) and then says explicitly (`docs/385.md:14`):

> The Lean proof of Beal’s conjecture differs from the proof in the first paper, and the formalization does not cover the main results of the other three papers.

Accordingly, despite the family name “Beal’s conjecture and powerful progressions,” this tree should not be advertised as formalizing:

- the main Erdős–Mollin–Walsh / gaps-in-powerful-progressions results;
- simultaneous adelic comparison or arithmetic tensor geometry;
- absolute spectral height inequalities on the projective line.

A search for those result titles in `formalization.yaml` finds only the Beal paper entry described above. The many files named `Spectral`, `Gauss`, `Degree`, or `Profile` are infrastructure for this Beal proof, not evidence that the other papers’ main theorems have comparators.

Two further reading caveats matter:

- `PrimitiveSum.Full` and the explicit bit-height bounds concern powerful values inside this proof; they are not a standalone powerful-progression endpoint.
- `SmallSignatures.lean:4` and `Pair.lean:12` use Mathlib’s cubic and quartic FLT theorems. Those are legitimate formal inputs, but the top-level FLT result is not “from first principles” independently of all previous FLT cases.

## 6. Assessment

### Does the comparator match the claimed theorem?

**Yes for Beal, at the statement level.** `C/Beal.lean` asks for a nontrivial common gcd for every positive-natural solution with all exponents at least three. `B/Main.lean` proves the equivalent common-prime formulation, and `B/GCD.lean` supplies the short equivalence in the right direction. There is no restriction to fixed exponents, bounded height, or coprime inputs in the final comparator.

**Yes for FLT as a corollary.** The completed declaration has exactly the comparator’s `FermatLastTheorem` type. Its proof is mathematically valid conditional on the completed Beal development and Mathlib’s coprime reduction; it is not a separate formalization of Wiles’s proof.

### Strong points

- The top-level logical architecture is explicit and short: `Main.lean:36-44` accounts for every input to the signature splitter.
- Reduced exponents and all six orderings are handled systematically, avoiding a common source of omitted sign/order cases (`Signatures.lean:17-50`).
- The analytic and arithmetic layers are separated by exact interfaces (`SpectralInequality`, `Global`, `RationalBounds`, `DegreeSix`, and `DegreeTwelve`).
- The source tree itself contains no local placeholders or `native_decide`; finite checks have explicit kernel-checking mechanisms and soundness lemmas.

### Weakest points for a mathematical reader

1. **Expository opacity of the analytic core.** The statement of `SpectralInequality` is concise only because `Input.Bound` depends on many custom notions. The proof then passes through cone prices, probes, sensors, calibration, and substitution. The source gives a module roadmap but not a short conventional analytic proof that would let a reader reconstruct the argument without learning this vocabulary.
2. **Large finite residual arguments.** Pair sieves, Edwards search, Klein verification, and especially the 936-piece Mordell certificate (`piece0` through `piece935`) are integral, not optional optimizations. Their kernel certificates address computation, while human confidence in completeness depends on longer coverage and soundness chains. Numerical constants such as $2^{74}$, $2^{191}$, $2^{206}$, and $2^{240}$ are essential to those reductions.
3. **Reproducibility of this sparse snapshot.** Forty-three direct OAI dependencies are absent locally, and no pinned-toolchain build was run. This is an audit limitation, not evidence of a defect in those proofs.
4. **Scope is narrower than the family label.** Only Beal and its FLT corollary are main results here. The other three December 14 papers are explicitly out of formalization scope.

No mismatch or missing top-level hypothesis was found in the two comparator statements. The principal remaining due-diligence tasks are a pinned-toolchain comparator run in a complete checkout and a paper-level exposition of the spectral/local bridge and finite-certificate coverage arguments.

## Method used for the numerical audits

The file and line counts were computed recursively over `B/**/*.lean`. The trust table used whole-word regular-expression scans over those same files. The import count was computed by stripping `public import`/`import all` syntax, resolving module names to repository paths, and taking transitive closures from `Main.lean`, `GCD.lean`, and `FermatLastTheorem.lean`; the missing-dependency count is the number of referenced `OAI.*` module names for which no source file is present in the sparse checkout. No checkout file was modified.
