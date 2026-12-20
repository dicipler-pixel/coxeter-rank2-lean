# Birch–Swinnerton-Dyer and Tate–Shafarevich: a paper built from the Lean bones of family 386

**Source.** `openai/math`, commit `25d68c0` (20 December 2026), sparse checkout at
`/workspace/nucleus/work/projects/p-870b05c7d9a34cc6a7491c6863177ba6/repo/.ultramath/openai-math`.
All paths below are relative to that checkout root unless they start with
`/workspace/...`.  The family scope document is `lean/docs/386.md`
("The Birch and Swinnerton-Dyer rank conjecture and Tate–Shafarevich groups",
19 December 2026).

**What this document is.**  This is an exposition of the *bones that work* in family 386:
the exact comparator statements, the internal Lean theorems that discharge them, the
module-dependency architecture, the ordered proof spine, and an audit of the assumptions
and gaps.  It is built by reading the Lean source, not by building the repository.  No
Lean file was modified; the only change to the checkout was the sparse-checkout additions
`lean/OAI/AlgebraicGeometry/FunctionFieldBSD` (1,595 files, 11 MB) and
`lean/OAI/ArithmeticGeometry/FunctionField` (10 files), both permitted by the brief and
checked against free disk space first (`df -h`: 1.3 GB free before the fetches, 1.2 GB
free after).

**Scope in one paragraph.**  `lean/docs/386.md` covers four December 19, 2026 papers:
(i) the Birch and Swinnerton-Dyer rank conjecture for elliptic curves over $\mathbb Q$;
(ii) finiteness of Tate–Shafarevich groups of abelian varieties over number fields
(and equality of the $p$-primary Selmer corank with the Mordell–Weil rank);
(iii) the Riemann hypothesis for elliptic curves over $\mathbb Q$ and their symmetric
powers, of which only the elliptic case is in scope; and (iv) the Tate conjecture for
divisors in positive characteristic in dimension at most two.  The checkout contains the
full BSD proof tree `lean/OAI/NumberTheory/BSD/**` (11,816 `.lean` files) and, after the
fetch, the function-field BSD / Tate-divisor tree
`lean/OAI/AlgebraicGeometry/FunctionFieldBSD/**` (1,595 files) with its ten-file root
`lean/OAI/ArithmeticGeometry/FunctionField/**`.  The Sha-finiteness and Sha-AV proof trees
(1,155 and 704 files in `HEAD`) were *not* in the sparse checkout: only their top-level
wrapper files (`lean/OAI/NumberTheory/ShaFiniteness.lean`, `lean/OAI/NumberTheory/ShaAV.lean`)
and a handful of files read through `git show` were inspected.  This limitation is repeated
in §4–§6.

---

## 1. The result

The six comparator statements in `lean/ComparatorChallenges/` are the "bones in statement
form".  All of them are `sorry`-bodied (six `sorry` occurrences in total: one each in
`BSD.lean`, `ShaFiniteness.lean`, `ShaAV.lean`, `FunctionFieldBSD.lean`, and two in
`TateDivisorsSurface.lean`).  Their solutions are the corresponding files listed in
`lean/formalization.yaml`.

### 1.1 Birch and Swinnerton-Dyer rank conjecture over $\mathbb Q$

Comparator file: `lean/ComparatorChallenges/BSD.lean` (60 lines; config `BSD.json`).
The definitions are at lines 30–33 and 43–47, the theorem at lines 55–57:

```lean
/-- The $L$-series of `E` has the meromorphic continuation `L` if `L` is meromorphic on
$\mathbb{C}$ and agrees with `E.LSeries` on $\operatorname{Re} s > 3/2$, where the series
converges absolutely. -/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s
```

```lean
/-- Weak BSD asserts that the L-series admits a meromorphic continuation
whose order at one equals the Mordell–Weil rank. -/
def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point
```

```lean
/-- The **weak Birch and Swinnerton-Dyer conjecture** over `ℚ`, a Clay Millennium Prize Problem. -/
theorem weakBSD : NumberField.WeakBSD E := by
  sorry
```

In English: for every elliptic curve $E$ over $\mathbb Q$ (encoded as
`E : WeierstrassCurve.Affine ℚ` with `[E.IsElliptic]`), there exists a function
$L:\mathbb C\to\mathbb C$ meromorphic on $\mathbb C$, agreeing with Mathlib's
Dirichlet series `E.LSeries` on the half-plane $\operatorname{Re}s>3/2$, and whose
order of vanishing at $s=1$ equals the rank of $E(\mathbb Q)$ (the $\mathbb Z$-module
rank of `E.Point`, including the point at infinity).  This is the *weak* BSD rank
equality, not the leading-coefficient or Tate–Shafarevich order formula.

The internal theorem actually proved is stronger and is stated in
`lean/OAI/NumberTheory/BSD/Statement.lean:16–29`:

```lean
/-- The rank identity, including existence and uniqueness of the L-function. -/
def MainStatement : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃! L : ℂ → ℂ, EllipticRank.IsLFunction E L) ∧
    ∀ L : ℂ → ℂ, EllipticRank.IsLFunction E L →
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧
        EllipticRank.pointRank E = (a : Cardinal)

/-- A sufficient form of the new direction on the same curve and L-function. -/
def Lower : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∀ L : ℂ → ℂ, EllipticRank.IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        (m : Cardinal) ≤ EllipticRank.pointRank E
```

The definitions of `IsLFunction`, `pointRank` and `Upper` live in
`lean/OAI/NumberTheory/EllipticRank/Statement.lean` (a directory outside the sparse
checkout; read from `HEAD` with `git show`; 2,124 files in `HEAD`):

```lean
/-- Rank of E(ℚ): we use directly Mathlib's group `E.toAffine.Point` (including
the point at infinity), as a ℤ-module. -/
def pointRank : Cardinal.{0} := Module.rank ℤ E.toAffine.Point

def localFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

/-- L is the Hasse–Weil L-function, characterized as the entire
continuation of the actual Euler product. -/
def IsLFunction (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)

/-- **Upper**. -/
def Upper : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃! L : ℂ → ℂ, IsLFunction E L) ∧
    ∀ L : ℂ → ℂ, IsLFunction E L →
      (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal)
```

The solution is `lean/OAI/NumberTheory/BSD/WeakBSD.lean` (declared in
`formalization.yaml:1200–1202` as declaration
`WeierstrassCurve.Affine.Rat.weakBSD`, file `OAI/NumberTheory/BSD/WeakBSD.lean`).
It proves the comparator theorem from `OAI.NumberTheory.BSD.RADCOM.main` by
(i) identifying the Euler product of `EllipticRank.IsLFunction` with Mathlib's
`E.LSeries` in $\operatorname{Re}s>3/2$ (`lSeries_eq`, lines 50–58, using the
`RankCircuits.LT.modularity` atlas `A` and `A.euler`), and (ii) converting cardinal
rank to `Module.finrank` via `Module.finrank_eq_of_rank_eq` (lines 101–104).

### 1.2 Finiteness of the Tate–Shafarevich group for elliptic curves over $\mathbb Q$

Comparator file: `lean/ComparatorChallenges/ShaFiniteness.lean` (78 lines; config
`ShaFiniteness.json`).  The group is defined in continuous Galois cohomology of the
discrete geometric point module at lines 55–69 and the theorem is at lines 73–75:

```lean
/-- The subgroup of the first continuous Galois cohomology group consisting of classes
whose restrictions vanish at every infinite and finite place. -/
noncomputable def tateShafarevich [NumberField K] :
    AddSubgroup <| continuousCohomology 1 W.galoisRepresentation :=
  ContinuousCohomology.tateShafarevich
      (fun v : InfinitePlace K ↦ v.Completion) W.galoisRepresentation 1 ⊓
    ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum <| 𝓞 K ↦ v.adicCompletion K) W.galoisRepresentation 1
```

```lean
/-- The Tate–Shafarevich group of an elliptic curve over ℚ is finite. -/
theorem finite_tateShafarevich (E : Affine ℚ) [E.IsElliptic] : Finite E.tateShafarevich := by
  sorry
```

In English: the kernel of the localization map
$H^1(\mathbb Q, E(\overline{\mathbb Q})) \to \prod_v H^1(\mathbb Q_v, E(\overline{\mathbb Q}_v))$
over all infinite and finite places — where $H^1$ is continuous cohomology of the
discrete `E(𝔸_ℚ̄)`-module — is finite.

The solution is `lean/OAI/NumberTheory/ShaFiniteness/Comparator.lean` (declared in
`formalization.yaml:2104–2106`; not in the sparse checkout, read via `git show`).
There the internal statement is `OAI.NumberTheory.ShaFiniteness.Statement.MainStatement`
(`lean/OAI/NumberTheory/ShaFiniteness/Statement.lean:183–184`, read via `git show`):

```lean
def Sha (E : WeierstrassCurve ℚ) : AddSubgroup (Galois.H1 E ℚ Qbar) :=
  (Galois.localization E).ker

def MainStatement : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → Finite (Sha E)
```

where `Galois.H1 E K Ω = cocycles E K Ω ⧸ (coboundary E K Ω).range` is the
crossed-homomorphism definition of $H^1$ (lines 70–90 of that file).  The comparator
proof (line 113) builds an injective map `toSha : E.tateShafarevich → Sha E` from the
continuous cohomology group to the crossed-homomorphism group (using local vanishing
to produce local coboundaries) and applies `OAI.NumberTheory.ShaFiniteness.main`.

### 1.3 Finiteness of Tate–Shafarevich groups of abelian varieties over number fields

Comparator file: `lean/ComparatorChallenges/ShaAV.lean` (131 lines; config
`ShaAV.json`).  `AbVar` is defined as a proper geometrically integral group object over
`Spec k` (lines 34–50), points as `Additive (spec k R ⟶ A.sch)`, the Galois
representation on discrete geometric points (lines 82–108), the Tate–Shafarevich
subgroup (lines 118–124), and the theorem at lines 126–128:

```lean
theorem finite_tateShafarevich (k : Type) [Field k] [NumberField k] (A : AbVar k) :
    Finite A.tateShafarevich := by
  sorry
```

In English: for every abelian variety $A$ over a number field $k$, the subgroup of
$H^1(k, A(\overline k))$ consisting of classes locally trivial at all infinite and
finite places of $k$ is finite.

The solution is `lean/OAI/NumberTheory/ShaAV/Comparator.lean` (declared in
`formalization.yaml:2100–2102`; read via `git show`, theorem `finite_tateShafarevich`
at line 107, no `sorry`), reducing to `SAV.main : Theorem1_2` where
`Theorem1_2 : Prop := ∀ (k) [Field k] [NumberField k] (A : AbVar k), Finite (A.Sha k)`
(`lean/OAI/NumberTheory/ShaAV/Statement/Finiteness.lean:34–35`, read via `git show`),
and to `SAV.cor10 : Corollary1_10` (`lean/OAI/NumberTheory/ShaAV.lean:18–19`).

### 1.4 Full Birch and Swinnerton-Dyer formula over global function fields

Comparator file: `lean/ComparatorChallenges/FunctionFieldBSD.lean` (753 lines; config
`FunctionFieldBSD.json`).  The base is a smooth projective geometrically connected
curve $X/\mathbb F_q$ (`structure Curve`, lines 99–108), with places, completions,
abelian varieties $A/K$ (`structure AV`, lines 219–225), Tate–Shafarevich subgroups
`Sha` (lines 708–709) and the leading-coefficient formula (lines 711–717):

```lean
abbrev Sha (R : Restrictions A) : AddSubgroup (H R.globalA.sheaf 1) :=
  ⨅ v, (R.restriction v).ker

/-- The predicted leading coefficient. -/
def formula (R : Restrictions A) (D : AV B.K) (reg : ℝ)
    (M : Neron A) (V : VolumeData M) : ℝ :=
  (((Nat.card (Sha A R) : ℝ) * reg) /
    ((Nat.card A.tor : ℝ) * (Nat.card D.tor : ℝ))) *
    (B.q : ℝ) ^ V.χ *
    ∏ᶠ v : B.Place, (M.c v : ℝ)
```

The comparator theorem `Comparator.birch_swinnerton_dyer` is at lines 721–749:

```lean
/-- Full Birch and Swinnerton-Dyer for every abelian variety over a global function field,
including finiteness of Sha, the rank identity and the leading coefficient at one. -/
theorem Comparator.birch_swinnerton_dyer :
    ∃ (P : Picard) (T : AllPrimes), ∀ B : Curve, ∃ _ : B.Good,
      letI : B.Generic := B.canonical
      ∃ (_ : B.Completions) (d : B.Degrees P),
        (∀ v : B.Place, v.Setup) ∧
        ∀ A : AV B.K, ∃ (R : Restrictions A) (V : ∀ M : Neron A, VolumeData M),
          Finite (Sha A R) ∧
          Module.Finite ℤ A.points ∧
          Finite A.tor ∧
          (∃ D F, Dual P A D F) ∧
          (∀ D F, Dual P A D F →
            A.rank = D.rank ∧
            (∃! h, NT d A D F h) ∧
            (∀ h, NT d A D F h → ∃! reg, Regulator A D h reg)) ∧
          Nonempty (Neron A) ∧
          (∃! pol, LocalPolynomials T A pol) ∧
          (∀ pol, LocalPolynomials T A pol → ∃ num den, Continuation pol num den) ∧
          ∀ D F, Dual P A D F →
          ∀ h, NT d A D F h →
          ∀ reg, Regulator A D h reg →
          ∀ pol, LocalPolynomials T A pol →
          ∀ num den, Continuation pol num den →
          ∀ M : Neron A,
            let f := L B num den
            let c : ℂ := formula A R D reg M (V M)
            Meromorphic f ∧
            meromorphicOrderAt f 1 = A.rank ∧
            c ≠ 0 ∧ Tendsto (fun s => f s / (s - 1)^A.rank) (𝓝[≠] 1) (𝓝 c) := by
  sorry
```

In English: there exist a divisor-class theory `P` and local-polynomial data `T` such
that for every global function-field curve $B$ (good, with completions and degrees),
every abelian variety $A/K$ admits a Tate–Shafarevich subgroup `Sha A R` that is
finite, a finitely generated Mordell–Weil group `A.points`, finite torsion, a dual
abelian variety with equal rank, a nondegenerate canonical height pairing (unique
`NT`) with a unique regulator, a Néron model, unique local Euler polynomials whose
product continues rationally to a meromorphic function $L$ at $s=1$, and the leading
coefficient of $L$ at $s=1$ is the BSD formula
$\#\Sha\cdot\operatorname{reg}/(\#A_{\mathrm{tor}}\#A^\vee_{\mathrm{tor}})\cdot q^{\chi}\cdot
\prod_v c_v$ (with `V.χ` the Euler characteristic and `M.c v` the Tamagawa numbers).
This is the only one of the six statements that includes the first-order BSD
coefficient formula over function fields.

### 1.5 Tate conjecture for divisors in dimension at most two

Comparator file: `lean/ComparatorChallenges/TateDivisorsSurface.lean` (351 lines;
config `TateDivisorsSurface.json`, two theorems).  The cycle-class maps `cycleZ`
(integral) and `cycleQ` (rational) are defined at lines 315–323, and the two
comparator statements are at lines 325–335 and 337–347:

```lean
/-- Rational divisor classes span the geometric Frobenius invariants in
`H²(X̄, ℚ_ℓ(1))` in dimension at most two. -/
theorem Comparator.tate_divisors_surface :
∃ P : Picard, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ T : Kummer P ℓ,
∀ (k : Type) [Field k] [Finite k]
(X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [Smooth f],
Projective f → Order.krullDim X ≤ 2 →
∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (h : (ℓ : k) ≠ 0),
Set.range (cycleQ f Ω T h) =
{x | T.pullQ (galMap f (geometric k Ω)) x = x} := by
sorry

/-- Integral divisor classes span the geometric Frobenius invariants in
`H²(X̄, ℤ_ℓ(1))` in dimension at most two. -/
theorem Comparator.tate_divisors_surface_integral :
∃ P : Picard, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ T : Kummer P ℓ,
∀ (k : Type) [Field k] [Finite k]
(X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [Smooth f],
Projective f → Order.krullDim X ≤ 2 →
∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (h : (ℓ : k) ≠ 0),
Set.range (cycleZ f Ω T h) =
{x | T.pullZ (galMap f (geometric k Ω)) x = x} := by
sorry
```

In English: for every prime $\ell$ and every smooth projective scheme $X$ of
dimension at most two over a finite field $k$ (with $\ell\ne\operatorname{char}k$), the
cycle class map from divisors modulo rational (respectively integral) equivalence into
$H^2(\bar X, \mathbb Q_\ell(1))$ (respectively $H^2(\bar X, \mathbb Z_\ell(1))$) has
image exactly the geometric-Frobenius invariants.  The cohomology theory and Kummer
sequence are existentially quantified as `P : Picard` and `T : Kummer P ℓ`; this is a
schematic form of the statement (see §5).

### 1.6 The internal theorems that discharge the statements

The following top-level declarations are the actual proved targets (no `sorry` in the
proof trees):

* `OAI.NumberTheory.BSD.main` (`lean/OAI/NumberTheory/BSD.lean:27–32`), type
  `MainStatement` above, proved by
  `of_bounds EllipticRank.upper rankLowerBound` where `rankLowerBound : Lower`.
* `OAI.NumberTheory.BSD.RADCOM.main : MainStatement` and
  `RADCOM.independent` (`lean/OAI/NumberTheory/BSD/RADCOM.lean:11–26`).
* `WeierstrassCurve.Affine.Rat.weakBSD` (`lean/OAI/NumberTheory/BSD/WeakBSD.lean:96–104`),
  the comparator solution for BSD.
* `OAI.NumberTheory.ShaFiniteness.main : MainStatement`
  (`lean/OAI/NumberTheory/ShaFiniteness.lean:38–48`), and the comparator solution
  `WeierstrassCurve.Affine.Rat.finite_tateShafarevich`
  (`lean/OAI/NumberTheory/ShaFiniteness/Comparator.lean:113`, read via `git show`).
* `SAV.cor10 : Corollary1_10` (`lean/OAI/NumberTheory/ShaAV.lean:18–19`) and
  `SAV.AbVar.finite_tateShafarevich`
  (`lean/OAI/NumberTheory/ShaAV/Comparator.lean:107`, read via `git show`).
* `OAI.ArithmeticGeometry.FunctionField.birch_swinnerton_dyer : Birch`
  (`lean/OAI/ArithmeticGeometry/FunctionField/BirchSwinnertonDyerTheorem.lean:13–17`)
  with `Birch` defined at
  `lean/OAI/ArithmeticGeometry/FunctionField/BirchSwinnertonDyer.lean:97–101`.
* `OAI.ArithmeticGeometry.FunctionField.tate_divisors_surface : Surface`
  (`lean/OAI/ArithmeticGeometry/FunctionField/TateSurface.lean:13–14`) with `Surface`
  defined at
  `lean/OAI/ArithmeticGeometry/FunctionField/TateForDivisors.lean:138–145`.
* Comparator solutions for the last three:
  `OAI.ArithmeticGeometry.FunctionField.Comparator.birch_swinnerton_dyer`
  (`lean/OAI/AlgebraicGeometry/FunctionFieldBSD/Comparator.lean:18–55`),
  `...Comparator.tate_divisors_surface` (`:57–65`), and
  `...Comparator.tate_divisors_surface_integral` (`:70–98`).

---

## 2. The architecture

### 2.1 Size of the formalization

The whole repository tree at `HEAD` has 250,033 files (`git ls-tree -r --name-only HEAD
| wc -l`).  The family trees examined here are:

| Tree | `.lean` files | lines | size | directories |
|---|---:|---:|---:|---:|
| `lean/OAI/NumberTheory/BSD` | 11,816 | 2,116,181 | 106 MB | 880 |
| `lean/OAI/AlgebraicGeometry/FunctionFieldBSD` | 1,595 | 184,897 | 11 MB | 53 |
| `lean/OAI/ArithmeticGeometry/FunctionField` | 10 | 1,006 | — | 1 |

`lean/OAI/NumberTheory/BSD` contains 17 top-level `.lean` files and 22 top-level
subdirectories.  The distribution is heavily concentrated in the `RADCOM` assembly
tree:

| directory | files | directory | files | directory | files |
|---|---:|---|---:|---|---:|
| `RADCOM/` | 6,383 | `C11/` | 532 | `C04/` | 450 |
| `C02/` | 638 | `C07/` | 483 | `C05/` | 438 |
| `C06/` | 390 | `C10/` | 361 | `AG/` | 359 |
| `Cat/` | 273 | `C03/` | 251 | `C14/` | 242 |
| `C08/` | 200 | `C12/` | 191 | `C09/` | 176 |
| `C13/` | 120 | `C15/` | 87 | `Central/` | 83 |
| `Prob/` | 74 | `MRP/` | 51 | `C16/` | 15 |
| `QMx/` | 2 | top-level files | 17 | | |

The 17 top-level files of `OAI/NumberTheory/BSD` and their roles are:

| file | lines | role |
|---|---:|---|
| `Statement.lean` | 30 | defines `MainStatement` and `Lower` |
| `Assembly.lean` | 16 | `of_bounds : EllipticRank.Upper → Lower → MainStatement` |
| `RADCOM.lean` | 28 | exports `main : MainStatement`, `lower : Lower`, `independent` |
| `WeakBSD.lean` | 107 | proves the BSD comparator theorem `Rat.weakBSD`; bridge to `E.LSeries` |
| `Curve.lean` | 31 | `Geo.over R` (short integral model base change), `admissible` |
| `AuxCurve.lean` | 95 | the auxiliary curve $y^2=x^3-x$ with $\tau=i$ and trivial gauge |
| `Base.lean` | 22 | `Kalg` (algebraic numbers in $\mathbb C$), algebraic closure and countability |
| `Case.lean` | 15 | `Case := ⟨E : Geo, a : ℕ, 0 < a⟩` |
| `AnalyticInput.lean` | 58 | Frobenius traces/powers, ramp sums, `AnalyticInput` structure |
| `Chebotarev.lean` | 91 | `Chebotarev` class (window/theta asymptotics for Frobenius classes) |
| `WindowPNT.lean` | 17 | `WindowPNT` class (prime-mass asymptotics in log windows) |
| `Good.lean` | 23 | `goodPrimes E` and `goodPrimes_cofinite E` |
| `LogPrime.lean` | 23 | `logp`, `primesLE`, `primesOC`, `primeMass` conventions |
| `Dyad.lean` | 96 | dyadic subgroup `dyad` of points, countability/infiniteness, `fiber_card` |
| `FParts.lean` | 165 | finite-partition combinators `FParts`, `FParts₂` |
| `UltrafilterSum.lean` | 67 | dependent ultrafilter sums `uSum` and Fubini/limit lemmas |
| `AR.lean` | 15 | registers `RecognitionAPI` and `ExtendedAPI` instances |

### 2.2 External imports of the BSD tree

`OAI/NumberTheory/BSD` has 47,273 import lines.  The breakdown by module prefix
(computed from all `import`/`public import` lines) is:

| prefix | import lines | files in `HEAD` (not all fetched) |
|---|---:|---:|
| `OAI.NumberTheory.BSD` (internal) | 42,470 | 11,816 |
| `Mathlib` | 2,511 | — |
| `OAI.NumberTheory.RankCircuits` | 905 | 4,691 |
| `OAI.NumberTheory.HeckeWeil` | 760 | 861 |
| `OAI.NumberTheory.ShaFiniteness` | 503 | 1,155 |
| `OAI.NumberTheory.ExtendedRiemannHypothesis` | 44 | — |
| `OAI.NumberTheory.EllipticRank` | 33 | 2,124 |
| `OAI.NumberTheory.Transcendence` | 21 | 12,033 |
| `OAI.LinearAlgebra.TensorProduct` | 15 | — |
| `OAI.Algebra.Order` | 8 | — |
| `OAI.NumberTheory.StrongArtin` | 2 | — |
| `Lean` | 1 | — |

Thus the BSD tree is not self-contained: the "upper bound" half of the rank theorem
(`EllipticRank.Upper`) comes from the external `OAI/NumberTheory/EllipticRank` tree, and
that tree in turn depends on `RankCircuits` (4,691 files) and `HeckeWeil` (861 files);
the analytic modularity inputs live in `RankCircuits`/`Transcendence`.  Only
`OAI/NumberTheory/BSD`, `OAI/AlgebraicGeometry/FunctionFieldBSD`,
`OAI/ArithmeticGeometry/FunctionField`, `ComparatorChallenges` and `docs` are in the
sparse checkout; the other trees were counted from `HEAD` with `git ls-tree` and
spot-read with `git show`, not audited.

### 2.3 Dependency skeleton for the BSD rank theorem

The top-level proof has two layers: a small, readable assembly layer and a very large
mathematical construction layer.

```
lean/ComparatorChallenges/BSD.lean                       (statement, 1 sorry)
        ▲  solved by
lean/OAI/NumberTheory/BSD/WeakBSD.lean                   weakBSD  (:96-104)
        │  imports
        ├── OAI.NumberTheory.BSD.RADCOM                  main, lower, independent
        │      ├── OAI.NumberTheory.BSD.Assembly        of_bounds
        │      ├── OAI.NumberTheory.BSD.Statement       MainStatement, Lower
        │      ├── OAI.NumberTheory.BSD.RADCOM.ShortBridge
        │      │      reduce_short, torsion_indep,
        │      │      independent_of_short, lower_of_short
        │      ├── OAI.NumberTheory.BSD.RADCOM.Join.Part24
        │      │      Join.MainStatement, Join.Lower, Join.LowerShort
        │      │      ├── Join.Part01             Join.EllipticRank.Upper
        │      │      ├── Join.Part02 … Part23    (stage-by-stage wiring)
        │      │      ├── RADCOM.Hub.Spine        Spine.lowerShort (the C04→C15 chain)
        │      │      ├── C04, C06, C07, C08, C09, C10, C11, C12, C13, C15 stage interfaces
        │      │      └── RADCOM.HasOrder         HasOrder, LowerShort
        │      └── OAI.NumberTheory.EllipticRank   (external) upper = upper_of_arithmetic ...
        ├── OAI.NumberTheory.RankCircuits.LT.Coda
        ├── OAI.NumberTheory.RankCircuits.XL.Classic.Song
        └── OAI.NumberTheory.Transcendence.Modularity.GalEC.EulerProof
```

In addition, `lean/OAI/NumberTheory/BSD.lean:27–32` proves
`OAI.NumberTheory.BSD.main : MainStatement` directly as
`of_bounds EllipticRank.upper rankLowerBound`, where
`rankLowerBound : Lower := fun E hE L hL m hm => (independentPoints E hE L hL m hm).le_rank`
and `independentPoints : PointsStatement := RADCOM.independent` (`BSD.lean:19–24`).

There is a second, more readable blueprint of the lower-bound direction under
`OAI/NumberTheory/BSD/C16/` (15 files):

```
Case X
  C04.Milestone X   ──►  C07.Milestone X     C04.Advance.step : X ↦ C04.Milestone X
  C07.Milestone X   ──►  C12.Milestone X     C07.Advance.step : AnalyticInput → C04.Milestone → C07.Milestone
  C12.Milestone X   ──►  C13.Milestone X     C12.Advance.step : AnalyticInput → C07.Milestone → C12.Milestone
  C13.Milestone X   ──►  C14.Milestone X     C13.Advance.step : C12.Milestone → C13.Milestone
  C14.Milestone X   ──►  C15.Milestone X     C14.Advance.step : C13.Milestone → C14.Milestone
  C15.Milestone X := HasPoints (ShaFiniteness.Defined X.E ⊥) X.a
                                            C15.Advance.step : C14.Milestone → C15.Milestone
          │
          ▼
C16.March.march : Extraction        (composes C04, C07, C12, C13, C14, C15 Advances)
C16.Reduction.eps [Extraction] [EstablishAnalyticInput] : EPS
C16.EPS.points / C16.EPS.lower (with EllipticRank.Upper) : PointsStatement / Lower
```

The analytic input layer of this blueprint is in `C16/Analytic/` (7 files):
`Conditional.lean` proves `EstablishAnalyticInput` from `RankCircuits.Arithmetic`,
`RankCircuits.PNT.Effective` and `RankCircuits.XL.Modularity`;
`Curve.lean` builds `CurveForm` from modularity, proves completion/uniqueness, constructs
the centered completed function `X` and proves `CurveForm.spectral` and
`CurveForm.estimate`; `Second.lean` proves the second-moment deficit; `Scalar.lean`
does the ζ analogue; `Ramp.lean` proves the explicit formula in ramp form; `Lap.lean`
and `Spectral.lean` supply Laplace moments and the `Spectral` structure (which includes
the elliptic Riemann hypothesis as `line : ∀ z, X z = 0 → z.re = 0`).
`C16/Normalize.lean` reduces an arbitrary `E : WeierstrassCurve ℚ` to a `Geo` model by
a variable change while preserving rational points and `IsLFunction`.

Note that the final assembly `RADCOM.main` goes through `Hub/Spine.lowerShort`, not
through `C16.march`; the C16 milestone chain is a parallel, more modular statement layer
(see §5).

### 2.4 `RADCOM` and the stage interfaces

`RADCOM` (6,383 files) is the assembly tree.  It contains its own copies/versions of
the `C02`–`C15` stage directories plus `Join/`, `Hub/`, `EC/`, `Cat/`, `MRP/`,
`Pencil/`, `Pressure/`, `QMat/`, `HMat/`, `Tactic/`, etc.  The top-level assembly is
`RADCOM/Join/Part24.lean` (187 lines), which is a pure wiring file: each `public theorem`
is an `@`-application of a theorem or class field from a module, e.g.:

```lean
public theorem OAI.NumberTheory.BSD.RADCOM.Join.Lower :
    @_root_.OAI.NumberTheory.BSD.Lower :=
  @_root_.OAI.NumberTheory.BSD.RADCOM.lower_of_short
    (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.EllipticRank.Upper)
    (@_root_.OAI.NumberTheory.BSD.RADCOM.Join.LowerShort)
```

`Join.Part24.lean:147–187` fixes:
`Join.LowerShort := Spine.lowerShort …` with 26 typeclass arguments (lines 149–175);
`Join.Lower := lower_of_short Join.EllipticRank.Upper Join.LowerShort` (177–181);
`Join.MainStatement := of_bounds Join.EllipticRank.Upper Join.Lower` (183–187).
`Join.Part01.lean:54–56` is simply
`Join.EllipticRank.Upper := @_root_.OAI.NumberTheory.EllipticRank.upper`.
The remaining `Join.Part01`–`Part24` files are the same pattern: they collect the
dozens of interfaces (Sheet, Eval, Curve/ThetaPositive, UnaryRR, AG, RRAux, Coh,
Coord, Limit, IsoSat, Split, C08 optimizers/pads/persistence/prices, …) from the
`C02`–`C15` modules into the `Join` namespace.  `Join/Part24.lean` alone imports 49
modules (lines 2–50).

The actual mathematical content of the lower bound is `RADCOM/Hub/Spine.lean`.
Its main theorem is `Spine.lowerShort` (lines 97–109; proof 110–168) with type

```lean
public theorem lowerShort
    [UPTheory] [EvalTheory]
    [Tower.Existence] [C04.Construction] [C06.Stage] [C07.Stage]
    [C09.Spine] [C10.Spine] [C11.Stage]
    [C12.Installer] [C12.Stage] [C13.Stage] [C15.Stage]
    [PermService] [RestrictionTheory]
    [Coh.CoordTheory] [Coh.Limit.Theory.{0}] [Coh.Limit.DiagTheory.{0}]
    [PhaseRF.PushThm] [BookData.Keep] [Coh.IsoSatService.{1}]
    [Split.Spine.{1}] [C08.OptimizerTheory] [C08.PadTheory]
    [C08.Persistence] [C08.PhasePriceTheory] :
    LowerShort
```

and its proof is a single 60-line composition of the stage interfaces:
`Tower.exists_tower E` → `C04.Construction.simultaneous` →
`C06.Stage.build` → `C07.Stage.build` → `C09.Spine.room` →
`Hub.Spine.inner` → `Hub.Spine.calibrate` (which calls `C10.Spine.realize` and
`C11.Stage.realize`) → `C12.Installer.install` → `C12.Stage.align` →
`C13.Stage.exists_mix` → `C15.Stage.points` (lines 111–168).  The stages themselves are
typeclasses whose fields are large abstract assertions (see §3, items 9–10).

### 2.5 Function-field BSD and Tate divisors: architecture

The `OAI/AlgebraicGeometry/FunctionFieldBSD` tree (1,595 files, 53 directories) proves
both the function-field BSD theorem and the two Tate-divisor theorems.  Its root module
is `lean/OAI/AlgebraicGeometry/FunctionFieldBSD.lean` (14 lines):

```lean
public import OAI.ArithmeticGeometry.FunctionField.TateSurface
public import OAI.ArithmeticGeometry.FunctionField.BirchSwinnertonDyerTheorem
```

The ten files of `OAI/ArithmeticGeometry/FunctionField` are the published statement
layer (`BirchSwinnertonDyer.lean`, `BirchSwinnertonDyerTheorem.lean`, `Curve.lean`,
`EtaleCohomology.lean`, `LFunction.lean`, `LineBundles.lean`, `NeronModel.lean`,
`NeronTateHeight.lean`, `TateForDivisors.lean`, `TateSurface.lean`).  The dependency
chain is:

```
ComparatorChallenges/{FunctionFieldBSD,TateDivisorsSurface}.lean  (statements, 1+2 sorry)
        ▲ solved by
OAI/AlgebraicGeometry/FunctionFieldBSD/Comparator.lean           (no sorry)
        │ imports
        ├── OAI.AlgebraicGeometry.FunctionFieldBSD               (root module)
        │      └── OAI.ArithmeticGeometry.FunctionField.{TateSurface,BirchSwinnertonDyerTheorem}
        ├── StatementComparison.TateForDivisors
        ├── KummerCohomology.FinishSurfaceProof
        └── Assembly.TateSurface
```

The two root theorems are short:

* `OAI/ArithmeticGeometry/FunctionField/TateSurface.lean:13–14`
  `theorem tate_divisors_surface : Surface := StatementComparison.TateForDivisors.surface Mu.FinishSurface.functionBSD.theoremB`
* `OAI/ArithmeticGeometry/FunctionField/BirchSwinnertonDyerTheorem.lean:13–17`
  `theorem birch_swinnerton_dyer : Birch := @StatementComparison.birch StatementComparison.LocalSetup.functionBSD ProperHeights.functionBSD TheoremA.functionBSD`

The real weight sits in the two `Assembly` files, which are giant wiring files:

* `FunctionFieldBSD/Assembly/BirchSwinnertonDyer.lean` has 60 `public import` lines
  (lines 3–62) and then a long sequence of `theorem … .functionBSD` aliases assembling
  the internal structures: `FPQC`, `WeilTheory`, `PicCore.Picard`, `AGp.RigidTheory`,
  `AGp.DualTheory`, `Neron`, `NeronIdentity`, `Elle.BridgeTheory`, `WeakMW`,
  `MWPackage`, `ShaOpen`, `AGp.VerschDegree`, `Crystal.AS`, `Syn.Comparison`,
  `FFPoly.Available`, `Depth.Package`, `Sel.Arithmetic`, `GmKT`, `SpreadKT`,
  `LocalFactors`, `KatoTrihan`, `Mu.SurfaceBr`, `MinSha`, … .
* `FunctionFieldBSD/Assembly/TateSurface.lean` has the analogous aliases for
  `Resolution.Available`, `RationalEt`, `HS`, `Mu.Purity`, `Mu.Curves`,
  `Prices.Existence`, `Coding.Theorem`, `Board.MasterGap`, `Endpoint.*`, `Gabber`,
  `Carrier.Compression`, `SurfaceTate.Transport`, `GeometricDeformation`,
  `Synthesis.PushLaw`, `SurfaceTate.Exclusion`, `Mu.Numerical`, `Mu.SurfaceStrong`,
  `Mu.HOne`, `Mu.Descent`, `Mu.FinishSurface`.

The internal statement file is
`lean/OAI/AlgebraicGeometry/FunctionFieldBSD/BirchSwinnertonDyer.lean` (124 lines):

* `structure Heights` (lines 75–79): equal rank, height witness, unique height, unique regulator.
* `structure Finiteness` (82–85): finite Lie Euler characteristic, nonzero component
  numbers, finite support of non-unit Tamagawa factors.
* `structure Claim` (88–105): the conjunction of finiteness, finite generation,
  torsion, dual, heights, Néron model, local polynomials, rational continuation, and
  the leading coefficient `Leading (lValue B num den) (rank B A) (formula …)`.
* `def Covers` (108–111): every proper geometrically integral group variety is an
  abelian variety (`AGp`) in this sense.
* `class TheoremA` (118–122): `Covers`, finiteness of coherent cohomology for line
  bundles (`lines`), and `bsd (B) (A) (hA : A.AbVar) : Claim B A`.

The `StatementComparison` directory (19 files: `Adic`, `AdicOne`, `Base`,
`BirchSwinnertonDyer`, `Degrees`, `Dual`, `EtalePullback`, `Extension`,
`GodementExtension`, `Height`, `Kummer`, `LSeries`, `LineBundles`, `LocalSetup`,
`Neron`, `Projective`, `TateForDivisors`, `TateShafarevich`, `Volume`) is the
transport layer between the internal structures above and the comparator statements
(`Birch`, `Surface`).  The comparator proofs in `FunctionFieldBSD/Comparator.lean`
are short (lines 18–55 for BSD, 57–65 for rational Tate, 70–98 for integral Tate).

The `OAI/AlgebraicGeometry/FunctionFieldBSD` tree imports `OAI.NumberTheory.Transcendence`
in 1,423 import lines (the 12,033-file `Transcendence` tree is not in the sparse
checkout), plus Mathlib (621 import lines) and small `OAI.RingTheory`/`OAI.AlgebraicGeometry`
dependencies.  The largest internal directories are `CoherentSheaves` (100 files),
`NeronModels` (76), `SurfaceDeformation` (72), `InfinitesimalLifting` (71), `Gerbes`
(70), `CrystallineCohomology` (68), `CompactSupportCohomology` (64),
`AbelianVarieties` (59), `KummerCohomology` (56), `SyntomicCohomology` (53),
`HermitianEndpoint` (52), `CompactSupportDuality` (45), `ThickenedCross` (40),
`FrobeniusPolynomials` (39), `EtaleCohomology` (39), `WeakCompletion` (37),
`RankTests` (36), `SelmerComplexes` (33), `Heights` (33), `JetCompression` (32),
`UniformRankGap` (31), `LaurentJets` (31).

### 2.6 The ShaFiniteness and ShaAV trees (not in the sparse checkout)

For completeness, the remaining two results of family 386 have proof trees in `HEAD`
but not in the sparse checkout:

* `lean/OAI/NumberTheory/ShaFiniteness` — 1,155 `.lean` files; top-level wrapper
  `lean/OAI/NumberTheory/ShaFiniteness.lean` (50 lines) imports `Statement` plus 29
  internal modules (`Spec.Main`, `Seed.Approx`, `Pad.Global`, `Flags.Canonical`,
  `Flags.PodTheory`, `Bundle.Tower.*`, `FS.Theory`, `Tape.Proof`, `Via.Complete`,
  `Rebuild.Complete`, `Ops.Proof`, `Wear`, `Initial.*`, `Tensor.Theorem`,
  `Edge.Collision`, `Jets.Complete`, `Arch.Proof`, `Activation.*`, `Chi.Quiet`,
  `Cross.Proof`, `Assembly.Win`, `Assembly.Top`) and proves
  `OAI.NumberTheory.ShaFiniteness.main : MainStatement` by
  `reduceToSeed (@Seed.approx pads) Assembly.impossible` (lines 38–48).
* `lean/OAI/NumberTheory/ShaAV` — 704 `.lean` files; top-level wrapper
  `lean/OAI/NumberTheory/ShaAV.lean` (21 lines) imports `Finiteness`,
  `Statement.Selmer`, `Selmer.Conclusion`, `Pow.Points`, `Analytic.Complex`,
  `Disc.Ultra`, `Inf.ActStandard` and proves `SAV.cor10 : Corollary1_10` (lines 18–19)
  by `@Selmer.conclude mordellWeil afterBaseChange inferInstance`.  The file
  `ShaAV/Finiteness.lean` proves `SAV.afterBaseChange : ShaFinite`,
  `SAV.main : Theorem1_2`, and `SAV.mordellWeil : MW` (read via `git show`).
  The Selmer tower is built in `ShaAV/Statement/Selmer.lean` (`Zn`, `Bn`, `Hn`,
  `resHn`, `Sel`, `transition`, `DirectedSystem (fun i => A.Sel K (p^i))`), and
  `ShaAV/Statement/SelmerAlgebra.lean:28` defines
  `def corank := Module.rank ℤ_[p] (S →+ QpZp p)`.  We did not audit this tree
  (see §4).

### 2.7 The load-bearing files

Fifteen files (or tightly coupled small groups) carry the published results:

1. `lean/OAI/NumberTheory/BSD/WeakBSD.lean` — comparator proof and Euler-product bridge.
2. `lean/OAI/NumberTheory/BSD/Statement.lean` — `MainStatement`, `Lower`.
3. `lean/OAI/NumberTheory/BSD/Assembly.lean` — `of_bounds`.
4. `lean/OAI/NumberTheory/BSD/RADCOM.lean` — `main`, `lower`, `independent`.
5. `lean/OAI/NumberTheory/BSD/RADCOM/HasOrder.lean` — `HasOrder`, `LowerShort`.
6. `lean/OAI/NumberTheory/BSD/RADCOM/ShortBridge.lean` — short-model reduction and
   `Lower` from `LowerShort`.
7. `lean/OAI/NumberTheory/BSD/RADCOM/Hub/Spine.lean` — `Spine.lowerShort`, the C04→C15
   construction at the heart of the lower bound.
8. `lean/OAI/NumberTheory/BSD/RADCOM/Join/Part24.lean` — final assembly aliases
   `Join.MainStatement`, `Join.Lower`, `Join.LowerShort`.
9. `lean/OAI/NumberTheory/BSD/RADCOM/Join/Part01.lean` — `Join.EllipticRank.Upper`
   (the external upper bound wired into the assembly).
10. `lean/OAI/NumberTheory/BSD/C16/EPS.lean` (with `C16/Pts.lean`) — `HasPoints`,
    `PointsStatement`, `EPS.points`, `EPS.lower`.
11. `lean/OAI/NumberTheory/BSD/C16/Analytic.lean` + `C16/Analytic/` — modularity,
    explicit formula, elliptic RH, second moment, PNT.
12. `lean/OAI/NumberTheory/BSD/AnalyticInput.lean` — the three analytic inputs
    (`second`, `rampE`, `rampZ`) fed into the lower-bound construction.
13. `lean/OAI/NumberTheory/BSD/C16/March.lean` + `C16/Milestone`/`Advance` files —
    milestone blueprint of the lower-bound arithmetic chain.
14. `lean/OAI/AlgebraicGeometry/FunctionFieldBSD/Comparator.lean` — comparator proofs
    for function-field BSD and rational/integral Tate divisors.
15. `lean/OAI/ArithmeticGeometry/FunctionField/{BirchSwinnertonDyer,TateForDivisors}.lean`
    — statement layer (`Birch`, `Surface`, `Result`, `formula`, `Kummer`, `cycleQ`,
    `cycleZ`).

Two further groups are load-bearing for the function-field side specifically:
`lean/OAI/AlgebraicGeometry/FunctionFieldBSD/BirchSwinnertonDyer.lean` (internal
`TheoremA`, `Claim`, `Covers`) and
`lean/OAI/AlgebraicGeometry/FunctionFieldBSD/Assembly/{BirchSwinnertonDyer,TateSurface}.lean`
(the giant assembly files).

---

## 3. The proof spine

This section lists the 20 most load-bearing definitions and lemmas in dependency order,
with exact Lean statements (or exact signatures plus faithful paraphrase where the
statement is a large structure/typeclass) and file:line references.  Quotations are
verbatim from the files except for elisions marked `…` and shortened docstrings.

### 3.1 The reduction layer (items 1–8)

**1. The rank, the Euler factor and the L-function.**
`lean/OAI/NumberTheory/EllipticRank/Statement.lean:20, 29–38` (read via `git show`):

```lean
def pointRank : Cardinal.{0} := Module.rank ℤ E.toAffine.Point

def localFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

def IsLFunction (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)
```

Role: fixes the objects being compared — the Mordell–Weil rank as a cardinal (so no
finite-generation assumption is needed), and the Hasse–Weil L-function as an entire
function agreeing with the Euler product in $\operatorname{Re}s>3/2$.

**2. The upper bound `Upper`.**
`lean/OAI/NumberTheory/EllipticRank/Statement.lean:41–46`:

```lean
def Upper : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃! L : ℂ → ℂ, IsLFunction E L) ∧
    ∀ L : ℂ → ℂ, IsLFunction E L →
      (∀ s : ℂ, 3 / 2 < s.re → L s ≠ 0) ∧
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧ pointRank E ≤ (a : Cardinal)
```

Role: existence and uniqueness of the L-function, nonvanishing in the absolute
convergence half-plane, and the inequality `rank ≤ order` (with finite natural order
`a`).  This is proved outside the family checkout in `EllipticRank.upper`
(`lean/OAI/NumberTheory/EllipticRank.lean:10–12`: `upper_of_arithmetic
RankCircuits.LT.modularity.completion arithmetic`).

**3. The target theorem and its lower-bound form.**
`lean/OAI/NumberTheory/BSD/Statement.lean:16–29`:

```lean
def MainStatement : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃! L : ℂ → ℂ, EllipticRank.IsLFunction E L) ∧
    ∀ L : ℂ → ℂ, EllipticRank.IsLFunction E L →
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧
        EllipticRank.pointRank E = (a : Cardinal)

def Lower : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∀ L : ℂ → ℂ, EllipticRank.IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        (m : Cardinal) ≤ EllipticRank.pointRank E
```

Role: `MainStatement` is the exact rank identity (in cardinal form, including unique
existence of `L`); `Lower` is the "new direction" lower bound `order ≥ m ⇒ rank ≥ m`.

**4. Combining the two bound directions.**
`lean/OAI/NumberTheory/BSD/Assembly.lean:7–14`:

```lean
/-- The two rank bounds suffice. Supply both proofs at final assembly. -/
public theorem of_bounds (upper : EllipticRank.Upper) (lower : Lower) : MainStatement := by
  intro E hE
  obtain ⟨unique, bound⟩ := upper E hE
  refine ⟨unique, ?_⟩
  intro L hL
  obtain ⟨a, ha, hr⟩ := (bound L hL).2
  exact ⟨a, ha, le_antisymm hr (lower E hE L hL a (le_of_eq ha.symm))⟩
```

Role: the final assembly step; everything reduces to proving `Upper` and `Lower`.

**5. Short models and the analytic order input.**
`lean/OAI/NumberTheory/BSD/RADCOM/HasOrder.lean:18–25`:

```lean
def HasOrder (W : Curve) (a : ℕ) : Prop :=
  ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic)
    (u : WeierstrassCurve.VariableChange ℚ) (_ : u • E = W.weier ℚ)
    (L : ℂ → ℂ), OAI.NumberTheory.EllipticRank.IsLFunction E L ∧ analyticOrderAt L 1 = (a : ℕ∞)

def LowerShort : Prop :=
  ∀ (W : Curve) (a : ℕ), 0 < a → HasOrder W a →
    ∃ P : Fin a → W.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0
```

Role: `HasOrder W a` says `W` is a short integral model of some elliptic curve `E`
with an L-function vanishing to exact order `a`; `LowerShort` is the lower bound for
short models: exact positive order `a` yields `a` points independent modulo torsion.
The docstring at lines 5–12 explains that bad Euler factors need not be transported
across changes of variable, because the L-function is referred back to the original
model.

**6. Reduction to short models and independence vs. linear independence.**
`lean/OAI/NumberTheory/BSD/RADCOM/ShortBridge.lean:11–26`:

```lean
theorem reduce_short (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (W : Curve) (c : VariableChange ℚ), c • E = W.weier ℚ := by
  obtain ⟨W, ⟨h1,h2,h3,hd⟩, c, hc⟩ := OAI.NumberTheory.RankCircuits.HW.exists_short E
  …

theorem torsion_indep {G ι : Type*} [AddCommGroup G] [Fintype ι] (p : ι → G) :
    (∀ v : ι → ℤ, IsOfFinAddOrder (∑ i, v i • p i) → v = 0) ↔
      LinearIndependent ℤ p := by
  …
```

Role: every elliptic curve over $\mathbb Q$ is a variable change of a short integral
model (`reduce_short`), and "independent modulo torsion" is equivalent to
$\mathbb Z$-linear independence (`torsion_indep`, the equivalence used to produce
`Module.le_rank_iff` witnesses).

**7. Transporting points from short models to `Lower`.**
`lean/OAI/NumberTheory/BSD/RADCOM/ShortBridge.lean:38–62` (statement of
`independent_of_short` and `lower_of_short`):

```lean
public theorem independent_of_short (upper : OAI.NumberTheory.EllipticRank.Upper) (short : LowerShort)
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    (L : ℂ → ℂ) (hL : OAI.NumberTheory.EllipticRank.IsLFunction E L)
    (m : ℕ) (hm : (m : ℕ∞) ≤ analyticOrderAt L 1) :
    ∃ P : Fin m → E.toAffine.Point,
      ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · exact ⟨0, fun v _ => Subsingleton.elim ..⟩
  obtain ⟨a, ha, _⟩ := ((upper E hE).2 L hL).2
  have le : m ≤ a := by exact_mod_cast hm.trans_eq ha
  obtain ⟨W, c, hc⟩ := reduce_short E
  obtain ⟨P, hP⟩ := short W a (pos.trans_le le) ⟨E,hE,c,hc,L,hL,ha⟩
  …

public theorem lower_of_short (upper : OAI.NumberTheory.EllipticRank.Upper) (short : LowerShort) : Lower := by
  intro E hE L hL m hm
  obtain ⟨P, hP⟩ := independent_of_short upper short E hE L hL m hm
  exact Module.le_rank_iff.mpr ⟨P, (torsion_indep _).mp hP⟩
```

Role: uses `Upper` to convert "order ≥ m" to "there is `a ≥ m` with exact order `a`",
applies `LowerShort` for the short model, and transports the independent points back
along the variable change; `lower_of_short` yields `Lower`.

**8. The assembled rank theorem.**
`lean/OAI/NumberTheory/BSD/RADCOM.lean:9–26`:

```lean
/-- The rank identity (on the given curve), including existence and uniqueness
of the L-function. -/
public theorem main : MainStatement :=
  Join.MainStatement

/-- The lower bound on the point rank. -/
public theorem lower : Lower :=
  Join.Lower

/-- Vanishing to order at least `m` gives `m` points on that curve
independent modulo torsion. -/
public theorem independent
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    (L : ℂ → ℂ) (hL : EllipticRank.IsLFunction E L)
    (m : ℕ) (hm : (m : ℕ∞) ≤ analyticOrderAt L 1) :
    ∃ P : Fin m → E.toAffine.Point,
      ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0 :=
  independent_of_short EllipticRank.upper Join.LowerShort E hE L hL m hm
```

Role: the three public exports of the BSD rank development.  `Join.Part24.lean:183–187`
defines `Join.MainStatement := of_bounds Join.EllipticRank.Upper Join.Lower`, and
`Join.Part01.lean:54–56` sets `Join.EllipticRank.Upper` to the external
`EllipticRank.upper`.

### 3.2 The lower-bound construction (items 9–13)

**9. The `RADCOM` spine.**
`lean/OAI/NumberTheory/BSD/RADCOM/Hub/Spine.lean:96–109` (statement; proof at 110–168):

```lean
set_option maxHeartbeats 1000000 in
public theorem lowerShort
    [UPTheory] [EvalTheory]
    -- stages
    [Tower.Existence] [C04.Construction] [C06.Stage] [C07.Stage]
    [C09.Spine] [C10.Spine] [C11.Stage]
    [C12.Installer] [C12.Stage] [C13.Stage] [C15.Stage]
    -- additional inputs
    [PermService] [RestrictionTheory]
    [Coh.CoordTheory] [Coh.Limit.Theory.{0}] [Coh.Limit.DiagTheory.{0}]
    [PhaseRF.PushThm] [BookData.Keep] [Coh.IsoSatService.{1}]
    [Split.Spine.{1}] [C08.OptimizerTheory] [C08.PadTheory]
    [C08.Persistence] [C08.PhasePriceTheory] :
    LowerShort := by
  …
```

The proof (lines 110–168) performs the following sequence, each line calling a stage
interface (the comments are in the source):

1. `Tower.exists_tower E` — choose a tower for the curve.
2. `C04.Construction.simultaneous s ⟨_, mem .E⟩` with
   `s = {T.E, Curve.aux}` — one system for both colours (the curve and the auxiliary
   curve), producing `P, W` and packets for both (line 117–118).
3. `C06.Stage.build T W P sep …` — build tests `Y`, tags, and packets (line 119–120).
4. `C07.Stage.build` on the composite input (`primes`, `hY`, `tag`, `hK`, `supply`) —
   produce `G : QGroup`, `R : Rotation`, with `G.Full`, `R.Haar`, `R.Trace`, ready and
   primed phases (lines 122–125).
5. `C09.Spine.room ha hord hG trc ⟨_, ready⟩` — produce tapes and a room
   `r : C10.Room W G a` (line 128).
6. `Hub.Spine.inner W` — construct the inner limit `V`, the joint `J`, shifted `δ`
   with coordinates (lines 131–132; theorem at lines 56–73).
7. `Hub.Spine.calibrate δ ha hG (perm W sep) R.rotor.padSupply room` — calls
   `C10.Spine.realize` and `C11.Stage.realize` to produce `D₀, L, R, c` with
   `c : C12.CalBase D₀ a (Fin (4*a)) (ZSeq G ι)` and `c.Valid R` (lines 133–134;
   theorem at 77–92).
8. `C12.Installer.install L` — install the final limit `D` over `V`, a joint `N`,
   and `i` (lines 151–152).
9. `C12.Stage.align T ha hG R' R'.rotor.padSupply pres valid flatten i hY'` —
   produce a calibrated and aligned spectrum `S` (lines 159–161).
10. `C13.Stage.exists_mix i.toStrong Y' R' K S setup primed' calib aligned` — produce
    a mixed system `mix` with `Core`, `Energy`, `Transfer`, `Copies`, `Translates`
    (lines 166–167).
11. `C15.Stage.points P mix ⟨ha, sat, book'', scalars N good.free, setup.good, setup.aux⟩`
    — produce the points (line 168).

Role: the concrete assembly of the lower bound from the `C04`–`C15` stages.

**10. The C16 milestone blueprint.**
`lean/OAI/NumberTheory/BSD/C04/Milestone.lean:17–18`,
`C07/Milestone.lean:13–15`, `C12/Milestone.lean:12–15`, `C13/Milestone.lean:56–57`,
`C14/Milestone.lean:64–69`, `C15/Milestone.lean:11–12`:

```lean
-- C04/Milestone.lean:17-18
def Milestone (X : Case) : Prop :=
  ∀ M : Geo, ∃ S : ArithSys, S.A.Dense ∧ S.A.Trimmed ∧ S.Tests ∧ Rich S X.E ∧ Rich S M

-- C07/Milestone.lean:13-15
def Milestone (X : Case) : Prop :=
  ∃ (S : ArithSys) (G : PhaseGroup),
    S.A.Dense ∧ S.A.Trimmed ∧ S.Tests ∧ Nonempty (Payload S X.E G)

-- C12/Milestone.lean:12-15
def Milestone [RFClosed] (X : Case) : Prop :=
  ∃ (S : ArithSys) (G : PhaseGroup) (p : C07.Payload S X.E G)
    (h : p.r.IsLawful) (I : Type) (s : (p.deck h).Screen I),
    S.Tests ∧ s.Goal X.E X.a

-- C13/Milestone.lean:56-57
def Milestone (X : Case) : Prop :=
  ∃ (S : ArithSys) (F : Bank X S) (C : ℝ), S.Tests ∧ 0 < C ∧ Supply F C

-- C14/Milestone.lean:64-69
def Milestone (X : Case) : Prop :=
  ∃ S : ArithSys, ∃ F : Mixed.Bank X S,
  ∀ R₀ : ℝ, ∃ (p : Nat.Primes) (R : ℝ) (W : ℚ),
    X.E.Good p ∧ 0 < R ∧ R₀ ≤ R ∧ 1 ≤ W ∧
    ∀ i : Fin X.a, ∃ c : ℤ,
      R ≤ |(c : ℝ)| ∧ Return F p R W i c ∧ Compare F p R i c

-- C15/Milestone.lean:11-12
def Milestone (X : Case) : Prop :=
  HasPoints (ShaFiniteness.Defined X.E ⊥) X.a
```

The `Advance` classes (`C04/Advance.lean:9–10`, `C07/Advance.lean:11–12`,
`C12/Advance.lean:13–14`, `C13/Advance.lean:10–11`, `C14/Advance.lean:10–11`,
`C15/Advance.lean:11–12`) each have one field `step` advancing a milestone by one
stage, and `C16/March.lean:20–27` composes them:

```lean
theorem march : Extraction where
  points X analytic := by
    have h4 := C04.Advance.step X
    have h7 := C07.Advance.step X analytic h4
    have h12 := C12.Advance.step X analytic h7
    have h13 := C13.Advance.step X h12
    have h14 := C14.Advance.step X h13
    exact C15.Advance.step X h14
```

Role: a modular, readable statement layer for the same lower-bound construction as
`Hub/Spine.lowerShort`.  The actual proofs of the `Advance` instances live in
`C04/X/AdvanceFill.lean:102`, `C07/Step.lean:23`, `C12/Spine/AdvanceProof.lean:14`,
`C13/Renew/Proof.lean:105`, `C14/Assemble.lean:74`, `C15/Window.lean:108`.

**11. Independent points and the exact-order statement `EPS`.**
`lean/OAI/NumberTheory/BSD/C16/Pts.lean:12–13, 19–20, 59–60`:

```lean
def HasPoints (E : Type) [AddCommGroup E] (n : ℕ) : Prop :=
  ∃ P : Fin n → E, ∀ v : Fin n → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0

theorem iff_independent :
    HasPoints E n ↔ ∃ P : Fin n → E, LinearIndependent ℤ P := by …

theorem le_rank (h : HasPoints E n) : (n : Cardinal) ≤ Module.rank ℤ E :=
  Module.le_rank_iff.mpr (iff_independent.mp h)
```

`lean/OAI/NumberTheory/BSD/C16/EPS.lean:21–46`:

```lean
/-- Points independent modulo torsion from order at least `m`. -/
def PointsStatement : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∀ L : ℂ → ℂ, EllipticRank.IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        HasPoints E.toAffine.Point m

class EPS : Prop where
  exact_order : ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∀ L : ℂ → ℂ, EllipticRank.IsLFunction E L →
      ∀ a : ℕ, 0 < a → analyticOrderAt L 1 = (a : ℕ∞) →
        HasPoints E.toAffine.Point a

theorem EPS.points (h : EPS) (u : EllipticRank.Upper) : PointsStatement := by
  intro E hE L hL m hm
  obtain ⟨a, ha, _⟩ := ((u E hE).2 L hL).2
  have hpts : HasPoints E.toAffine.Point a := by
    rcases Nat.eq_zero_or_pos a with hz | hp
    · rw [hz]
      exact HasPoints.zero _
    exact h.exact_order E hE L hL a hp ha
  rw [ha] at hm
  exact hpts.mono (by exact_mod_cast hm)

theorem EPS.lower (h : EPS) (u : EllipticRank.Upper) : Lower :=
  fun E hE L hL m hm => (h.points u E hE L hL m hm).le_rank
```

Role: `EPS` is the "exact positive order" form of the lower bound; with `Upper` it
implies `PointsStatement` and `Lower`.  `Central/Closed.lean:7–9` proves
`OAI.NumberTheory.BSD.EPS` from `RADCOM.independent`.

**12. Extraction and analytic-input establishment.**
`lean/OAI/NumberTheory/BSD/C16/Reduction.lean:15–24`:

```lean
class Extraction : Prop where
  points : (X : Case) → AnalyticInput X.E X.a → HasPoints (ShaFiniteness.Defined X.E ⊥) X.a

theorem eps [Extraction] [EstablishAnalyticInput] : EPS := by
  constructor
  intro E hE L hL a pos order
  obtain ⟨G, ⟨e⟩, h⟩ := BSD.C16.normalize E
  rw [h] at hL
  exact (Extraction.points ⟨G, a, pos⟩
    (EstablishAnalyticInput.step G a L hL order)).transport e
```

`lean/OAI/NumberTheory/BSD/C16/AnalyticDef.lean:10–15`:

```lean
/-- Deduce the analytic inputs for the same curve, L-function and multiplicity. -/
class EstablishAnalyticInput : Prop where
  step (E : RankCircuits.EC.Geo) (a : ℕ) (L : ℂ → ℂ) :
    EllipticRank.IsLFunction (E.over ℚ) L →
    analyticOrderAt L 1 = (a : ℕ∞) →
    AnalyticInput E a
```

Role: `Extraction` is the arithmetic construction from the analytic input to
independent points of `ShaFiniteness.Defined X.E ⊥` (the rational point group of the
short model); `EstablishAnalyticInput` is the analytic bridge from the L-function
order to `AnalyticInput`.  Together they give `EPS`, hence `Lower` via item 11.

**13. Normalizing an arbitrary curve to a `Geo` model.**
`lean/OAI/NumberTheory/BSD/C16/Normalize.lean:100–109`:

```lean
/-- Interface: Optional change of model preserving points and L-functions. -/
public theorem normalize (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ G : Geo, Nonempty ((ShaFiniteness.Defined G ⊥) ≃+ E.toAffine.Point) ∧
      EllipticRank.IsLFunction E = EllipticRank.IsLFunction (G.over ℚ) := by
  obtain ⟨G, c, hc⟩ := geo_of_curve E
  have hg := geo_equiv G
  rw [← hc] at hg
  refine ⟨G, hg.map (·.trans (RankCircuits.HW.VC.equiv E c)), ?_⟩
  rw [← hc]
  exact isLFunction_variableChange E c
```

Role: reduces a general elliptic curve over $\mathbb Q$ to the `Geo` model used by the
`Case` structure, preserving the point group and the L-function (via the invariance of
local factors under variable change, `localFactor_variableChange`, lines 49–62, and
`isLFunction_variableChange`, lines 64–68).

### 3.3 The analytic input (items 14–17)

**14. The `AnalyticInput` conditions.**
`lean/OAI/NumberTheory/BSD/AnalyticInput.lean:39–56`:

```lean
/-- Sum over primes and their squares with ramp test function, NO discount. -/
def rampSum (s : Finset Nat.Primes) (b : Nat.Primes → ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ s, ∑ j ∈ ({1,2} : Finset ℕ), ppWeight p j * b p j * max (x - ppTime p j) 0

/-- Analytic inputs for curve `E` and multiplicity `a`. -/
structure AnalyticInput (E : Geo) (a : ℕ) : Prop where
  second (B : ℝ) :
    ∃ Y, B < Y ∧ ∀ t < Y,
      (∑ p ∈ primesOC t Y, primeMass p * ((frobTrace E p : ℝ)^2 / p.val - 3/2)) ≤ 0
  rampE :
    ∃ S₀ ∈ (cofinite : Filter Nat.Primes), ∀ S ⊆ S₀, S ∈ cofinite →
      ∃ c C : ℝ, ∀ x : ℝ, 0 ≤ x → ∀ s : Finset Nat.Primes,
        (∀ p, logp p ≤ x → (p ∈ s ↔ p ∈ S)) →
        |rampSum s (frobPower E) x - (-(a : ℝ)*x^2/2 + c*x)| ≤ C
  rampZ (S : Set Nat.Primes) (h : S ∈ cofinite) :
    ∃ c C : ℝ, ∀ x : ℝ, 0 ≤ x → ∀ s : Finset Nat.Primes,
      (∀ p, logp p ≤ x → (p ∈ s ↔ p ∈ S)) →
      |rampSum s (fun _ _ => 1) x - (4*(Real.exp (x/2) + Real.exp (-x/2)) + c*x)| ≤ C
```

with `frobTrace E p = p + 1 - #E(ℤ/p)` and `frobPower` the power traces in unitary
normalization (lines 16–23), and `primeMass p = log p / p` (`LogPrime.lean:19–22`).
Role: the three analytic hypotheses (`second`, `rampE`, `rampZ`) that the arithmetic
construction extracts from the L-function.

**15. Chebotarev and window PNT interfaces.**
`lean/OAI/NumberTheory/BSD/Chebotarev.lean:69–89` defines `class Chebotarev : Prop`
with four `Tendsto` fields (`window`, `theta`, `window_emb`, `theta_emb`) asserting the
asymptotic density of Frobenius classes in short logarithmic windows
`primesOC (x+a) (x+b)`, with target `(b-a)/[K:ℚ]` and `(e^b-e^a)/[K:ℚ]`.
`lean/OAI/NumberTheory/BSD/WindowPNT.lean:12–15`:

```lean
/-- PNT on translates in log coordinates, with log-prime mass. -/
class WindowPNT : Prop where
  mass (u v : ℝ) :
    Tendsto (fun Y : ℝ => ∑ p ∈ primesOC (Y+u) (Y+v), primeMass p)
      atTop (𝓝 (max (v-u) 0))
```

Role: the prime-distribution inputs.  In the final development `C16/Analytic.lean:19–20`
proves `WindowPNT` from `RankCircuits.Zeta.basic` (`RankCircuits/Analytic/Zeta/PNT.lean`,
PNT for $\zeta$), and `Chebotarev` is supplied by the `RankCircuits.Place`/`HeckeWeil.AR`
trees (see the `Join.Part01` imports `ST.LogChebot`, `HeckeWeil.AR.AngleAPI`, etc.).

**16. Modularity, the completed L-function, and the elliptic Riemann hypothesis.**
`lean/OAI/NumberTheory/BSD/C16/Analytic/Curve.lean:27–35`:

```lean
/-- Choices obtained by modularity for our curve. -/
public structure CurveForm (E : Geo) (N : ℕ) [NeZero N] where
  A : Atlas
  poly (q : Nat.Primes) :
    ((E.over ℚ).baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q
  f : CuspForm (Gamma0 N) 2
  score : Score f A.tune
  w : ℂ
  sign : w = 1 ∨ w = -1
  eqn : fricke N f = -w • (f : ℍ → ℂ)
```

`obtain_form` (lines 39–47) produces a `CurveForm E N` from `XL.Modularity`;
`completion` (lines 64–74) shows `RankCircuits.HW.IsCompletion (E.over ℚ) (plain F.f)
(completed F.f)`; `unique` (lines 76–81) proves any `IsLFunction (E.over ℚ) L` equals
`plain F.f`.  The centered completed function is `def X (z : ℂ) := completed F.f (1+z)`
(line 149), and `CurveForm.spectral` (lines 197–221) proves:

```lean
theorem spectral (har : Arithmetic) {a : ℕ}
    (ha : analyticOrderAt (plain F.f) 1 = a) : Spectral F.X a where
  diff := …
  growth := F.growth
  fe := ⟨_,F.w_ne,F.symmetry⟩
  line z hz := by
    have h := (har (E.over ℚ) inferInstance).2.1 _ _ F.completion _ hz
    simp at h; exact h
  center := …
```

where `Spectral` is (`C16/Analytic/Spectral.lean:26–31`):

```lean
public structure Spectral (X : ℂ → ℂ) (a : ℕ) : Prop where
  diff : Differentiable ℂ X
  growth : SmallGrowth X
  fe : ∃ w : ℂ, w ≠ 0 ∧ ∀ z, X (-z) = w * X z
  line : ∀ z, X z = 0 → z.re = 0
  center : analyticOrderNatAt X 0 = a
```

Role: this is where the elliptic Riemann hypothesis appears — `Spectral.line` says
every zero of the centered completed L-function has real part $0$, i.e. every zero of
the completed L-function has real part $1$.  It comes from
`RankCircuits.Arithmetic` (`har … .2.1`), and `center` records the order of vanishing
at $s=1$ (the analytic rank `a`).

**17. The explicit formula, second moment, and analytic input from modularity.**
`lean/OAI/NumberTheory/BSD/C16/Analytic/Curve.lean:426–435`:

```lean
public theorem estimate (har : Arithmetic) {a : ℕ}
    (ha : analyticOrderAt (plain F.f) 1 = a) :
    ∃ S₀ ∈ (cofinite : Filter Nat.Primes), ∀ S ⊆ S₀, S ∈ cofinite →
      ∃ c C : ℝ, ∀ x : ℝ, 0 ≤ x → ∀ s : Finset Nat.Primes,
        (∀ p, logp p ≤ x → (p ∈ s ↔ p ∈ S)) →
        |rampSum s (frobPower E) x - (-(a : ℝ)*x^2/2 + c*x)| ≤ C := by
  …
```

`lean/OAI/NumberTheory/BSD/C16/Analytic/Second.lean:423–437`:

```lean
public theorem second (B : ℝ) :
    ∃ Y, B < Y ∧ ∀ t < Y,
      (∑ p ∈ primesOC t Y, primeMass p * ((frobTrace E p : ℝ)^2 / p.val - 3/2)) ≤ 0 := by
  …
```

`lean/OAI/NumberTheory/BSD/C16/Analytic/Scalar.lean:124–136, 152–156` provides the
$\zeta$ analogues `ScalarRamp.spectral (hp : PNT.Effective) : Spectral X 0` and
`ScalarRamp.estimate (hp : PNT.Effective) (S) (h : S ∈ cofinite) : …` with main term
`4*(exp (x/2) + exp (-x/2)) + c*x`; `Ramp.lean:131–145` proves the explicit formula in
ramp form:

```lean
public theorem explicit_ramp
    (hS : S ∈ cofinite)
    {X : ℂ → ℂ} {a : ℕ} (H : Spectral X a)
    {P : ℝ} (he : Expansion X P T.tone)
    (b : Nat.Primes → ℕ → ℝ) (hb : ∀ q : PP, q.p ∈ S → T.a q = b q.p q.k) :
    ∃ c C : ℝ, ∀ x : ℝ, 0 ≤ x → ∀ s : Finset Nat.Primes,
      (∀ p, logp p ≤ x → (p ∈ s ↔ p ∈ S)) →
      |rampSum s b x -
        (P * (4*(exp (x/2)+exp (-x/2))) + -(a:ℝ)*x^2/2 + c*x)| ≤ C := by
  …
```

Finally `C16/Analytic/Conditional.lean:11–17` assembles the analytic input:

```lean
public theorem conditional
    (har : Arithmetic) (hp : PNT.Effective) (hm : XL.Modularity) :
    BSD.EstablishAnalyticInput where
  step E a L hL ha := by
    obtain ⟨N,hN,⟨F⟩⟩ := CurveForm.obtain_form hm E
    rw [F.unique hL] at ha
    exact ⟨F.second,F.estimate har ha,ScalarRamp.estimate hp⟩
```

and `C16/Analytic.lean:22–25` instantiates it:

```lean
public theorem establish_analytic_input : EstablishAnalyticInput :=
  C16.Analytic.conditional EllipticRank.arithmetic
    (EllipticRank.production EllipticRank.Desk.luxury).1
    RankCircuits.LT.modularity
```

Role: the analytic engine of the lower bound.  `CurveForm.spectral` gives the
Riemann hypothesis and the order; `explicit_ramp` transfers the spectral side to the
prime side (ramp sums over Frobenius powers); `second` supplies the second-moment
deficit; `ScalarRamp` supplies the $\zeta$ kernel; `conditional` packages them into
`EstablishAnalyticInput`.

### 3.4 The comparator bridge (items 18–20)

**18. Matching the Euler product with Mathlib's `E.LSeries`.**
`lean/OAI/NumberTheory/BSD/WeakBSD.lean:31–58`:

```lean
/-- The matching local polynomials determine all coefficients of Mathlib's L-series. -/
private theorem atlas_coeff (E : WeierstrassCurve ℚ) [E.IsElliptic] (A : Atlas)
    (hp : ∀ q : Nat.Primes, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q)
    (n : ℕ) : E.LFunction n = A.coeff n := by
  …

private theorem lSeries_eq (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {L : ℂ → ℂ} (hL : EllipticRank.IsLFunction E L) (s : ℂ) (hs : 3 / 2 < s.re) :
    L s = E.LSeries s := by
  obtain ⟨A, _, hp⟩ := RankCircuits.LT.modularity E inferInstance
  apply (hL.2 s hs).unique
  change HasProd (EllipticRank.localFactor E s) (LSeries (fun n => (E.LFunction n : ℂ)) s)
  unfold EllipticRank.localFactor
  simp_rw [hp, atlas_coeff E A hp]
  exact A.euler hs
```

Role: this is the only place where the comparator's `E.LSeries` meets the internal
`EllipticRank.IsLFunction`; it uses modularity (`RankCircuits.LT.modularity E`) to
obtain an `Atlas` `A` whose local polynomials match the curve's local factors, then
identifies the Euler product with `LSeries (fun n => E.LFunction n)`.

**19. Proving the BSD comparator theorem.**
`lean/OAI/NumberTheory/BSD/WeakBSD.lean:95–104`:

```lean
/-- The **weak Birch and Swinnerton-Dyer conjecture** over `ℚ`, a Clay Millennium Prize Problem. -/
theorem weakBSD : NumberField.WeakBSD E := by
  obtain ⟨hex, hrank⟩ := OAI.NumberTheory.BSD.RADCOM.main E inferInstance
  obtain ⟨L, hL, _⟩ := hex
  obtain ⟨a, ha, hr⟩ := hrank L hL
  refine ⟨L, ⟨fun z => (hL.1.analyticAt z).meromorphicAt, OAI.NumberTheory.BSD.lSeries_eq E hL⟩, ?_⟩
  change Module.rank ℤ E.Point = (a : Cardinal) at hr
  have hf := Module.finrank_eq_of_rank_eq hr
  rw [(hL.1.analyticAt 1).meromorphicOrderAt_eq, ha, ENat.map_natCast, hf]
  rfl
```

Role: the comparator proof.  `RADCOM.main` supplies the unique entire `L` and the
cardinal rank equality; `lSeries_eq` converts `Differentiable` into
`Meromorphic` and agreement with `E.LSeries`; `Module.finrank_eq_of_rank_eq` converts
the cardinal equality to the `finrank` equality required by `WeakBSD`; and
`analyticOrderAt` agrees with `meromorphicOrderAt` because `L` is analytic at 1.

**20. Function-field BSD and Tate divisors.**
`lean/OAI/ArithmeticGeometry/FunctionField/TateForDivisors.lean:61–86` defines
`Kummer P ℓ` (adic $H^2$ with Tate twist 1, Kummer sequence, cycle class `c1`,
compatibility with line bundles); lines 127–134 define `cycleZ` and `cycleQ`;
lines 138–145 state:

```lean
def Surface : Prop :=
  ∃ P : Picard, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ T : Kummer P ℓ,
    ∀ (k : Type) [Field k] [Finite k]
      (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [Smooth f],
    Projective f → Order.krullDim X ≤ 2 →
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (h : (ℓ : k) ≠ 0),
    Set.range (cycleQ f Ω T h) =
      {x | T.pullQ (galMap f (geometric k Ω)) x = x}
```

`lean/OAI/ArithmeticGeometry/FunctionField/BirchSwinnertonDyer.lean:53–63, 66–89,
92–101` defines `Sha`, `formula`, `Result`, `ForBase`, and `Birch`:

```lean
def Birch : Prop :=
  ∃ (P : Picard) (T : AllPrimes),
    ∀ B : Curve,
    ∃ _ : B.Good,
      @ForBase P T B B.canonical
```

with `Result` conjoining `sha : Finite (Sha A R)`, `mw : Module.Finite ℤ A.points`,
`torsion : Finite A.tor`, `dual`, `heights`, `neron`, `polynomials`, `rational`, and
`leading : … Leading (L B num den) A.rank (formula A R D reg M (V M) : ℂ)` (lines
66–89).  The internal structure `TheoremA` is
`lean/OAI/AlgebraicGeometry/FunctionFieldBSD/BirchSwinnertonDyer.lean:118–122`:

```lean
class TheoremA : Prop where
  coverage : BSD.Covers
  /-- Finiteness for the definition of degree. -/
  lines (B : Base) (L : B.X.Line) : BSD.FiniteCoh B L.toMod
  bsd (B : Base) (A : AGp (Sp B.K)) (hA : A.AbVar) : BSD.Claim B A
```

and the comparator theorems are the short wrappers in
`lean/OAI/AlgebraicGeometry/FunctionFieldBSD/Comparator.lean:18–55, 57–65, 70–98`.
Role: the function-field/Tate half of the family.  The mathematical content is
assembled in the `Assembly` and `StatementComparison` modules; the statement layer
and comparator wrappers are small.

### 3.5 Supporting definitions in the BSD top level

Several top-level files are not on the final proof path of `MainStatement` but carry
definitions used by the stage trees and worth naming:

* `Curve.lean:18–29`: for `E : Geo`, `E.over R` is the Mathlib Weierstrass curve
  `(shortCurve E.a E.b).map (Int.castRingHom R)`; `admissible` and the
  `IsElliptic` instance for `E.over F` in characteristic zero.
* `AuxCurve.lean:65–93`: `auxCurve : Geo` with `auxCurve.a = -1`, `auxCurve.b = 0`,
  `auxCurve.T.tau = I`, and trivial gauge `auxCurve.T.gauge P Q = 1` — the curve
  $y^2=x^3-x$ with period $\tau=i$.
* `Dyad.lean:12–28, 83–94`: the dyadic subgroup `dyad` of `Pt`, `Dyad := ↥dyad`,
  countability and infiniteness, surjectivity of multiplication by $2^n$, and
  `fiber_card : Nat.card {y : Dyad // (2^n) • y = x} = (2^n)^2`.
* `FParts.lean:12–18`: finite-partition structures `FParts s t` and `FParts₂ s r t`.
* `UltrafilterSum.lean:25–67`: dependent ultrafilter sum `uSum` and its
  `Tendsto`/`Eventually` lemmas, used for iterated ultralimits.
* `Base.lean:12–21`: `Kalg := ↥ShaFiniteness.alg` (algebraic numbers in $\mathbb C$),
  with `IsAlgClosure ℚ Kalg`, `IsAlgClosed`, and `Countable` instances.
* `Chebotarev.lean:69–89`: the `Chebotarev` class quoted in item 15.

---

## 4. What is assumed

### 4.1 Audit method

The audit is source-level (`rg` over all `.lean` files of each fetched tree, plus
`git ls-tree`/`git show` for files outside the sparse checkout).  The commands used
were of the form

```bash
rg -n --glob '*.lean' '\bsorry\b' OAI/NumberTheory/BSD
rg -n --glob '*.lean' '^\s*axiom\b' OAI/NumberTheory/BSD
rg -n --glob '*.lean' 'native_decide' OAI/NumberTheory/BSD
rg -n --glob '*.lean' '\badmit\b' OAI/NumberTheory/BSD
rg -n --glob '*.lean' '^\s*(private\s+|protected\s+)?opaque\b' OAI/NumberTheory/BSD
```

and the analogous commands for `OAI/AlgebraicGeometry/FunctionFieldBSD`,
`OAI/ArithmeticGeometry/FunctionField`, the five comparator files, and the top-level
wrapper files.  `rg -l`/`rg -o | wc -l` were used for counts; every hit listed below
was inspected for context.

### 4.2 Results of the audit

| check | `OAI/NumberTheory/BSD` | `OAI/AlgebraicGeometry/FunctionFieldBSD` | `OAI/ArithmeticGeometry/FunctionField` |
|---|---:|---:|---:|
| `.lean` files | 11,816 | 1,595 | 10 |
| `\bsorry\b` | **0** | **0** | **0** |
| real `axiom` declarations (`^\s*axiom\b`) | **0** | **0** | **0** |
| `native_decide` | **0** | **0** | **0** |
| `\badmit\b` tactics | **0** (25 prose hits in comments) | **0** (8 prose hits) | **0** |
| `unsafe` commands | **0** | **0** | **0** |
| `implemented_by` | **0** | **0** | **0** |
| `@[extern …]` | **0** | **0** | **0** |
| `sorryAx` | **0** | **0** | **0** |
| `Lean.ofReduceBool` / `trustCompiler` | **0** | **0** | **0** |
| `debug.skipKernelTC` | **0** | **0** | **0** |
| `addDecl` / `addAndCompile` / `modifyEnv` / `setEnv` | **0** | **0** | **0** |
| `opaque` declarations | 24 (in 15 files), **all with a `:=` body** | 0 | 0 |
| `partial def` (meta/tactic code) | 51 (in 12 files) | 0 | 0 |
| `decide` occurrences | 1,020 | — | — |
| `set_option` lines | 3,192 | 5 | 1 |

Details:

* **The two `axiom` regex hits in the BSD tree are not axioms.**  They are prose in
  comments: `lean/OAI/NumberTheory/BSD/C03/Place/Dense.lean:17` ends a docstring with
  "…supplies the cylinder axiom.", and
  `lean/OAI/NumberTheory/BSD/RADCOM/C14/Crash/Good.lean:216` reads
  "The block system doesn't require an intersection axiom: …".  No `axiom` command
  occurs in either tree.
* **`admit` hits are English prose**, not the tactic.  Examples:
  `C10/Query/Joint.lean:34` ("They admit a common upper majorant…"),
  `RADCOM/C14/Crash/Good.lean:216` ("doesn't require an intersection axiom"),
  `FunctionFieldBSD/ThickenedCross/SymbolExists.lean:11` ("admit Hor 0
  representatives…").  No `admit` tactic occurrence was found.
* **The 24 `opaque` declarations in BSD all have defining terms** (`opaque foo : T :=
  body`).  Examples: `RADCOM/C02/Book/Enc.lean:132,146`, `RADCOM/Cat/Back/Defs.lean:75`,
  `RADCOM/Cat/Slice/Defs.lean:57,84`, `RADCOM/EC/H/Defs.lean:44,73,84`,
  `RADCOM/EC/H/Groups.lean:86,149,169,189,209,225`, `RADCOM/C09/Chart/Shapes.lean:82`,
  `RADCOM/C11/Graded/Ultra.lean:61`, `RADCOM/C05/Frames/LineCore.lean:53`,
  `RADCOM/MRP/Record/Test.lean:65`, `C02/Fiscal/Ledger.lean:136`,
  `C14/Collision/Rows.lean:33`, `C15/Mixed/Core.lean:55`,
  `RADCOM/C02/Dusk/Fog.lean:55`, `RADCOM/EC/AG/Relative/Defs.lean:98`,
  `RADCOM/EC/H/Boundary.lean:136`, `RADCOM/Cat/Back/Defs.lean:75`.
  They are irreducible definitions (used to limit definitional unfolding), not
  assumptions; the kernel still checks their bodies.  There are **0** `opaque`
  declarations in `FunctionFieldBSD` and `ArithmeticGeometry/FunctionField`.
* **The 51 `partial def`s are all in custom tactic/elaboration support files**
  (`C02/RowCalc.lean`, `Cat/Xfer.lean`, `QMx/Tactic.lean`, `RADCOM/QMat/Tactic*.lean`,
  `RADCOM/Tactic/WtCore.lean`, `RADCOM/Chase/*.lean`, `RADCOM/C02/Dusk/Buy.lean`).
  Some return `MetaM`/`CoreM`/`Expr` values (e.g. `partial def reify (depth : Nat)
  (m : Expr) : …` at `C02/RowCalc.lean:205`), while others compute certificate data
  (`partial def axpy (c : Ctx) (x : Vec) (k : Int) (y : Vec) : Vec` at
  `RADCOM/Chase/Facts.lean:76`, `partial def lookup … : Option Fact` at
  `RADCOM/Chase/Matrix.lean:82`); the resulting proof terms are still checked by
  Lean's kernel.  There are 0 `partial def`s in the function-field tree.
* **Custom tactics** defined in the BSD tree include `rowcalc`
  (`C02/RowCalc.lean:628`), `string_diagram`/`string_diagram!` (`Cat/Wire.lean:110,114`),
  `smc_diagram`/`smc_diagram!` (`Cat/Wire/SMC.lean:168,172`), `xfer` (`Cat/Xfer.lean:456`),
  `kit_apart` (`RADCOM/C10/Actual/Apart.lean:10`), `qmx` (`QMx/Tactic.lean:1030`),
  `wt`/`wt_all_but_first`/`rwₒ` (`RADCOM/Tactic/Wt.lean:123,129`,
  `RADCOM/Tactic/WtCore.lean:622`), `chase` (`RADCOM/Tactic/Chase.lean:162`),
  `gtrop` (`RADCOM/C05/Frames/Tactic.lean:36`), `pmoney`
  (`RADCOM/C04/Seek/Pay.lean:57`), `qmat` (`RADCOM/QMat/Tactic.lean:94`),
  `hmat` (`RADCOM/HMat/Tactic.lean:22`), `hblock` (`RADCOM/HMat/HBlock.lean:86`),
  `flag_at` (`RADCOM/C14/NFlag/Basic.lean:254`).  None calls `addDecl`/`addAndCompile`
  or bypasses the kernel (searched, 0 hits).
* **Options.**  The 3,192 `set_option` lines in BSD are dominated by `autoImplicit`
  (2,441), `backward.isDefEq.respectTransparency` (314), `linter.unusedSectionVars`
  (185), `maxHeartbeats` (109), `maxSynthPendingDepth` (85),
  `synthInstance.maxSize` (26), `synthInstance.maxHeartbeats` (13),
  `linter.checkUnivs` (8), `quotPrecheck` (4), `smartUnfolding` (3),
  `linter.unusedSimpArgs` (1); no option disables kernel checking (`skipKernelTC`
  0).  FunctionFieldBSD has 5 `set_option` lines (3
  `backward.isDefEq.respectTransparency.types`, 2 `maxHeartbeats`); the 10-file
  root has 1 `maxHeartbeats`.

### 4.3 Comparator files and wrapper files

* **Six `sorry`s, all in the comparator statements (by design):**
  `lean/ComparatorChallenges/BSD.lean:57`,
  `lean/ComparatorChallenges/ShaFiniteness.lean:75`,
  `lean/ComparatorChallenges/ShaAV.lean:128`,
  `lean/ComparatorChallenges/FunctionFieldBSD.lean:749`,
  `lean/ComparatorChallenges/TateDivisorsSurface.lean:335` and `:347`.
* **Wrapper/top-level files have no `sorry`**: `OAI/NumberTheory/BSD.lean`,
  `OAI/NumberTheory/BSD/WeakBSD.lean`, `OAI/NumberTheory/ShaFiniteness.lean`,
  `OAI/NumberTheory/ShaAV.lean`, `OAI/NumberTheory/EllipticRank.lean`, and
  `OAI/NumberTheory/ShaCohomology.lean` all have 0 `sorry`, 0 `axiom`,
  0 `native_decide`, 0 `admit`, 0 `opaque`, 0 `unsafe` (grep over the five wrapper
  files; `ShaCohomology.lean` is 11 KB and contains the continuous-cohomology
  evaluation maps `cochain`, `eval`, `rep`, `lift`).
* **The two read-only comparator proofs outside the checkout** also contain no
  `sorry`: `lean/OAI/NumberTheory/ShaFiniteness/Comparator.lean` (0 `sorry`, theorem
  at line 113) and `lean/OAI/NumberTheory/ShaAV/Comparator.lean` (0 `sorry`, theorem
  at line 107), read with `git show`.

### 4.4 `formalization.yaml` entries

`lean/formalization.yaml` registers the six comparator statements (paths relative to
`lean/`):

| comparator config | declaration | file | yaml lines |
|---|---|---|---|
| `BSD.json` | `WeierstrassCurve.Affine.Rat.weakBSD` | `OAI/NumberTheory/BSD/WeakBSD.lean` | 1200–1202 |
| `FunctionFieldBSD.json` | `OAI.ArithmeticGeometry.FunctionField.Comparator.birch_swinnerton_dyer` | `OAI/AlgebraicGeometry/FunctionFieldBSD/Comparator.lean` | 1584–1586 |
| `ShaAV.json` | `SAV.AbVar.finite_tateShafarevich` | `OAI/NumberTheory/ShaAV/Comparator.lean` | 2100–2102 |
| `ShaFiniteness.json` | `WeierstrassCurve.Affine.Rat.finite_tateShafarevich` | `OAI/NumberTheory/ShaFiniteness/Comparator.lean` | 2104–2106 |
| `TateDivisorsSurface.json` | `OAI.ArithmeticGeometry.FunctionField.Comparator.tate_divisors_surface` | `OAI/AlgebraicGeometry/FunctionFieldBSD/Comparator.lean` | 2224–2226 |
| `TateDivisorsSurface.json` | `OAI.ArithmeticGeometry.FunctionField.Comparator.tate_divisors_surface_integral` | `OAI/AlgebraicGeometry/FunctionFieldBSD/Comparator.lean` | 2228–2230 |

All five JSON configs set

```json
"permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
"enable_nanoda": false
```

(the order varies in the ShaAV/ShaFiniteness configs, content identical).  These are
the three standard Lean/Mathlib axioms; no extra axiom is permitted by the comparator
configuration.

### 4.5 External inputs not audited here

The following trees are imported by the audited trees but are **not** in the sparse
checkout (file counts from `git ls-tree -r --name-only HEAD`):

| tree | files | why it matters |
|---|---:|---|
| `OAI/NumberTheory/EllipticRank` | 2,124 | proves `EllipticRank.upper` (the whole upper bound `Upper`) |
| `OAI/NumberTheory/RankCircuits` | 4,691 | `Arithmetic` (= `RankBound` ∧ `EllipticRH` ∧ `Radial`), `XL.Modularity`, `Zeta.basic`/`PNT.Effective`, `HW.exists_short`, `LT.modularity` |
| `OAI/NumberTheory/HeckeWeil` | 861 | analytic/special-function inputs (`E1`, `AR`, …) |
| `OAI/NumberTheory/Transcendence` | 12,033 | imported by 1,423 import lines of `FunctionFieldBSD` and 21 of `BSD` |
| `OAI/NumberTheory/ExtendedRiemannHypothesis` | 631 | imported by 44 import lines of `BSD` |
| `OAI/NumberTheory/StrongArtin` | 10 | imported by 2 lines of `BSD` |
| `OAI/NumberTheory/ShaFiniteness` | 1,155 | proves `ShaFiniteness.main` (not in checkout; comparator and Statement read via `git show`) |
| `OAI/NumberTheory/ShaAV` | 704 | proves `SAV.main : Theorem1_2` and `SAV.cor10` (not in checkout; comparator/Statement read via `git show`) |

The key external statements (read from `HEAD` via `git show`) are:

* `RankCircuits/HW` (`OAI/NumberTheory/RankCircuits/Arithmetic.lean`):
  `IsLFunction`, `IsCompletion`, `RankBound`, `EllipticRH` ("every zero of the
  completed function is on the line Re s = 1"), `Radial`, and
  `Arithmetic := ∀ E, E.IsElliptic → RankBound E ∧ EllipticRH E ∧ Radial E`.
* `XL.Modularity` (`OAI/NumberTheory/RankCircuits/XL/Modularity.lean`):
  every elliptic curve over ℚ admits a weight-two cusp form on some Γ₀(N) with
  q-expansion matching the full Euler product at all primes and a Fricke sign.
* `Zeta.basic : PNT.Basic` and `Zeta.effective (rh : RH ℚ) : PNT.Effective`
  (`OAI/NumberTheory/RankCircuits/Analytic/Zeta/PNT.lean`).

Whether these external trees are `sorry`-free was **not** checked.  The audit in
§4.2–§4.4 covers only `OAI/NumberTheory/BSD`,
`OAI/AlgebraicGeometry/FunctionFieldBSD`, `OAI/ArithmeticGeometry/FunctionField`,
the five comparator files, the top-level wrapper files, and the two comparator proof
files read via `git show`.

---

## 5. What is not formalized and caveats

### 5.1 Scope statements in `docs/386.md`

`lean/docs/386.md` describes four papers (lines 5–8) and makes the following scope
assertions:

* `docs/386.md:12`: "For every elliptic curve E over ℚ, the rank of E(ℚ) equals the
  order of vanishing of L(E,s) at s=1."  This is the BSD comparator statement (§1.1).
* `docs/386.md:14`: "The Tate–Shafarevich group of every abelian variety over a number
  field is finite. For each prime p, Lean also proves that the p-primary Selmer corank
  equals the Mordell–Weil rank."  The first sentence is the ShaAV comparator (§1.3);
  the Selmer-corank sentence has **no comparator entry** in the table of lines 26–31.
  The ShaAV tree (not in the sparse checkout) contains a Selmer development:
  `ShaAV/Statement/Selmer.lean` defines `Zn`, `Bn`, `Hn`, `resHn`, `Sel`,
  `transition` and the directed system `i ↦ A.Sel K (p^i)`;
  `ShaAV/Statement/SelmerAlgebra.lean:28` defines
  `def corank := Module.rank ℤ_[p] (S →+ QpZp p)`; and
  `ShaAV/Selmer/Conclusion.lean:14` is `theorem conclude [MW] [ShaFinite] [PowAPI] :
  Corollary1_10`.  We did not trace the exact corank theorem.
* `docs/386.md:16`: "For every elliptic curve over ℚ, every zero of its completed
  L-function has real part 1. Lean proves this elliptic Riemann hypothesis as part of
  the rank argument. The third paper's extension to higher symmetric powers is not
  part of this formalization."  The elliptic RH appears as `EllipticRH` in
  `RankCircuits/Arithmetic.lean` and as `Spectral.line : ∀ z, X z = 0 → z.re = 0` in
  `C16/Analytic/Spectral.lean:26–31`, used in `CurveForm.spectral`
  (`C16/Analytic/Curve.lean:197–221`).  There is no comparator statement for the RH
  paper and no formalization of symmetric powers in the examined trees.
* `docs/386.md:18`: full BSD over global function fields, including finiteness of Sha
  and the predicted leading coefficient.  This is the `FunctionFieldBSD` comparator
  (§1.4) and the internal `TheoremA`/`Claim` development.
* `docs/386.md:20`: Tate conjecture for divisors on smooth projective schemes of
  dimension ≤ 2 over finite fields, with ℚ_ℓ and ℤ_ℓ coefficients; the extension to
  smooth proper varieties of arbitrary dimension over finitely generated fields of
  positive characteristic is outside scope.  This is the `TateDivisorsSurface`
  comparator (§1.5); no formalization of the arbitrary-dimension/finitely-generated
  extension was found in the examined trees.

### 5.2 What is not in the sparse checkout

As noted in §1 and §4.5, the ShaFiniteness (1,155 files), ShaAV (704 files),
EllipticRank (2,124 files), RankCircuits (4,691 files), HeckeWeil (861 files),
Transcendence (12,033 files), ExtendedRiemannHypothesis (631 files) and StrongArtin
(10 files) trees are in `HEAD` but not in the sparse worktree.  The combination of
`lean/OAI/NumberTheory/BSD`, `lean/OAI/AlgebraicGeometry/FunctionFieldBSD` and
`lean/OAI/ArithmeticGeometry/FunctionField` is not closed under imports.  The
assumption audit of §4 is therefore an audit of the *family 386 tree that was
checked out*, not of the whole dependency closure.

### 5.3 Statement-level caveats

1. **Weak vs. strong BSD.**  The BSD comparator (`BSD.lean`) is the *weak* rank
   equality with a meromorphic continuation; it does not assert the analytic
   continuation is entire, the functional equation, the leading coefficient, the
   Tamagawa/regulator formula, or finiteness of Sha.  The internal `MainStatement`
   proves uniqueness/existence of an *entire* L-function (`Differentiable ℂ`) and
   cardinal rank equality; the bridge `WeakBSD.lean:96–104` is checked source, but the
   entire-ness comes from `EllipticRank.IsLFunction` (`Differentiable ℂ`), which is
   stronger than `Meromorphic`.  This is consistent with the standard theorem for
   elliptic curves over ℚ (via modularity), but a reader should note that the
   comparator statement alone is the weaker formulation.
2. **Rank as `finrank` vs. `Cardinal`.**  The comparator uses
   `Module.finrank ℤ E.Point` (a natural number), while the proof uses
   `Module.rank ℤ E.Point` (a cardinal).  The conversion is
   `Module.finrank_eq_of_rank_eq` in `WeakBSD.lean:102`; the existence of a finite
   order `a : ℕ` from `Upper` supplies finiteness.
3. **Two definitions of Sha.**  `ComparatorChallenges/ShaFiniteness.lean` defines
   `tateShafarevich` inside `continuousCohomology 1 W.galoisRepresentation` for the
   discrete geometric-point module; the internal `OAI.NumberTheory.ShaFiniteness.Sha`
   is the kernel of localization on crossed homomorphisms `cocycles/coboundary`
   (`ShaFiniteness/Statement.lean:74–90, 179–181`).  The comparator proof
   (`ShaFiniteness/Comparator.lean:113`) proves an injection `toSha` between them using
   local coboundaries (`local_coboundary`), so finiteness of the internal group implies
   finiteness of the continuous-cohomology group.  This is a genuine bridge; we did
   not audit the internal tree.
4. **ShaAV packaging.**  `ComparatorChallenges/ShaAV.lean` defines `AbVar k` as a
   proper geometrically integral group object over `Spec k` (lines 34–50) and
   `tateShafarevich` in continuous cohomology (lines 118–124); the proof maps it into
   `A.Sha k` of the ShaAV statement theory (`ShaAV/Statement/Finiteness.lean:34–35`
   for `Theorem1_2`).  Not audited beyond the comparator file.
5. **Function-field BSD packaging.**  `Comparator.birch_swinnerton_dyer`
   (`FunctionFieldBSD.lean:721–749`) bundles the existence of the cohomology/Picard
   theory `P`, the local-polynomial data `T`, the restriction system `Restrictions A`
   and the volume data `VolumeData M` inside the statement.  The internal `Birch`
   (`BirchSwinnertonDyer.lean:97–101`) is an existential over `P`, `T`, `B`, `Good`,
   `B.Completions`, `B.Degrees P`; `Result` (`:66–89`) is the per-variety conjunction.
   A reader should check that `Restrictions`/`Sha` and `formula` faithfully encode the
   intended Tate–Shafarevich group and BSD leading coefficient; the statement is
   faithful at the level of the displayed formula and finiteness/rank/leading-coefficient
   assertions, but it is a *packaged* existence statement, not a bare equality.
6. **Tate divisors are schematic.**  `TateDivisorsSurface.lean:327–334, 339–346`
   quantify `∃ P : Picard, ∀ ℓ, ∃ T : Kummer P ℓ` outside the geometric quantifiers.
   `Kummer P ℓ` (`TateForDivisors.lean:61–86`) is a structure containing an adic
   cohomology theory, Kummer sequences, cycle classes and compatibilities; the
   theorem says the cycle-class image is the Frobenius invariants *for that chosen
   `Kummer` structure*.  This is the standard way to state a cohomological comparison
   without fixing a particular construction, but it is weaker than a construction of
   the theory from scratch, and the proof (`Comparator.lean:70–98`) reduces the
   integral statement to the internal `Mu.conclusion_surface` machinery.
7. **The two lower-bound developments.**  `C16/March.march : Extraction`
   (`C16/March.lean:20–27`) and `C16/Reduction.eps` (`C16/Reduction.lean:18–24`) give
   a clean milestone blueprint (C04 → C07 → C12 → C13 → C14 → C15), but
   `OAI/NumberTheory/BSD/Central/Closed.lean:7–9` proves `EPS` from
   `RADCOM.independent`, and `BSD.lean` / `RADCOM.lean` route through
   `RADCOM/Hub/Spine.lowerShort`.  `C16.march` is not referenced by the final
   `main`; it is an alternative statement layer whose `Advance` instances are proved
   in the separate `C04/X/AdvanceFill.lean`, `C07/Step.lean`,
   `C12/Spine/AdvanceProof.lean`, `C13/Renew/Proof.lean`, `C14/Assemble.lean`,
   `C15/Window.lean`.  A reader must not confuse the blueprint with the assembled path.
8. **Obfuscated internal names.**  Most internal files and declarations use
   anonymized names (`C02`–`C16`, `RADCOM`, `Borel`, `Chime`, `Fiscal`, `Boreal`,
   `Fitting`, `Tape`, `Packet`, `Rig`, `Coh`, `Ultra`, …).  The statements are exact,
   but the mathematical meaning of many abstractions (e.g. `ArithSys`, `PacketSys`,
   `Coh`, `Joint`, `Rig`, `Screen`, `Bank`, `Placement`) is only documented by short
   module docstrings.  A mathematician cannot verify the intended proof without
   reverse-engineering thousands of files.  This is the main obstacle to treating the
   Lean development as a checked mathematical paper.
9. **No kernel/build verification was performed in this environment.**  The checkout
   is pinned to Lean `v4.34.1` (`lean-toolchain`), while the machine has Lean 4.35.0
   and a Mathlib 4.35.0 build at `/opt/mathlib`; the repository has 250,033 files and
   no prebuilt cache, so `lake build` was not attempted (per the brief).  All findings
   are from source inspection, `rg` counts, and `git show` reads.  A `sorry`-free
   source tree does not by itself constitute a kernel-checked proof until the modules
   are built with the pinned toolchain and `#print axioms` is run.
10. **Minor link offsets.**  `docs/386.md` comparator links are one or two lines off
    for some entries: it links `BSD.lean#L53-L56` while `theorem weakBSD` is at
    lines 56–57; `ShaFiniteness.lean#L74` while the theorem spans 74–75;
    `ShaAV.lean#L126-L127` while the theorem spans 126–128.  The
    `FunctionFieldBSD.lean#L721-L748` and `TateDivisorsSurface.lean#L327-L334`,
    `#L339-L346` links match the theorem lines (statements plus the `:= by` line).

---

## 6. Assessment

### 6.1 Does the comparator statement look like the theorem the paper claims?

| result | comparator statement | matches the paper claim? |
|---|---|---|
| BSD rank conjecture over ℚ | `Rat.weakBSD : NumberField.WeakBSD E` (`BSD.lean:56`) | **Yes, as the weak rank equality.**  It states existence of a meromorphic continuation agreeing with `E.LSeries` on Re > 3/2 with order at 1 equal to `finrank` of `E.Point`.  It is weaker than the full BSD formula and weaker than the internal `MainStatement` only in meromorphicity vs. entireness; the internal proof establishes the entire L-function and cardinal rank equality, and the wrapper checks the conversion. |
| Sha finiteness for elliptic curves over ℚ | `Rat.finite_tateShafarevich` (`ShaFiniteness.lean:74`) | **Yes.**  Finiteness of the kernel of localization in continuous Galois cohomology at all places.  The definition matches the standard Tate–Shafarevich group; the proof goes through an injection into the crossed-homomorphism model. |
| Sha finiteness for abelian varieties over number fields | `SAV.AbVar.finite_tateShafarevich` (`ShaAV.lean:126–127`) | **Yes.**  All abelian varieties over arbitrary number fields, continuous cohomology with discrete geometric points, local triviality at all infinite and finite places. |
| Full BSD over global function fields | `Comparator.birch_swinnerton_dyer` (`FunctionFieldBSD.lean:721–748`) | **Yes, and it is the strongest of the six**: finite Sha, finite generation, finite torsion, dual abelian variety with equal rank, unique height and regulator, Néron model, unique local polynomials, rational continuation, and the exact BSD leading-coefficient formula `c = (#Sha · reg / (#A_tor · #D_tor)) · q^χ · ∏ c_v` with `c ≠ 0` and the limit `f(s)/(s-1)^rank → c`.  The statement is a packaged conjunction; read literally it is exactly the claimed full BSD formula. |
| Tate for divisors, rational | `Comparator.tate_divisors_surface` (`TateDivisorsSurface.lean:327–334`) | **Yes, schematically.**  For smooth projective `X` of dimension ≤ 2 over finite `k`, every prime `ℓ` with `(ℓ : k) ≠ 0`, and algebraic closure `Ω`, the image of the rational cycle map `ℚ_ℓ ⊗ Pic X → H²(geom, ℚ_ℓ(1))` is the geometric-Frobenius invariants. |
| Tate for divisors, integral | `Comparator.tate_divisors_surface_integral` (`TateDivisorsSurface.lean:339–346`) | **Yes, schematically.**  Same with `ℤ_ℓ ⊗ Pic X → H²(geom, ℤ_ℓ(1))`, integral coefficients. |

Overall, the comparator statements are faithful mathematical renderings of the six
claims in `docs/386.md` (with the caveats in §5.3 about weak BSD, packaged
existentials, and the missing Selmer/symmetric-power entries).

### 6.2 Weakest points of the formalization as a reader would see them

1. **Scale and opacity of the proof.**  The BSD tree alone is 11,816 files and
   2.1 million lines; `RADCOM` is 6,383 files.  Names are anonymized and the stage
   interfaces are abstract (`ArithSys`, `PacketSys`, `Coh`, `Joint`, `Rig`, `Screen`,
   `Bank`, `Ultra`), so no human referee can read the proof as mathematics.  This is
   the dominant weakness.  A published "proof map" from the paper's analytic
   arguments to the `C04`–`C15` stages would be needed for a mathematician to trust
   the development.
2. **Un-audited analytic half.**  The `Upper` bound and all modularity/PNT inputs come
   from outside the family checkout:
   `EllipticRank.upper` (2,124-file tree), `RankCircuits.Arithmetic`,
   `RankCircuits.XL.Modularity`, `RankCircuits.Zeta.basic`, and the 12,033-file
   `Transcendence` tree (used by 1,423 import lines of `FunctionFieldBSD`).  The
   audit of §4 does not cover them.  If one of these contains a `sorry` or a
   nonstandard axiom, the family-386 theorems inherit it.  The `formalization.yaml`
   comparator configuration only governs the final declarations' axiom set when
   checked by the comparator tool, which we did not run.
3. **Redundant/parallel lower-bound development.**  `C16/March.march` gives a clean
   six-stage blueprint, but the final `main` uses the separate `RADCOM` assembly
   (`Hub/Spine.lowerShort`) and `Closed.eps` uses `RADCOM.independent`.  The two
   developments can drift; a reader who studies `C16` may not be looking at the proof
   on the critical path.
4. **Packaged statements vs. constructions.**  In the function-field and Tate
   comparators, `Picard`, `Kummer`, `Restrictions`, `VolumeData`, `Neron` and
   `AllPrimes` are existentially quantified and their fields encode many properties.
   This is a legitimate way to state a comparison theorem, but it means the
   comparator's truth depends on the exact field list of `Kummer`/`Restrictions`
   being the intended one; the statements are not bare equations over a fixed
   standard construction.
5. **Definitional bridge work is substantial but only partly documented.**  The
   BSD bridge (`lSeries_eq` via modularity), the Sha bridge (`toSha` injection), the
   ShaAV bridge (`toSha`), and the function-field `StatementComparison` layer are all
   real work; in this paper they are cited by statement and line number, not
   independently verified.
6. **No build in this environment.**  The repo is pinned to Lean 4.34.1 and the
   machine offers 4.35.0/Mathlib 4.35.0, with 250k files and no cache; `lake build` is
   not feasible.  Everything here is source-level evidence.  A reader who wants
   certainty should run the comparator against the pinned toolchain and inspect
   `#print axioms` of the six solution declarations.
7. **Documentation gaps.**  `docs/386.md` mentions the Selmer-corank statement and
   the symmetric-power RH extension, neither of which appears in the comparator
   table; the Selmer development exists in a tree outside the checkout and was not
   audited.  Conversely, the elliptic RH, which is a separate paper in the list, is
   embedded in the rank proof (`RankCircuits.Arithmetic`/`Spectral.line`) and has no
   comparator declaration of its own.

### 6.3 Bottom line

The bones are present and the statements match the claims: six comparator statements
are faithful renderings of the weak BSD rank equality, Sha finiteness (elliptic and
abelian-variety forms), the full function-field BSD formula, and the rational/integral
Tate divisor theorem in dimension ≤ 2.  In the fetched family trees (`BSD`,
`FunctionFieldBSD`, `ArithmeticGeometry/FunctionField`) there are **0 `sorry`s, 0
axioms, 0 `native_decide`s and 0 `admit` tactics**; the only `sorry`s are in the
comparator statements themselves.  The proof terms live in enormous, anonymized stage
trees (`RADCOM` 6,383 files; 11,816 BSD files total) and depend on large un-audited
external trees (`RankCircuits`, `HeckeWeil`, `EllipticRank`, `Transcendence`,
`ExtendedRiemannHypothesis`, `ShaFiniteness`, `ShaAV`).  The formalization therefore
looks like a genuine, machine-assembled proof architecture for the claimed results,
but it is not yet a human-checkable manuscript; its weakest points are the opacity of
the internal stage abstractions, the parallel `C16`/`RADCOM` lower-bound developments,
and the un-audited external analytic trees.

---

## Appendix A. Reproduction notes

* Working directory: `.ultramath/smxvmkf84/m1/` under the project repo.
* Checkout: `/workspace/nucleus/work/projects/p-870b05c7d9a34cc6a7491c6863177ba6/repo/.ultramath/openai-math`
  (`git` root), Lean files under `lean/`.
* Sparse-checkout additions (after `df -h` showed 1.3 GB free; 11 MB fetched):
  `git sparse-checkout add lean/OAI/AlgebraicGeometry/FunctionFieldBSD` and
  `git sparse-checkout add lean/OAI/ArithmeticGeometry/FunctionField`.  Sparse
  patterns after the additions: `lean/ComparatorChallenges`,
  `lean/OAI/NumberTheory/BSD`, `lean/OAI/NumberTheory/Beal`, `lean/docs`,
  `lean/OAI/AlgebraicGeometry/FunctionFieldBSD`,
  `lean/OAI/ArithmeticGeometry/FunctionField` (the first four were pre-existing).
* Counts were obtained with `find … -name '*.lean' | wc -l`, `xargs cat | wc -l`,
  `du -sk`, and `git ls-tree -r --name-only HEAD | wc -l` (250,033 files in the
  repository tree).  Import counts were computed by a Python scan over all `import` /
  `public import` lines.
* `git show HEAD:lean/…` was used to read individual files outside the sparse
  checkout (`EllipticRank/Statement.lean`, `ShaFiniteness/Statement.lean`,
  `ShaFiniteness/Comparator.lean`, `ShaAV/Comparator.lean`,
  `ShaAV/Statement/Finiteness.lean`, `ShaAV/Statement/Selmer.lean`,
  `ShaAV/Statement/SelmerAlgebra.lean`, `ShaAV/Selmer/Conclusion.lean`,
  `RankCircuits/Arithmetic.lean`, `RankCircuits/XL/Modularity.lean`,
  `RankCircuits/Analytic/Zeta/PNT.lean`, `EllipticRank/Main.lean`,
  `EllipticRank/UpperOfArithmetic.lean`).
* No Lean compilation was run.  `lean --version` / toolchain check: the repo's
  `lean/lean-toolchain` is `leanprover/lean4:v4.34.1`; the VM's Lean is 4.35.0.
* All quoted Lean is verbatim from the cited files; line numbers refer to the files
  at commit `25d68c0`.
