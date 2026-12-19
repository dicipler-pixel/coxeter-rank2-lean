# d8: faithfulness and the Coxeter presentation

## Top findings

### 1. Reuse the dihedral normal form; determinant supplies the missing parity detector

`DihedralBridge.lean:142-179` proves every `w : (CoxeterMatrix.I m).Group` is
`coxRot m ^ k` or `c0 m * coxRot m ^ k`. Its kernel argument at lines 201-229 uses the
concrete `DihedralGroup` constructors only to distinguish the second form from the identity.

For the integral model, package the images as endomorphisms or matrices. Then:

* the image of a rotation has determinant `1`;
* the image of `c0 * rotation^k` has determinant `-1`, so cannot be the identity;
* `U2_exact`, `U3_exact`, `U4_exact`, and `U6_exact` give the minimal rotation orders.

Mathlib provides `LinearMap.det : (V →ₗ[ℤ] V) →* ℤ`, `LinearMap.det_comp`,
`LinearMap.det_id`, and `Matrix.detMonoidHom`. I `#check`ed the first three and the last;
`Prototype.lean:99` checks that the first simple reflection matrix has determinant `-1`.

**Use:** this is much shorter than proving the general Tits theorem. Adapt
`toDihedral_eq_one_imp`: the odd normal form dies by determinant, and the even one by order
and divisibility. The existing dihedral isomorphism alone does **not** prove faithfulness:
a trivial representation also descends from any presentation.

### 2. A checked representation interface and all six finite crystallographic relation proofs

`Prototype.lean` (in this directory) elaborates under `lean Prototype.lean` with only linter
warnings. It defines

```lean
def integralSimple (a b : ℤ) : Fin 2 → Module.End ℤ V
  | 0 => s1Lin a
  | 1 => s2Lin b

def integralRepresentation {M : CoxeterMatrix (Fin 2)} (a b : ℤ)
    (h : M.IsLiftable (integralSimple a b)) : Representation ℤ M.Group V :=
  M.toCoxeterSystem.lift ⟨integralSimple a b, h⟩

def matrixRepresentation {M : CoxeterMatrix (Fin 2)} (a b : ℤ)
    (h : M.IsLiftable (matrixSimple a b)) : M.Group →* Matrix (Fin 2) (Fin 2) ℤ :=
  M.toCoxeterSystem.lift ⟨matrixSimple a b, h⟩
```

The matrices at `Prototype.lean:42-44` are exactly `s1` and `s2` on column vectors:
`!![-1,a;0,1]` and `!![1,0;b,-1]`. Four `fin_cases`, `norm_num`, and entrywise extensionality
prove `IsLiftable` for all six finite models (`Prototype.lean:53-88`):

| model | Cartan pair | Coxeter matrix |
|---|---:|---|
| `A1 × A1` | `(0,0)` | `CoxeterMatrix.I 0` |
| `A2` | `(1,1)` | `CoxeterMatrix.I 1` |
| `B2/C2` | `(1,2)`, `(2,1)` | `CoxeterMatrix.I 2` |
| `G2` | `(1,3)`, `(3,1)` | `CoxeterMatrix.I 4` |

The direct endomorphism `IsLiftable` proof for `A2` is at `Prototype.lean:31-39`.
`Matrix.toLin'.injective` is checked at lines 96-97, so matrix faithfulness transfers to the
linear action.

**Use:** the relation/lift layer of the next theorem is already worked out, not speculative.

### 3. Exact faithful statement: map injectivity, or the action form

With the checked interface, the general predicate is simply

```lean
def IntegralModelFaithful {M : CoxeterMatrix (Fin 2)} {a b : ℤ}
    (h : M.IsLiftable (integralSimple a b)) : Prop :=
  Function.Injective (integralRepresentation a b h)
```

For `A2`, `Prototype.lean:93-94` checks the concrete target

```lean
Function.Injective (integralRepresentation 1 1 A2_integral_isLiftable)
```

Equivalently, one can state `∀ w, ρ w = 1 → w = 1`, or directly
`∀ w, (∀ v, ρ w v = v) → w = 1`. These formulations are mathematically faithful; there is no
need to introduce a `MulAction` instance merely to state the result. Note that the general
predicate must only be asserted for parameters with the appropriate Coxeter matrix and proof
of faithfulness, not universally for all `a,b,M`.

**Use:** this closes the wording in `LIMITATIONS.md` in a precise and testable way.

### 4. Mathlib's universal property is sufficient for construction, not injectivity

Opened `/opt/mathlib/Mathlib/GroupTheory/Coxeter/Basic.lean` and checked:

* `CoxeterMatrix.IsLiftable` (line 296): `∀ i i', (f i * f i') ^ M i i' = 1`;
* `CoxeterSystem.lift` (line 330): an equivalence between liftable generator maps and monoid
  homomorphisms;
* `CoxeterSystem.lift_apply_simple` (line 350): the lift really sends `simple i` to `f i`;
* `CoxeterSystem.simple_mul_simple_pow` (line 226): source relations;
* `CoxeterSystem.ext_simple` (line 290): uniqueness on generators;
* `CoxeterSystem.wordProd_surjective` (line 387) and induction principles for word arguments.

`Prototype.lean:26-29` uses `lift_apply_simple` successfully. Nothing in these results says
that a lift is injective; that must come from a second, word-detecting argument.

### 5. Existing period certificates convert to group powers with two general APIs

`pow_apply_eq_iterate` and `Module.End.pow_apply` were checked:

```lean
(f ^ n) x = (⇑f)^[n] x
```

The repository's recursive `iter` is propositionally equal to `Function.iterate`; a two-line
induction using `Function.iterate_succ_apply'` was checked in `Checks.lean`.

**Use:** `HasExactPeriod` supplies both `(S1*S2)^n = 1` for `IsLiftable` and the absence of
smaller universal periods needed in the kernel/divisibility argument. For the affine side,
`RankTwoClassification.lean:107-135` supplies the same non-periodicity input for all positive
`a,b` with `a*b=4`.

### 6. Rank-two statements, ranked by implementation size

Here “size” includes missing infrastructure, not just the number of characters.

1. **Tiny, already checked:** `IsLiftable` and `lift` for the six finite models
   (`Prototype.lean`).
2. **Small:** injectivity for one model, preferably `A2` (suggested below).
3. **Small–medium:** injectivity for all six finite models. Reuse the same normal-form,
   determinant, and exact-period argument by cases.
4. **Medium:** the affine infinite-dihedral models `a*b=4`. Define the rank-two matrix with
   off-diagonal `0` (Mathlib's encoding of infinity), generalize the two-coset normal form,
   and use `affine_no_positive_period` plus determinant parity.
5. **Medium–large:** all positive infinite integral rank-two models. The same architecture
   applies, but non-periodicity above four and a uniform parameter/matrix interface remain.
6. **Large:** a general real geometric representation for arbitrary finite `B`; this subsumes
   rank two and rank three instead of treating each type separately.

For item 4, `CoxeterMatrix.I m` cannot be used: by definition its off-diagonal entry is
`m+2`, hence always finite (`Matrix.lean:160-170`). The required custom matrix has entries
`!![1,0;0,1]`. Its off-diagonal Coxeter relation is tautological; involution relations and
faithfulness are the actual work.

### 7. Rank three needs the geometric/Tits layer, not just triples of involutions

A natural generic API, here a **proposed** signature depending on definitions Mathlib does not
yet have, is

```lean
noncomputable def geometricRepresentation {B : Type*} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) : Representation ℝ M.Group (B → ℝ) := ...

theorem geometricRepresentation_injective {B : Type*} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) : Function.Injective (geometricRepresentation M)
```

The standard construction (recalled mathematics; see source caveat below) takes simple roots
`α i`, a form with `B(α i,α j) = -cos(π/M i j)`, and
`σ i x = x - 2 * B x (α i) • α i`. The value `M i j = 0` encodes infinity. Required steps are:

1. define the form and simple roots, prove the diagonal normalization and simple-root linear
   independence;
2. compute every finite two-dimensional subrepresentation to prove `IsLiftable`;
3. obtain the hom by `CoxeterSystem.lift`;
4. prove faithfulness using positive/negative roots or the Tits chamber argument (an element
   acting trivially cannot move a simple root/chamber), not merely preservation of the form;
5. for crystallographic rank-two models, transport faithfulness across the real basis change
   relating the Cartan matrices to the symmetric geometric model.

For `A3`, `B3/C3`, and `H3`, using this general theorem is far smaller than independent word
combinatorics. `H3` especially wants the real geometric model: the repository deliberately has
no integral `H2/H3` model. Positive-definiteness of the Tits form alone is not a faithfulness
proof.

### 8. Root-system representations are reusable, but only after a separate Coxeter bridge

`/opt/mathlib/Mathlib/LinearAlgebra/RootSystem/Hom.lean:614-625` defines
`RootPairing.Equiv.weightHom` and proves `weightHom_injective`.
`RootSystem/WeylGroup.lean:188-194` defines `weylGroupRootRep`, and lines 112-129 identify the
range of the weight representation with the subgroup generated by reflections.

**Use:** once a rank-three model is packaged as a `RootPairing`, its Weyl group already has a
faithful linear representation. But this does not give a hom from `M.Group` or identify that
Weyl group with the Coxeter presentation. That missing identification is a separate theorem;
for `H3`, one would still have to construct the non-crystallographic root pairing and its real
module before this API could help.

## What does not exist

* **No Tits/geometric representation in the Coxeter API.** The TODO in
  `/opt/mathlib/Mathlib/GroupTheory/Coxeter/Basic.lean:68-78` explicitly asks for the standard
  geometric construction and for proving that generated reflection groups are Coxeter groups.
  Searches across the Coxeter and root-system sources found no faithfulness theorem for a lift
  from `M.Group`.
* **No root-system-to-presented-Coxeter dictionary.** Searching for `CoxeterSystem` and
  `CoxeterMatrix` under `Mathlib/LinearAlgebra/RootSystem` found no bridge. Weyl-group
  faithfulness cannot simply be applied to `M.Group`.
* **No named infinite `I₂(∞)` matrix in the Coxeter matrix catalogue.** Zero is documented as
  the infinity encoding, but `CoxeterMatrix.I` always means finite order `m+2`.
* **No additional local implementation found.** Searching readable `*/repo` Lean files for
  `CoxeterSystem`, `CoxeterMatrix.IsLiftable`, and `CoxeterMatrix.I` found only this project's
  `DihedralBridge.lean`.
* The attempted Ceramic web search for a citable external statement of Tits-representation
  faithfulness failed with HTTP 402/payment-required. I therefore do not present an external
  URL or an exact theorem quotation as verified evidence.

## Suggested next theorem

Freeze the one-case faithful action, using the checked definitions:

```lean
theorem A2_integralRepresentation_injective :
    Function.Injective
      (integralRepresentation 1 1 A2_integral_isLiftable) := by
  -- proof still to be supplied
  ...
```

This exact proposition is named `A2IntegralFaithfulnessTarget` at `Prototype.lean:93-94`; the
`def ... : Prop` elaborates, but no injectivity proof is claimed. It is the right size because
its Coxeter matrix is the already-used `I 1`, its relations are checked, its source normal form
already exists, `U3_exact` supplies rotation order three, and determinant parity handles odd
normal forms. The matrix variant is a convenient proof route; transfer through `Matrix.toLin'`
restores the actual `ℤ × ℤ` representation. Proving this first exposes any interface problem
before duplicating the argument for all six finite models.

## Sources

### Opened and checked

* Repository: `HUNT-BRIEF.md`, `RankTwoCertificate.lean`, `DihedralBridge.lean`,
  `RankTwoClassification.lean` (period/linearity/affine sections), `LIMITATIONS.md`, and
  `swarm/Statements.lean`.
* Mathlib: `GroupTheory/Coxeter/Basic.lean`, `GroupTheory/Coxeter/Matrix.lean`,
  `LinearAlgebra/RootSystem/Hom.lean`, `LinearAlgebra/RootSystem/WeylGroup.lean`,
  `LinearAlgebra/Determinant.lean`, `RepresentationTheory/Basic.lean`, and iterate API files.
* Local scratch: `Checks.lean` and the clean `Prototype.lean`; final command
  `lean Prototype.lean` exited 0 (linter warnings only). The `#check` output is in
  `Prototype.out`.

### Recalled, not locally verified as an external theorem

* The standard `B(α_i,α_j)=-cos(π/M_ij)` geometric/Tits construction and its
  positive-root/Tits-chamber faithfulness proof. This is a research direction, not a claim
  that Mathlib contains it. The local Mathlib TODO and APIs above were checked directly.
