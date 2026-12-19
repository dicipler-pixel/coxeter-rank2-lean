import Mathlib
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.GroupTheory.Coxeter.Matrix

set_option autoImplicit false

namespace OperatorFirst.CoxeterRankThree

open Matrix

/-! ## Rank-three Cartan data and Tits forms -/

/-- The general rank-three Cartan matrix with diagonal 2 and off-diagonal entries `-aᵢⱼ`. -/
def cartan3 (a01 a02 a10 a12 a20 a21 : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, -a01, -a02;
     -a10, 2, -a12;
     -a20, -a21, 2]

/-- The finite rank-three Cartan matrices, taken from Mathlib. -/
def A3 : Matrix (Fin 3) (Fin 3) ℤ := CartanMatrix.A 3
def B3 : Matrix (Fin 3) (Fin 3) ℤ := CartanMatrix.B 3
def C3 : Matrix (Fin 3) (Fin 3) ℤ := CartanMatrix.C 3

/-- The rank-three affine Cartan matrices, oriented so that the named right-hand block is the
finite Cartan matrix of the corresponding type. -/
def affineA2 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, -1, -1;
     -1, 2, -1;
     -1, -1, 2]

def affineC2 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, -1, 0;
     -2, 2, -1;
     0, -2, 2]

def affineG2 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, -1, 0;
     -1, 2, -1;
     0, -3, 2]

/-- The rank-three Cartan matrix of `H₃`, with `φ = (1 + √5)/2 = 2 cos (π/5)`. -/
noncomputable def H3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, -1, 0;
     -1, 2, -((1 + Real.sqrt 5) / 2);
     0, -((1 + Real.sqrt 5) / 2), 2]

/-- The rank-three Tits quadratic form of an integral Cartan matrix `A` symmetrised by `d`:
the quadratic form of the symmetric matrix `diagonal d * A`. -/
noncomputable def titsQF3 (A : Matrix (Fin 3) (Fin 3) ℤ) (d : Fin 3 → ℤ) :
    QuadraticForm ℝ (Fin 3 → ℝ) :=
  ((Matrix.diagonal (fun i => (d i : ℝ)) * A.map (Int.castRingHom ℝ))).toQuadraticForm'

/-- The same construction for a real Cartan matrix (used for `H₃`). -/
noncomputable def titsQF3R (A : Matrix (Fin 3) (Fin 3) ℝ) : QuadraticForm ℝ (Fin 3 → ℝ) :=
  A.toQuadraticForm'

/-- The pointwise Tits polynomial `∑ᵢⱼ dᵢ Aᵢⱼ xᵢ xⱼ`. -/
noncomputable def titsForm3 (A : Matrix (Fin 3) (Fin 3) ℤ) (d : Fin 3 → ℤ) (x : Fin 3 → ℝ) : ℝ :=
  titsQF3 A d x

@[simp] lemma titsQF3_apply (A : Matrix (Fin 3) (Fin 3) ℤ) (d : Fin 3 → ℤ) (x : Fin 3 → ℝ) :
    titsQF3 A d x = ∑ i : Fin 3, ∑ j : Fin 3, (d i : ℝ) * (A i j : ℝ) * x i * x j := by
  simp only [titsQF3, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diagonal_mul, Matrix.map_apply, Int.coe_castRingHom, smul_eq_mul]
  ring

/-! ## Candidate R3-1: the determinant of a rank-three Cartan matrix -/

theorem cartan3_det (a01 a02 a10 a12 a20 a21 : ℤ) :
    (cartan3 a01 a02 a10 a12 a20 a21).det
      = 8 - 2 * (a01 * a10 + a02 * a20 + a12 * a21)
        - (a01 * a12 * a20 + a02 * a21 * a10) := by
  simp only [cartan3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem A3_det : A3.det = 4 := by
  simp [A3, CartanMatrix.A_three, Matrix.det_fin_three]

theorem B3_det : B3.det = 2 := by
  simp [B3, CartanMatrix.B, Matrix.det_fin_three]

theorem C3_det : C3.det = 2 := by
  simp [C3, CartanMatrix.C, Matrix.det_fin_three]

theorem affineA2_det : affineA2.det = 0 := by
  simp [affineA2, Matrix.det_fin_three]

theorem affineC2_det : affineC2.det = 0 := by
  simp [affineC2, Matrix.det_fin_three]

theorem affineG2_det : affineG2.det = 0 := by
  simp [affineG2, Matrix.det_fin_three]

theorem H3_det : H3.det = 3 - Real.sqrt 5 := by
  simp only [H3, Matrix.det_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [h5]
  ring

/-! ## Candidate R3-2: finite types A3, B3, C3, H3 -/

theorem rank3_A3_posDef :
    (titsQF3 A3 ![1, 1, 1]).PosDef ∧
      sigPos (titsQF3 A3 ![1, 1, 1]) = 3 ∧ sigNeg (titsQF3 A3 ![1, 1, 1]) = 0 := by
  sorry

theorem rank3_B3_posDef :
    (titsQF3 B3 ![1, 1, 2]).PosDef ∧
      sigPos (titsQF3 B3 ![1, 1, 2]) = 3 ∧ sigNeg (titsQF3 B3 ![1, 1, 2]) = 0 := by
  sorry

theorem rank3_C3_posDef :
    (titsQF3 C3 ![2, 2, 1]).PosDef ∧
      sigPos (titsQF3 C3 ![2, 2, 1]) = 3 ∧ sigNeg (titsQF3 C3 ![2, 2, 1]) = 0 := by
  sorry

theorem rank3_H3_posDef :
    (titsQF3R H3).PosDef ∧
      sigPos (titsQF3R H3) = 3 ∧ sigNeg (titsQF3R H3) = 0 := by
  sorry

theorem rank3_A3_isFiniteCartan : A3.IsFiniteCartan := by
  sorry

theorem rank3_B3_isFiniteCartan : B3.IsFiniteCartan := by
  sorry

theorem rank3_C3_isFiniteCartan : C3.IsFiniteCartan := by
  sorry

/-! ## Candidate R3-3: affine types A~2, C~2, G~2 -/

theorem rank3_affineA2_radical :
    (∀ x : Fin 3 → ℝ, 0 ≤ titsQF3 affineA2 ![1, 1, 1] x) ∧
      sigPos (titsQF3 affineA2 ![1, 1, 1]) = 2 ∧
      sigNeg (titsQF3 affineA2 ![1, 1, 1]) = 0 ∧
      QuadraticMap.radical (titsQF3 affineA2 ![1, 1, 1]) = ℝ ∙ ![1, 1, 1] := by
  sorry

theorem rank3_affineC2_radical :
    (∀ x : Fin 3 → ℝ, 0 ≤ titsQF3 affineC2 ![4, 2, 1] x) ∧
      sigPos (titsQF3 affineC2 ![4, 2, 1]) = 2 ∧
      sigNeg (titsQF3 affineC2 ![4, 2, 1]) = 0 ∧
      QuadraticMap.radical (titsQF3 affineC2 ![4, 2, 1]) = ℝ ∙ ![1, 2, 2] := by
  sorry

theorem rank3_affineG2_radical :
    (∀ x : Fin 3 → ℝ, 0 ≤ titsQF3 affineG2 ![3, 3, 1] x) ∧
      sigPos (titsQF3 affineG2 ![3, 3, 1]) = 2 ∧
      sigNeg (titsQF3 affineG2 ![3, 3, 1]) = 0 ∧
      QuadraticMap.radical (titsQF3 affineG2 ![3, 3, 1]) = ℝ ∙ ![1, 2, 3] := by
  sorry

/-! ## Candidate R3-4: general integral rank-three trichotomy and determinant criterion -/

theorem tits3_trichotomy (A : Matrix (Fin 3) (Fin 3) ℤ) (d : Fin 3 → ℤ)
    (hd : ∀ i, 0 < d i) (hsymm : ∀ i j, d i * A i j = d j * A j i)
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0) :
    (0 < A.det → (titsQF3 A d).PosDef ∧ sigPos (titsQF3 A d) = 3 ∧
      sigNeg (titsQF3 A d) = 0) ∧
    (A.det = 0 → (∀ x : Fin 3 → ℝ, 0 ≤ titsQF3 A d x) ∧
      sigPos (titsQF3 A d) = 2 ∧ sigNeg (titsQF3 A d) = 0 ∧
      Module.finrank ℝ (QuadraticMap.radical (titsQF3 A d)) = 1) ∧
    (A.det < 0 → sigPos (titsQF3 A d) = 2 ∧ sigNeg (titsQF3 A d) = 1) := by
  sorry

theorem tits3_posDef_iff_det_pos (A : Matrix (Fin 3) (Fin 3) ℤ) (d : Fin 3 → ℤ)
    (hd : ∀ i, 0 < d i) (hsymm : ∀ i j, d i * A i j = d j * A j i)
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0) :
    (titsQF3 A d).PosDef ↔ 0 < A.det := by
  sorry

theorem isFiniteCartan_iff_det_pos (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hzero : ∀ i j, A i j = 0 ↔ A j i = 0) :
    A.IsFiniteCartan ↔ 0 < A.det := by
  sorry

/-! ## Candidate R3-5: rank-three reflection model, periods and affine drift -/

/-- The rank-three simple reflection `sᵢ` attached to a Cartan matrix `A`. -/
def s3 (A : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  v - (A.mulVec v i) • Pi.single i (1 : ℤ)

/-- The rank-three Coxeter element `s₀ s₁ s₂`. -/
def step3 (A : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  s3 A 0 (s3 A 1 (s3 A 2 v))

/-- Local copy of the generic definitions from `RankTwoCertificate.lean` (polymorphic in `α`). -/
def iter {α : Type*} (f : α → α) : ℕ → α → α
  | 0 => fun x => x
  | n + 1 => fun x => f (iter f n x)

def HasExactPeriod {α : Type*} (f : α → α) (n : ℕ) : Prop :=
  (∀ x, iter f n x = x) ∧
    ∀ m, 0 < m → m < n → ∃ x, iter f m x ≠ x

theorem rank3_A3_exact_period : HasExactPeriod (step3 A3) 4 := by
  sorry

theorem rank3_B3_exact_period : HasExactPeriod (step3 B3) 6 := by
  sorry

theorem rank3_C3_exact_period : HasExactPeriod (step3 C3) 6 := by
  sorry

theorem rank3_affineA2_sq_unipotent (v : Fin 3 → ℤ) :
    step3 affineA2 (step3 affineA2 (step3 affineA2 (step3 affineA2 v)))
      = 2 • step3 affineA2 (step3 affineA2 v) - v := by
  sorry

theorem rank3_affineA2_sq_iterate (n : ℕ) (v : Fin 3 → ℤ) :
    iter (step3 affineA2) (2 * n) v
      = v + (n : ℤ) • (step3 affineA2 (step3 affineA2 v) - v) := by
  sorry

theorem rank3_affineA2_no_positive_period (n : ℕ) (hn : 0 < n) :
    iter (step3 affineA2) n ![1, 0, 0] ≠ ![1, 0, 0] := by
  sorry

end OperatorFirst.CoxeterRankThree
