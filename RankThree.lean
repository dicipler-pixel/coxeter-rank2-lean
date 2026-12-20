import Mathlib

/-!
# Rank three: the first rank-3 Cartan matrix

`CartanMatrix.A 3` is of finite type (`Matrix.IsFiniteCartan`). This is the first rank-3
statement in the library; everything in `RankTwoClassification.lean` is rank two.

The proof is a Gram-matrix factorisation: `CartanMatrix.A 3 = Bᴴ * B` for the `4 × 3` incidence
matrix `B` of the path with three vertices, and `Matrix.PosDef.conjTranspose_mul_self` turns
trivial kernel of `B` into positive definiteness. No case split on the vector.

Route from swarm member m1 (openai/math/A3 campaign); kept verbatim in
`swarm/submissions/a3-m1.lean`.
-/

set_option autoImplicit false

namespace OperatorFirst.CoxeterRankTwo

open Matrix

/-- `A 3` is the Gram matrix `Bᴴ * B` of the `4 × 3` incidence matrix of the path with
three vertices, so it is positive definite as soon as `B` has trivial kernel. -/
lemma A3_posDef : (CartanMatrix.A 3).PosDef := by
  rw [CartanMatrix.A_three]
  let B : Matrix (Fin 4) (Fin 3) ℤ := !![1, 0, 0; -1, 1, 0; 0, -1, 1; 0, 0, 1]
  have hB : Bᴴ * B = !![2, -1, 0; -1, 2, -1; 0, -1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_four]
  rw [← hB]
  apply Matrix.PosDef.conjTranspose_mul_self
  intro v w h
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  have h2 := congr_fun h 2
  have h3 := congr_fun h 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3
  simp [B] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp_all

/-- The rank-three Cartan matrix `A₃` is of finite type. -/
theorem A3_isFiniteCartan : (CartanMatrix.A 3).IsFiniteCartan := by
  refine
    { diag := by decide
      offDiag_nonpos := by
        intro i j hij
        exact CartanMatrix.A_apply_le_zero_of_ne 3 i j hij
      zero_comm := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [CartanMatrix.A]
      exists_posDef := ?_ }
  refine ⟨fun _ => 1, by simp, ?_⟩
  simpa using A3_posDef

end OperatorFirst.CoxeterRankTwo
