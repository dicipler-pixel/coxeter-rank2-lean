import Mathlib

set_option autoImplicit false
namespace CoxeterHunt

open Matrix

lemma A3_posDef : (CartanMatrix.A 3).PosDef := by
  rw [CartanMatrix.A_three]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (by decide)
  intro v hv
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra! h
    apply hv
    funext i
    fin_cases i <;> simp_all
  have hquad : star v ⬝ᵥ (!![2, -1, 0; -1, 2, -1; 0, -1, 2] :
      Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v =
      v 0 ^ 2 + (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + v 2 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  rw [hquad]
  rcases hne with h0 | h1 | h2
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 - v 1),
      sq_nonneg (v 1 - v 2), sq_nonneg (v 2)]
  · by_cases h01 : v 0 - v 1 = 0
    · by_cases h12 : v 1 - v 2 = 0
      · have h0 : v 0 ≠ 0 := by
          intro h0
          apply h1
          omega
        nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 - v 1),
          sq_nonneg (v 1 - v 2), sq_nonneg (v 2)]
      · nlinarith [sq_pos_of_ne_zero h12, sq_nonneg (v 0),
          sq_nonneg (v 0 - v 1), sq_nonneg (v 2)]
    · nlinarith [sq_pos_of_ne_zero h01, sq_nonneg (v 0),
        sq_nonneg (v 1 - v 2), sq_nonneg (v 2)]
  · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (v 0),
      sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2)]

theorem A3_isFiniteCartan : (CartanMatrix.A 3).IsFiniteCartan where
  diag := by decide
  offDiag_nonpos := by
    intro i j hij
    exact CartanMatrix.A_apply_le_zero_of_ne 3 i j hij
  zero_comm := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [CartanMatrix.A]
  exists_posDef := by
    refine ⟨fun _ => 1, by simp, ?_⟩
    simpa using A3_posDef

example : True := by
  let P := A3_isFiniteCartan.toRootPairing ℝ
  have hred : P.IsReduced := inferInstance
  have hcrys : P.IsCrystallographic := inferInstance
  have hrs : P.IsRootSystem := inferInstance
  clear hred hcrys hrs
  trivial

end CoxeterHunt
