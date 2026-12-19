import Mathlib

set_option autoImplicit false
namespace CoxeterHunt

open Matrix

def cartan (a b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![2, -a; -b, 2]

lemma cartan_det (a b : ℤ) : (cartan a b).det = 4 - a * b := by
  simp [cartan, Matrix.det_fin_two]

lemma titsInt_pos (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * b ≤ 3)
    (x y : ℤ) (hxy : (x, y) ≠ 0) :
    0 < 2 * (b : ℤ) * x ^ 2 - 2 * ((a : ℤ) * (b : ℤ)) * x * y + 2 * (a : ℤ) * y ^ 2 := by
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha
  have hbZ : (0 : ℤ) < b := by exact_mod_cast hb
  have habZ0 : (0 : ℤ) < (a : ℤ) * (b : ℤ) := mul_pos haZ hbZ
  have habZ3 : (a : ℤ) * (b : ℤ) ≤ 3 := by exact_mod_cast hab
  have hgap : (0 : ℤ) < 4 - (a : ℤ) * (b : ℤ) := by omega
  have hxy' : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hn
    push_neg at hn
    rcases hn with ⟨rfl, rfl⟩
    exact hxy rfl
  let q : ℤ := 2 * (b : ℤ) * x ^ 2 - 2 * ((a : ℤ) * (b : ℤ)) * x * y + 2 * (a : ℤ) * y ^ 2
  have key_y : 2 * (b : ℤ) * q =
      (2 * (b : ℤ) * x - (a : ℤ) * (b : ℤ) * y) ^ 2 +
        (a : ℤ) * (b : ℤ) * (4 - (a : ℤ) * (b : ℤ)) * y ^ 2 := by
    dsimp [q]
    ring
  have key_x : 2 * (a : ℤ) * q =
      (2 * (a : ℤ) * y - (a : ℤ) * (b : ℤ) * x) ^ 2 +
        (a : ℤ) * (b : ℤ) * (4 - (a : ℤ) * (b : ℤ)) * x ^ 2 := by
    dsimp [q]
    ring
  change 0 < q
  rcases hxy' with hx | hy
  · have htail : 0 < (a : ℤ) * (b : ℤ) * (4 - (a : ℤ) * (b : ℤ)) * x ^ 2 := by
      have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      positivity
    have hl : 0 < 2 * (a : ℤ) * q := by
      rw [key_x]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) htail
    nlinarith
  · have htail : 0 < (a : ℤ) * (b : ℤ) * (4 - (a : ℤ) * (b : ℤ)) * y ^ 2 := by
      have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      positivity
    have hl : 0 < 2 * (b : ℤ) * q := by
      rw [key_y]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) htail
    nlinarith

lemma cartan_isFiniteCartan_of_le_three (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a * b ≤ 3) : (cartan (a : ℤ) (b : ℤ)).IsFiniteCartan := by
  let d : Fin 2 → ℤ := ![(b : ℤ), (a : ℤ)]
  let S : Matrix (Fin 2) (Fin 2) ℤ :=
    !![2 * (b : ℤ), -((a : ℤ) * (b : ℤ));
       -((a : ℤ) * (b : ℤ)), 2 * (a : ℤ)]
  have hmat : Matrix.diagonal d * cartan (a : ℤ) (b : ℤ) = S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d, S, cartan] <;> ring
  have hSpos : S.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [S]
    · intro v hv
      have hv' : (v 0, v 1) ≠ 0 := by
        intro h
        apply hv
        funext i
        fin_cases i
        · simpa using congrArg Prod.fst h
        · simpa using congrArg Prod.snd h
      have hp := titsInt_pos a b ha hb hab (v 0) (v 1) hv'
      simp [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      convert hp using 1 <;> ring
  exact
    { diag := by intro i; fin_cases i <;> simp [cartan]
      offDiag_nonpos := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [cartan]
        all_goals omega
      zero_comm := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [cartan]
        all_goals omega
      exists_posDef := ⟨d, by intro i; fin_cases i <;> simp [d] <;> omega, by rw [hmat]; exact hSpos⟩ }

lemma cartan_isFiniteCartan_iff (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (cartan (a : ℤ) (b : ℤ)).IsFiniteCartan ↔ a * b ≤ 3 := by
  constructor
  · intro h
    have hd := h.det_pos
    rw [cartan_det] at hd
    have hab4 : a * b < 4 := by
      exact_mod_cast (show (a : ℤ) * (b : ℤ) < 4 by omega)
    omega
  · exact cartan_isFiniteCartan_of_le_three a b ha hb

example (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * b ≤ 3) : True := by
  let hA := cartan_isFiniteCartan_of_le_three a b ha hb hab
  let P := hA.toRootPairing ℝ
  have hred : P.IsReduced := inferInstance
  have hcrys : P.IsCrystallographic := inferInstance
  have hrs : P.IsRootSystem := inferInstance
  clear hred hcrys hrs
  trivial

end CoxeterHunt
