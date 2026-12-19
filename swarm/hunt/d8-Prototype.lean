import Mathlib

/-! Checked interface experiments for d8; no repository files are imported or modified. -/
namespace FaithfulnessHunt

abbrev V := ℤ × ℤ

def s1Lin (a : ℤ) : V →ₗ[ℤ] V where
  toFun v := (-v.1 + a * v.2, v.2)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

def s2Lin (b : ℤ) : V →ₗ[ℤ] V where
  toFun v := (v.1, b * v.1 - v.2)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

def integralSimple (a b : ℤ) : Fin 2 → Module.End ℤ V
  | 0 => s1Lin a
  | 1 => s2Lin b

def integralRepresentation {M : CoxeterMatrix (Fin 2)} (a b : ℤ)
    (h : M.IsLiftable (integralSimple a b)) : Representation ℤ M.Group V :=
  M.toCoxeterSystem.lift ⟨integralSimple a b, h⟩

@[simp] theorem integralRepresentation_simple_zero {M : CoxeterMatrix (Fin 2)}
    (a b : ℤ) (h : M.IsLiftable (integralSimple a b)) :
    integralRepresentation a b h (M.simple 0) = s1Lin a :=
  M.toCoxeterSystem.lift_apply_simple h 0

theorem A2_integral_isLiftable :
    (CoxeterMatrix.I 1).IsLiftable (integralSimple 1 1) := by
  intro i j
  fin_cases i <;> fin_cases j
  all_goals
    apply LinearMap.ext
    rintro ⟨x, y⟩
    ext <;> norm_num [CoxeterMatrix.I, integralSimple, s1Lin, s2Lin,
      Module.End.mul_apply, pow_succ]

/-- The same reflection matrices, acting on column vectors by `Matrix.toLin'`. -/
def matrixSimple (a b : ℤ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => !![-1, a; 0, 1]
  | 1 => !![1, 0; b, -1]

def matrixRepresentation {M : CoxeterMatrix (Fin 2)} (a b : ℤ)
    (h : M.IsLiftable (matrixSimple a b)) : M.Group →* Matrix (Fin 2) (Fin 2) ℤ :=
  M.toCoxeterSystem.lift ⟨matrixSimple a b, h⟩

private def matrixLiftableTactic {M : CoxeterMatrix (Fin 2)} (a b : ℤ) : Prop :=
  M.IsLiftable (matrixSimple a b)

theorem A1A2_isLiftable : matrixLiftableTactic 0 0 (M := CoxeterMatrix.I 0) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [CoxeterMatrix.I, matrixSimple, pow_succ, Matrix.mul_fin_two] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> norm_num

theorem A2_isLiftable : matrixLiftableTactic 1 1 (M := CoxeterMatrix.I 1) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [CoxeterMatrix.I, matrixSimple, pow_succ, Matrix.mul_fin_two] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> norm_num

theorem B2_isLiftable : matrixLiftableTactic 1 2 (M := CoxeterMatrix.I 2) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [CoxeterMatrix.I, matrixSimple, pow_succ, Matrix.mul_fin_two] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> norm_num

theorem B2_swapped_isLiftable : matrixLiftableTactic 2 1 (M := CoxeterMatrix.I 2) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [CoxeterMatrix.I, matrixSimple, pow_succ, Matrix.mul_fin_two] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> norm_num

theorem G2_isLiftable : matrixLiftableTactic 1 3 (M := CoxeterMatrix.I 4) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [CoxeterMatrix.I, matrixSimple, pow_succ, Matrix.mul_fin_two] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> norm_num

theorem G2_swapped_isLiftable : matrixLiftableTactic 3 1 (M := CoxeterMatrix.I 4) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [CoxeterMatrix.I, matrixSimple, pow_succ, Matrix.mul_fin_two] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> norm_num

/-- Intended first faithfulness targets (propositions, not proved theorems). -/
def A2FaithfulnessTarget : Prop :=
  Function.Injective (matrixRepresentation 1 1 A2_isLiftable)

def A2IntegralFaithfulnessTarget : Prop :=
  Function.Injective (integralRepresentation 1 1 A2_integral_isLiftable)

example : Function.Injective (fun A : Matrix (Fin 2) (Fin 2) ℤ => Matrix.toLin' A) :=
  Matrix.toLin'.injective

example : (matrixSimple 1 1 0).det = -1 := by
  norm_num [matrixSimple, Matrix.det_fin_two]

#check Matrix.detMonoidHom
#check pow_apply_eq_iterate
#check RootPairing.Equiv.weightHom_injective

end FaithfulnessHunt
