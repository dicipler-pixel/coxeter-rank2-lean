import Mathlib

open CoxeterMatrix CoxeterSystem

/-- Adjacent transpositions in `S₄`, indexed by the 3 nodes of Mathlib's `A₃`. -/
def fA3 : Fin 3 → Equiv.Perm (Fin 4) := fun i => Equiv.swap i.castSucc i.succ

theorem fA3_isLiftable : (CoxeterMatrix.A 3).IsLiftable fA3 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- Mathlib's presented `A₃` Coxeter group maps onto `S₄`. -/
def A3ToPerm : (CoxeterMatrix.A 3).Group →* Equiv.Perm (Fin 4) :=
  (CoxeterMatrix.A 3).toCoxeterSystem.lift ⟨fA3, fA3_isLiftable⟩

@[simp] theorem A3ToPerm_simple (i : Fin 3) :
    A3ToPerm ((CoxeterMatrix.A 3).simple i) = Equiv.swap i.castSucc i.succ :=
  (CoxeterMatrix.A 3).toCoxeterSystem.lift_apply_simple fA3_isLiftable i

theorem A3ToPerm_surjective : Function.Surjective A3ToPerm := by
  have hgen : Submonoid.closure (Set.range fA3) = ⊤ :=
    Equiv.Perm.mclosure_swap_castSucc_succ 3
  have hle : Submonoid.closure (Set.range fA3) ≤ MonoidHom.mrange A3ToPerm := by
    rw [Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨(CoxeterMatrix.A 3).simple i, by simp [fA3]⟩
  intro σ
  apply hle
  rw [hgen]
  trivial
