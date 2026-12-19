import DihedralBridgeCopy

open CoxeterMatrix DihedralGroup

namespace OperatorFirst.CoxeterRankTwo

#check @MulEquiv.orderOf_eq
#check @Finite.of_equiv

/-- For every m, the canonical rotation in Mathlib's presented I_2(m+2) has order exactly m+2.
This is the general-m statement Mathlib's Coxeter API does not prove on its own. -/
theorem orderOf_coxRot_eq (m : ℕ) : orderOf (coxRot m) = m + 2 := by
  have hval : IGroupEquivDihedral m (coxRot m) = r 1 := by
    change toDihedral m (coxRot m) = r 1
    exact toDihedral_coxRot m
  rw [← MulEquiv.orderOf_eq (IGroupEquivDihedral m) (coxRot m), hval]
  exact DihedralGroup.orderOf_r_one

theorem orderOf_c0_eq (m : ℕ) : orderOf (c0 m) = 2 := by
  have hval : IGroupEquivDihedral m (c0 m) = sr 0 := by
    change toDihedral m (c0 m) = sr 0
    exact toDihedral_c0 m
  rw [← MulEquiv.orderOf_eq (IGroupEquivDihedral m) (c0 m), hval]
  exact DihedralGroup.orderOf_sr 0

theorem orderOf_c1_eq (m : ℕ) : orderOf (c1 m) = 2 := by
  have hval : IGroupEquivDihedral m (c1 m) = sr 1 := by
    change toDihedral m (c1 m) = sr 1
    exact toDihedral_simple_one m
  rw [← MulEquiv.orderOf_eq (IGroupEquivDihedral m) (c1 m), hval]
  exact DihedralGroup.orderOf_sr 1

/-- The two simple reflections of `CoxeterMatrix.I m` are distinct for every m. -/
theorem c0_ne_c1 (m : ℕ) : c0 m ≠ c1 m := by
  intro h
  have h' : (0 : ZMod (m + 2)) = 1 := by
    have := congrArg (toDihedral m) h
    simpa [toDihedral_c0, c1] using this
  have h1 : (1 : ZMod (m + 2)) = 0 := h'.symm
  have hm : m + 2 = 1 := ZMod.one_eq_zero_iff.mp h1
  omega

/-- Every `(CoxeterMatrix.I m).Group` is finite of cardinality `2 * (m + 2)`. -/
theorem nat_card_IGroup (m : ℕ) : Nat.card (IGroup m) = 2 * (m + 2) := by
  rw [Nat.card_congr (IGroupEquivDihedral m).toEquiv]
  exact DihedralGroup.nat_card

instance finite_IGroup (m : ℕ) : Finite (IGroup m) :=
  Finite.of_equiv (DihedralGroup (m + 2)) (IGroupEquivDihedral m).symm.toEquiv

end OperatorFirst.CoxeterRankTwo
