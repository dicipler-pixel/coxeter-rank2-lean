import Mathlib

open Function

private def myIter {α : Type*} (f : α → α) : ℕ → α → α
  | 0 => id
  | n + 1 => fun x => f (myIter f n x)

example {α : Type*} (f : α → α) (n : ℕ) (x : α) : myIter f n x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change f (myIter f n x) = _
      rw [ih, Function.iterate_succ_apply']

private def s1 (a : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (-v.1 + a * v.2, v.2)
private def s2 (b : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (v.1, b * v.1 - v.2)
private noncomputable def f (a : ℤ) : Module.Dual ℤ (ℤ × ℤ) :=
  (LinearMap.fst ℤ ℤ ℤ).smulRight (2 : ℤ) - (LinearMap.snd ℤ ℤ ℤ).smulRight a
private noncomputable def g (b : ℤ) : Module.Dual ℤ (ℤ × ℤ) :=
  (LinearMap.snd ℤ ℤ ℤ).smulRight (2 : ℤ) - (LinearMap.fst ℤ ℤ ℤ).smulRight b

private lemma hf (a : ℤ) : f a (1, 0) = 2 := by simp [f]
private lemma hg (b : ℤ) : g b (0, 1) = 2 := by simp [g]

example (a : ℤ) (v : ℤ × ℤ) :
    Module.reflection (x := (1, 0)) (f := f a) (hf a) v = s1 a v := by
  rcases v with ⟨x, y⟩
  simp [Module.reflection_apply, f, s1]
  ring

example (b : ℤ) (v : ℤ × ℤ) :
    Module.reflection (x := (0, 1)) (f := g b) (hg b) v = s2 b v := by
  rcases v with ⟨x, y⟩
  simp [Module.reflection_apply, g, s2]
  ring

example (a b : ℤ) (hab : a * b = 4) (n : ℕ) :
    (((Module.reflection (x := (0, 1)) (f := g b) (hg b)).trans
      (Module.reflection (x := (1, 0)) (f := f a) (hf a)))^[n]) (0, 1) =
      (0, 1) + n • ((-a : ℤ) • (1, 0) - (2 : ℤ) • (0, 1)) := by
  have hpair : f a (0, 1) * g b (1, 0) = 4 := by
    simp [f, g]
    nlinarith
  have h := Module.reflection_reflection_iterate (hf a) (hg b) hpair n
  simpa [f] using h

#check Module.reflection_reflection_iterate
#check Module.infinite_range_reflection_reflection_iterate_iff
#check Function.IsPeriodicPt
#check orderOf
