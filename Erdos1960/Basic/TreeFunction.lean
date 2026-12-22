module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The tree function

The inverse of `x ↦ x e^{-x}` on `[0, 1]` is the sum of the series `∑ k^{k-1} y^k / k!`, which
converges for `0 ≤ y ≤ 1/e`. -/

@[expose] public section

/-- The function `x ↦ x e^{-x}` maps `[0, 1]` onto `[0, 1/e]`. -/
theorem Real.bijOn_mul_exp_neg :
    Set.BijOn (fun x : ℝ => x * Real.exp (-x)) (Set.Icc 0 1) (Set.Icc 0 (Real.exp (-1))) := by
  sorry

/-- The function `x ↦ x e^{-x}` increases on `[0, 1]`. -/
theorem Real.strictMonoOn_mul_exp_neg :
    StrictMonoOn (fun x : ℝ => x * Real.exp (-x)) (Set.Icc 0 1) := by
  sorry

/-- The function `x ↦ x e^{-x}` decreases on `[1, ∞)`. -/
theorem Real.strictAntiOn_mul_exp_neg :
    StrictAntiOn (fun x : ℝ => x * Real.exp (-x)) (Set.Ici 1) := by
  sorry

/-- The series of the tree function: `∑ k^{k-1} (x e^{-x})^k / k! = x` for `0 ≤ x ≤ 1`. -/
theorem Real.hasSum_treeFunction {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ k / (k + 1).factorial *
      (x * Real.exp (-x)) ^ (k + 1)) x := by
  sorry
