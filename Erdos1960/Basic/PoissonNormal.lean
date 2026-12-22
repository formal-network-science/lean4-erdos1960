module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The normal approximation of the Poisson distribution

The Poisson distribution with mean value `a`, normalized, tends to the standard normal distribution
when `a` tends to infinity. -/

@[expose] public section

open Filter Topology MeasureTheory

/-- The distribution function of the normalized Poisson law tends to the normal distribution
function. -/
theorem Real.tendsto_poisson_cdf_normal (x : ℝ) :
    Tendsto (fun a : ℝ => ∑' k : ℕ, if ((k : ℝ) - a) / √a < x then
      a ^ k * Real.exp (-a) / k.factorial else 0) atTop
      (𝓝 (1 / √(2 * Real.pi) * ∫ u in Set.Iic x, Real.exp (-u ^ 2 / 2))) := by
  sorry

/-- `e^{-n} ∑_{k < n} n^k / k!` tends to `1/2`. -/
theorem Real.tendsto_exp_neg_mul_sum_range :
    Tendsto (fun n : ℕ => Real.exp (-n) * ∑ k ∈ Finset.range n, (n : ℝ) ^ k / k.factorial) atTop
      (𝓝 (1 / 2)) := by
  sorry
