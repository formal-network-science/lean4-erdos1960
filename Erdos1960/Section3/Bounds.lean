module

public import Erdos1960.Model.Asymptotic
public import Erdos1960.Section3.Moments

/-! # Section 3: bounds for the mean numbers of components with one cycle, of every order

The formulas (3.11) to (3.13) are for components of a fixed order. The sections on the points that
belong to such components add the mean values for all orders `k` up to `n`: they need bounds that
are uniform in `k`. -/

@[expose] public section

namespace Erdos1960

open External.Renyi1959Connected

/-- `Θ_k = O(k^{k - 1/2})`. -/
theorem theta_le : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
    (theta k : ℝ) ≤ C * (k : ℝ) ^ (k - 1 / 2 : ℝ) := by
  sorry

/-- `M(δ_k) = O(1/k)`, uniformly, when `N = O(n)`. -/
theorem mean_componentCount_le (b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n N k : ℕ, 3 ≤ k → N ≤ n.choose 2 →
    (N : ℝ) ≤ b * n → mean n N (fun G => (componentCount k k G : ℝ)) ≤ C / k := by
  sorry

/-- When `N / n` stays away from `1/2`, the mean number of components with `k` points and `k` edges
decreases exponentially with `k`. -/
theorem mean_componentCount_le_pow {a b : ℝ} (hab : b < 1 / 2 ∨ 1 / 2 < a) :
    ∃ C ϱ : ℝ, 0 < C ∧ 0 < ϱ ∧ ϱ < 1 ∧ ∀ n N k : ℕ, 3 ≤ k → N ≤ n.choose 2 → a * n ≤ N →
      (N : ℝ) ≤ b * n → mean n N (fun G => (componentCount k k G : ℝ)) ≤ C / k * ϱ ^ k := by
  sorry

/-- For `N ≤ n/2 + O(n^{2/3})` the mean number of components with `k` points and `k` edges decreases
like `e^{-ck³/n²}` when `k` is of larger order than `n^{2/3}`. -/
theorem mean_componentCount_le_critical (a : ℝ) : ∃ C ϱ : ℝ, 0 < C ∧ 0 < ϱ ∧ ∀ n N k : ℕ, 3 ≤ k →
    N ≤ n.choose 2 → (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) →
      mean n N (fun G => (componentCount k k G : ℝ)) ≤
        C / k * Real.exp (-(ϱ * (k : ℝ) ^ 3 / (n : ℝ) ^ 2)) := by
  sorry

end Erdos1960
