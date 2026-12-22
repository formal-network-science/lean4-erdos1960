module

public import Erdos1960.Model.Asymptotic
public import Erdos1960.Section2.Moments
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Section 2: bounds for the mean numbers of isolated trees of every order

The formulas (2.13) to (2.18) are for trees of a fixed order. The sections on the points that belong
to trees, on the number of components and on the greatest tree add the mean values for all orders
`k` up to `n`: they need bounds that are uniform in `k`. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N : ℕ}

/-- The mean number of isolated trees of order `k`, exactly. -/
theorem mean_treeCount {k : ℕ} (hk : 1 ≤ k) :
    mean n N (fun G => (treeCount k G : ℝ)) =
      n.choose k * (k : ℝ) ^ (k - 2) * isoProb n N k (k - 1) := by
  sorry

/-- `M(τ_k) = O(n / k^{5/2})`, uniformly in all the parameters. -/
theorem mean_treeCount_le : ∃ C : ℝ, 0 < C ∧ ∀ n N k : ℕ, 1 ≤ k → N ≤ n.choose 2 →
    mean n N (fun G => (treeCount k G : ℝ)) ≤ C * (n / (k : ℝ) ^ (5 / 2 : ℝ)) := by
  sorry

/-- When `N / n` stays away from `1/2`, the mean number of isolated trees of order `k` decreases
exponentially with `k`. -/
theorem mean_treeCount_le_pow {a b : ℝ} (hab : b < 1 / 2 ∨ 1 / 2 < a) :
    ∃ C ϱ : ℝ, 0 < C ∧ 0 < ϱ ∧ ϱ < 1 ∧ ∀ n N k : ℕ, 1 ≤ k → N ≤ n.choose 2 → a * n ≤ N →
      (N : ℝ) ≤ b * n →
        mean n N (fun G => (treeCount k G : ℝ)) ≤ C * (n / (k : ℝ) ^ (5 / 2 : ℝ)) * ϱ ^ k := by
  sorry

/-- For `N ≤ n/2 + O(n^{2/3})` the mean number of isolated trees of order `k` decreases like
`e^{-ck³/n²}` when `k` is of larger order than `n^{2/3}`. -/
theorem mean_treeCount_le_critical (a : ℝ) : ∃ C ϱ : ℝ, 0 < C ∧ 0 < ϱ ∧ ∀ n N k : ℕ, 1 ≤ k →
    N ≤ n.choose 2 → (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) →
      mean n N (fun G => (treeCount k G : ℝ)) ≤
        C * (n / (k : ℝ) ^ (5 / 2 : ℝ)) * Real.exp (-(ϱ * (k : ℝ) ^ 3 / (n : ℝ) ^ 2)) := by
  sorry

/-- `M(τ_k) = M_{n,N} (1 + O(k²/n + k²/N))`, uniformly in `k`, when `N = O(n)`. -/
theorem abs_mean_treeCount_sub_le (b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n N k : ℕ, 1 ≤ k → 0 < N →
    N ≤ n.choose 2 → (N : ℝ) ≤ b * n → (k : ℝ) ^ 2 ≤ n → (k : ℝ) ^ 2 ≤ N →
      |mean n N (fun G => (treeCount k G : ℝ)) - treeMean k n N| ≤
        C * ((k : ℝ) ^ 2 / n + (k : ℝ) ^ 2 / N) * treeMean k n N := by
  sorry

/-- The mean number of the ordered pairs of different isolated trees, the first one of order `j` and
the second one of order `k`. -/
noncomputable def pairMean (n N j k : ℕ) : ℝ :=
  mean n N fun G => (treeCount j G : ℝ) * treeCount k G - if j = k then (treeCount k G : ℝ) else 0

/-- When the first tree is isolated, the rest of the random graph is a random graph on the other
points. -/
theorem pairMean_eq {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (h : N ≤ n.choose 2) (hjN : j ≤ N + 1) :
    pairMean n N j k = mean n N (fun G => (treeCount j G : ℝ)) *
      mean (n - j) (N - (j - 1)) (fun G => (treeCount k G : ℝ)) := by
  sorry

/-- The numbers of isolated trees of two orders are almost uncorrelated, for `N` of the order of
magnitude `n`. -/
theorem abs_pairMean_sub_le {a : ℝ} (ha : 0 < a) (b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n N j k : ℕ,
    1 ≤ j → 1 ≤ k → N ≤ n.choose 2 → a * n ≤ N → (N : ℝ) ≤ b * n → (j : ℝ) * k ≤ n →
      |pairMean n N j k - mean n N (fun G => (treeCount j G : ℝ)) *
        mean n N (fun G => (treeCount k G : ℝ))| ≤
          C * ((j : ℝ) * k / n) * (mean n N (fun G => (treeCount j G : ℝ)) *
            mean n N (fun G => (treeCount k G : ℝ))) := by
  sorry

/-- The variance of a sum `∑ w_k τ_k`. -/
theorem variance_sum_treeCount (h : N ≤ n.choose 2) (s : Finset ℕ) (w : ℕ → ℝ) :
    variance n N (fun G => ∑ k ∈ s, w k * treeCount k G) =
      ∑ k ∈ s, w k ^ 2 * mean n N (fun G => (treeCount k G : ℝ)) +
        ∑ j ∈ s, ∑ k ∈ s, w j * w k * (pairMean n N j k -
          mean n N (fun G => (treeCount j G : ℝ)) * mean n N fun G => (treeCount k G : ℝ)) := by
  sorry

/-- The number of isolated trees of order at least `h`, by their orders. -/
theorem treeCountFrom_eq (h : ℕ) (G : SimpleGraph (Fin n)) :
    treeCountFrom h G = ∑ k ∈ Icc (max h 1) n, treeCount k G := by
  sorry

/-- The factorial moments of the number of isolated trees of order at least `h`: the sum over the
orders of the trees. -/
theorem mean_descFactorial_treeCountFrom (h r : ℕ) :
    mean n N (fun G => ((treeCountFrom h G).descFactorial r : ℝ)) =
      ∑ κ ∈ Fintype.piFinset fun _ : Fin r => Icc (max h 1) n,
        n.descFactorial (∑ i, κ i) * (∏ i, (κ i : ℝ) ^ (κ i - 2) / (κ i).factorial) *
          isoProb n N (∑ i, κ i) (∑ i, (κ i - 1)) := by
  sorry

end Erdos1960
