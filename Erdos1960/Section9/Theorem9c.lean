module

public import Erdos1960.Model.Evolution
public import Erdos1960.Section2.Theorem2c

/-! # Section 9: Theorem 9c

The life-time of the isolated trees during the evolution, and the trees that survive when `N` is of
the order of magnitude `n log n`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset

variable {k : ℕ}

/-- **Section 9** (`s9:survive`). For `N(n) ~ (1/2k) n log n` only isolated trees of order at most `k`
survive: with probability tending to `1`, all components but one are trees of order at most `k`. -/
theorem tendsto_prob_survive (hk : 1 ≤ k) {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ => N n / (n * Real.log n)) atTop (𝓝 (1 / (2 * k)))) :
    Tendsto (fun n => prob n (N n) fun G => ∃ C₀ : G.ConnectedComponent,
      ∀ C : G.ConnectedComponent, C ≠ C₀ → (G.induce C.supp).IsTree ∧ C.supp.ncard ≤ k) atTop
      (𝓝 1) := by
  sorry

/-- **Section 9** (`s9:connected`). If `(N(n) - (1/2) n log n) / n` tends to infinity, the whole graph
is connected with probability tending to `1`. -/
theorem tendsto_prob_connected {N : ℕ → ℕ} (hN : Admissible N)
    (h : Tendsto (fun n : ℕ => (N n - 1 / 2 * n * Real.log n) / n) atTop atTop) :
    Tendsto (fun n => prob n (N n) SimpleGraph.Connected) atTop (𝓝 1) := by
  sorry

/-- **Theorem 9c** (`thm:9c:exact`), the product of its proof. The probability that a tree of order
`k` which is isolated after `N₁` steps is still an isolated tree after `N₂` steps. -/
theorem theorem9c_exact (hk : 1 ≤ k) {n N₁ N₂ : ℕ} (hN : k - 1 ≤ N₁) (h₁₂ : N₁ ≤ N₂)
    (h₂ : N₂ ≤ (n - k).choose 2 + (k - 1)) {S : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hS : S ∈ trees k n) :
    probOrder n (fun σ => IsIsolated S (σ.graph N₁) ∧ IsIsolated S (σ.graph N₂)) /
        probOrder n (fun σ => IsIsolated S (σ.graph N₁)) =
      ∏ j ∈ Icc (N₁ + 1) N₂, (((n - k).choose 2 : ℝ) - j + k) / ((n.choose 2 : ℝ) - j + 1) := by
  sorry

/-- **Theorem 9c** (`thm:9c`). If `N₁(n) ~ cn` with `c > 0` and `N₂(n) ~ (c + t) n` with `t > 0`, the
probability that an isolated tree of order `k` which is present in `Γ_{n,N₁(n)}` still remains an
isolated tree in `Γ_{n,N₂(n)}` tends to `e^{-2kt}`. Thus the life-time of the tree, divided by `n`, has
in the limit the exponential distribution with mean value `1/2k`, independently of `c`, the age of
the tree. -/
theorem theorem9c (hk : 1 ≤ k) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) {N₁ N₂ : ℕ → ℕ}
    (h₁ : Tendsto (fun n => (N₁ n : ℝ) / n) atTop (𝓝 c))
    (h₂ : Tendsto (fun n => (N₂ n : ℝ) / n) atTop (𝓝 (c + t))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S ∈ trees k n,
      |probOrder n (fun σ => IsIsolated S (σ.graph (N₁ n)) ∧ IsIsolated S (σ.graph (N₂ n))) /
        probOrder n (fun σ => IsIsolated S (σ.graph (N₁ n))) - Real.exp (-2 * k * t)| < ε := by
  sorry

end Erdos1960
