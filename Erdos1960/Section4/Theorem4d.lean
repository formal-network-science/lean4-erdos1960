module

public import Erdos1960.Section4.Theorem4b

/-! # Section 4: Theorems 4c, 4d and 4e

The number of points that belong to isolated trees lies near its mean value. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

variable {c : ℝ} {N : ℕ → ℕ}

/-- **Theorem 4c** (`thm:4c`). If `N(n) / n` tends to `c`, `0 < c < 1/2`, and `ω_n` tends arbitrarily
slowly to infinity, then `V_{n,N(n)} ≥ n - ω_n` with probability tending to `1`. -/
theorem theorem4c (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => (n : ℝ) - ω n ≤ treePoints G) atTop (𝓝 1) := by
  sorry

/-- **Section 4** (`thm:4d:variance`). `D²(V_{n,N(n)}) = O(n)` when `N(n) / n` tends to
`c > 1/2`. -/
theorem variance_treePoints_isBigO (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (fun n => variance n (N n) fun G => (treePoints G : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) := by
  sorry

/-- **Theorem 4d** (`thm:4d`). If `N(n) / n` tends to `c > 1/2`, and `ω_n` tends arbitrarily slowly to
infinity, then the probability of `|V_{n,N(n)} - (n² / 2N(n)) x(N(n)/n)| > √n ω_n` tends to `0`. -/
theorem theorem4d (hc : 1 / 2 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G =>
      √n * ω n < |(treePoints G : ℝ) - (n : ℝ) ^ 2 / (2 * N n) * x (N n / n)|) atTop (𝓝 0) := by
  sorry

/-- **(4.22)** (`eq:4.22`). For `c > 1/2` and any `ε > 0`, the fraction of the points that belong to
isolated trees differs from `x(c) / 2c` by less than `ε`, with probability tending to `1`. -/
theorem equation4_22 (hc : 1 / 2 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => prob n (N n) fun G => |(treePoints G : ℝ) / n - x c / (2 * c)| < ε) atTop
      (𝓝 1) := by
  sorry

/-- `V_{n,N}(r)`: the number of points of `G` that belong to isolated trees of order at least
`r`. -/
noncomputable def treePointsFrom {V : Type*} (r : ℕ) (G : SimpleGraph V) : ℕ :=
  {v : V | r ≤ (G.connectedComponentMk v).supp.ncard ∧
    (G.induce (G.connectedComponentMk v).supp).IsTree}.ncard

/-- `τ_{n,N}(r)`: the number of isolated trees of order at least `r` contained in `G`. -/
noncomputable def treeCountFrom {V : Type*} (r : ℕ) (G : SimpleGraph V) : ℕ :=
  {C : G.ConnectedComponent | r ≤ C.supp.ncard ∧ (G.induce C.supp).IsTree}.ncard

/-- **Theorem 4e** (`thm:4e:points`), (4.23). If `N(n) ~ n/2`, then for any `δ > 0` the quotient
`V_{n,N(n)}(r) / n` differs from `∑_{k ≥ r} k^{k-1} e^{-k} / k!` by less than `δ`, with probability
tending to `1`. -/
theorem theorem4e_points (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) {r : ℕ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => prob n (N n) fun G => |(treePointsFrom r G : ℝ) / n -
      ∑' k : ℕ, ((k + r : ℕ) : ℝ) ^ (k + r - 1) / (k + r).factorial *
        Real.exp (-((k + r : ℕ) : ℝ))| < δ) atTop (𝓝 1) := by
  sorry

/-- **Theorem 4e** (`thm:4e:trees`), (4.24). If `N(n) ~ n/2`, then for any `δ > 0` the quotient
`τ_{n,N(n)}(r) / n` differs from `∑_{k ≥ r} k^{k-2} e^{-k} / k!` by less than `δ`, with probability
tending to `1`. -/
theorem theorem4e_trees (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) {r : ℕ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => prob n (N n) fun G => |(treeCountFrom r G : ℝ) / n -
      ∑' k : ℕ, ((k + r : ℕ) : ℝ) ^ (k + r - 2) / (k + r).factorial *
        Real.exp (-((k + r : ℕ) : ℝ))| < δ) atTop (𝓝 1) := by
  sorry

end Erdos1960
