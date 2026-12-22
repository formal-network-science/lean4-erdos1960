module

public import Erdos1960.Introduction.Thresholds
public import Erdos1960.Section1.SmallN
public import Erdos1960.Section1.Compulsory
public import Erdos1960.Section2.Lemma1
public import Erdos1960.Section2.Moments

/-! # Section 2: Theorem 2a

At the threshold, the number of isolated trees of order `k` has in the limit a Poisson
distribution, and so has the number of all trees of order `k` contained in the random graph. -/

@[expose] public section

namespace Erdos1960

open Filter Topology

variable {k : ℕ}

/-- **(2.2)** (`eq:2.2`). `λ = (2ϱ)^{k-1} k^{k-2} / k!`. -/
noncomputable def treeParameter (k : ℕ) (ϱ : ℝ) : ℝ :=
  (2 * ϱ) ^ (k - 1) * (k : ℝ) ^ (k - 2) / k.factorial

/-- **Theorem 2a** (`thm:2a`). If `N(n) / n^{(k-2)/(k-1)}` tends to `ϱ > 0`, where `k ≥ 3`, and `τ_k`
denotes the number of isolated trees of order `k` in `Γ_{n,N(n)}`, then the distribution of `τ_k`
tends to the Poisson distribution with mean value `λ = (2ϱ)^{k-1} k^{k-2} / k!`. -/
theorem theorem2a (hk : 3 ≤ k) {ϱ : ℝ} (hϱ : 0 < ϱ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => N n / (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) atTop (𝓝 ϱ)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => treeCount k G = j) atTop
      (𝓝 (treeParameter k ϱ ^ j * Real.exp (-treeParameter k ϱ) / j.factorial)) := by
  sorry

/-- The number of trees of order `k` contained in `G` as subgraphs. -/
noncomputable def treeSubgraphCount {V : Type*} (k : ℕ) (G : SimpleGraph V) : ℕ :=
  {S : G.Subgraph | S.coe.IsTree ∧ S.verts.ncard = k}.ncard

/-- **Section 2** (`s2:all-trees`). Under the condition of Theorem 2a, the number of all trees of
order `k` contained in `Γ_{n,N}` has the same limit distribution. -/
theorem tendsto_prob_treeSubgraphCount (hk : 3 ≤ k) {ϱ : ℝ} (hϱ : 0 < ϱ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => N n / (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) atTop (𝓝 ϱ)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => treeSubgraphCount k G = j) atTop
      (𝓝 (treeParameter k ϱ ^ j * Real.exp (-treeParameter k ϱ) / j.factorial)) := by
  sorry

/-- **Section 2** (`s2:distribution`). The threshold distribution function for trees of order `k` is
`1 - e^{-λ}`. -/
theorem isRegularThreshold_containsTree (hk : 3 ≤ k) :
    IsRegularThreshold (fun n G => ContainsTree k n G)
      (fun n => (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1)))
      (fun ϱ => 1 - Real.exp (-treeParameter k ϱ)) := by
  sorry

/-- **Section 1** (`s1:cherry`). If `N ~ c √n` with `c > 0`, then the probability that trees of order
`3` appear tends to a positive limit. -/
theorem tendsto_prob_tree_three {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => N n / √n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) (ContainsTree 3 n)) atTop (𝓝 (1 - Real.exp (-(2 * c ^ 2)))) := by
  sorry

/-- **Section 1** (`s1:cherry:four`). If `N` is of the order of magnitude `n^{2/3}`, trees of order
`4` appear with a probability that tends to a positive limit, but no component with more points. -/
theorem tendsto_prob_tree_four {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => N n / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) (ContainsTree 4 n)) atTop
        (𝓝 (1 - Real.exp (-(16 / 3 * c ^ 3)))) ∧
      Tendsto (fun n => prob n (N n) fun G => ∃ C : G.ConnectedComponent, 4 < C.supp.ncard) atTop
        (𝓝 0) := by
  sorry

end Erdos1960
