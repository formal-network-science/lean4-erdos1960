module

public import Erdos1960.Model.Prob

/-! # Section 1: the first edges

`Γ_{n,N}` with `N` of order at most `n^{2/3}`: as long as `N = o(√n)` no two edges have a point in
common, and the trees of orders `3` and `4` appear one after another. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

/-- At least two edges of `G` have a point in common. -/
def HasAdjacentEdges {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ e ∈ G.edgeSet, ∃ f ∈ G.edgeSet, e ≠ f ∧ ∃ v, v ∈ e ∧ v ∈ f

/-- **Section 1** (`s1:adjacent`). The probability that at least two edges have a point in
common. -/
theorem prob_hasAdjacentEdges {n N : ℕ} (h : N ≤ n.choose 2) :
    prob n N HasAdjacentEdges = 1 - (n.choose (2 * N) : ℝ) * (2 * N).factorial /
      (2 ^ N * N.factorial * (n.choose 2).choose N) := by
  sorry

/-- **Section 1** (`s1:adjacent:O`). The probability that at least two edges have a point in common
is `O(N² / n)`. -/
theorem prob_hasAdjacentEdges_le : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    prob n N HasAdjacentEdges ≤ C * ((N : ℝ) ^ 2 / n) := by
  sorry

/-- **Section 1** (`s1:adjacent:o`). If `N = o(√n)` then, with a probability that tends to `1`, no
two edges have a point in common. -/
theorem tendsto_prob_not_hasAdjacentEdges {N : ℕ → ℕ} (hN : Admissible N)
    (h : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => √n) :
    Tendsto (fun n => prob n (N n) fun G => ¬ HasAdjacentEdges G) atTop (𝓝 1) := by
  sorry

/-- **Section 1** (`s1:big-component`). If `N = o(n^{(k-1)/k})` then, with a probability that tends
to `1`, no component has more than `k` points. -/
theorem tendsto_prob_component_gt {k : ℕ} (hk : 1 ≤ k) {N : ℕ → ℕ} (hN : Admissible N)
    (h : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ ((k - 1 : ℝ) / k)) :
    Tendsto (fun n => prob n (N n) fun G => ∃ C : G.ConnectedComponent, k < C.supp.ncard) atTop
      (𝓝 0) := by
  sorry

end Erdos1960
