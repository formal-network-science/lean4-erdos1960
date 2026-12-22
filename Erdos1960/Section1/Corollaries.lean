module

public import Erdos1960.Section1.Theorem1

/-! # Section 1: the corollaries of Theorem 1

Trees, connected graphs with one cycle, cycles, complete graphs and saturated even graphs are
balanced, which gives the threshold functions of their presence. -/

@[expose] public section

namespace Erdos1960

variable {k : ℕ}

/-- **Section 1** (`s1:balanced-tree`). Trees are balanced. -/
theorem isBalanced_of_isTree {H : SimpleGraph (Fin k)} (h : H.IsTree) : IsBalanced H := by
  sorry

/-- **Section 1** (`s1:balanced-unicyclic`). Connected graphs with as many edges as points are
balanced. -/
theorem isBalanced_of_connected {H : SimpleGraph (Fin k)} (h : H.Connected)
    (he : H.edgeSet.ncard = k) : IsBalanced H := by
  sorry

/-- **Section 1** (`s1:balanced-cycle`). Cycles are balanced. -/
theorem isBalanced_cycleGraph (hk : 3 ≤ k) : IsBalanced (SimpleGraph.cycleGraph k) := by
  sorry

/-- **Section 1** (`s1:balanced-complete`). Complete graphs are balanced. -/
theorem isBalanced_top (k : ℕ) : IsBalanced (⊤ : SimpleGraph (Fin k)) := by
  sorry

/-- **Section 1** (`s1:balanced-even`). Saturated even graphs are balanced. -/
theorem isBalanced_completeBipartiteGraph (a b : ℕ) :
    IsBalanced (completeBipartiteGraph (Fin a) (Fin b)) := by
  sorry

/-- **Corollary 1** (`cor:1`). The threshold function for the property that the random graph
contains a tree of order `k ≥ 3` is `n^{(k-2)/(k-1)}`. -/
theorem corollary1 (hk : 3 ≤ k) :
    IsThreshold (fun n G => ∃ T : SimpleGraph (Fin k), T.IsTree ∧ T.IsContained G)
      fun n => (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1)) := by
  sorry

/-- **Corollary 2** (`cor:2`). The threshold function for the property that the random graph
contains a connected subgraph with `k ≥ 3` points and `k` edges is `n`. -/
theorem corollary2 (hk : 3 ≤ k) :
    IsThreshold (fun n G => ∃ H : SimpleGraph (Fin k), (H.Connected ∧ H.edgeSet.ncard = k) ∧
      H.IsContained G) fun n => (n : ℝ) := by
  sorry

/-- **Corollary 3** (`cor:3`). The threshold function for the property that the random graph
contains a cycle of order `k ≥ 3` is `n`. -/
theorem corollary3 (hk : 3 ≤ k) :
    IsThreshold (fun n G => (SimpleGraph.cycleGraph k).IsContained G) fun n => (n : ℝ) := by
  sorry

/-- **Corollary 4** (`cor:4`). The threshold function for the property that the random graph
contains a complete subgraph of order `k ≥ 3` is `n^{2(1 - 1/(k-1))}`. -/
theorem corollary4 (hk : 3 ≤ k) :
    IsThreshold (fun n G => (⊤ : SimpleGraph (Fin k)).IsContained G)
      fun n => (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ))) := by
  sorry

/-- **Corollary 5** (`cor:5`). The threshold function for the property that the random graph
contains a saturated even subgraph of type `(a, b)`, `a` and `b` not both `1`, is
`n^{2 - (a+b)/ab}`. For `a = b = 1` the function is constant. -/
theorem corollary5 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 3 ≤ a + b) :
    IsThreshold (fun n G => (completeBipartiteGraph (Fin a) (Fin b)).IsContained G)
      fun n => (n : ℝ) ^ (2 - (a + b : ℝ) / (a * b)) := by
  sorry

end Erdos1960
