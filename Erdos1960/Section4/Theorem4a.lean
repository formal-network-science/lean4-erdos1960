module

public import Erdos1960.Section3.Moments

/-! # Section 4: Theorem 4a

A random graph with `N = o(n)` edges is, with probability tending to `1`, a union of disjoint
trees. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

/-- **Section 4** (`s4:forest`). A graph is a union of disjoint trees if and only if it contains no
cycle: every component is a tree exactly when the graph is acyclic. -/
theorem isAcyclic_iff_components {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.IsAcyclic ↔ ∀ C : G.ConnectedComponent, (G.induce C.supp).IsTree := by
  sorry

/-- **(4.1)** (`eq:4.1`), the inequality. -/
theorem equation4_1 {n N : ℕ} (h : N ≤ n.choose 2) :
    prob n N (fun G => ¬ G.IsAcyclic) ≤
      ∑ k ∈ Icc 3 n, (n.choose k : ℝ) * (k - 1).factorial * edgeProb n N k := by
  sorry

/-- **(4.1)** (`eq:4.1:O`), the order of magnitude, for `N = o(n)`. -/
theorem equation4_1_bigO {N : ℕ → ℕ} (hN : Admissible N)
    (h : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ)) :
    (fun n => ∑ k ∈ Icc 3 n, (n.choose k : ℝ) * (k - 1).factorial * edgeProb n (N n) k) =O[atTop]
      fun n => (N n : ℝ) / n := by
  sorry

/-- **Theorem 4a** (`thm:4a`). If `N = o(n)`, the graph `Γ_{n,N}` is, with probability tending to
`1`, the union of disjoint trees. -/
theorem theorem4a {N : ℕ → ℕ} (hN : Admissible N)
    (h : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ)) :
    Tendsto (fun n => prob n (N n) fun G => G.IsAcyclic) atTop (𝓝 1) := by
  sorry

end Erdos1960
