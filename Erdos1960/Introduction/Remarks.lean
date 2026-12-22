module

public import Erdos1960.Model.Prob
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

/-! # Remarks of the introduction

The number of edges of the binomial random graph `Γ**_{n,N}`, the degree of a graph, the number of
edges of a tree, and the asymptotic formula (7) for the binomial coefficients. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics MeasureTheory
open scoped SimpleGraph

/-- **Introduction** (`model3`). When each of the `binom(n, 2)` pairs is selected independently with
the probability `p`, the mean number of edges is `binom(n, 2) p`. -/
theorem integral_edges_binomialRandom (n : ℕ) (p : unitInterval) :
    ∫ G, (G.edgeSet.ncard : ℝ) ∂(SimpleGraph.binomialRandom (Fin n) p) = n.choose 2 * p := by
  sorry

open Classical in
/-- The probability of a property of the random graph `Γ*_{n,N}`: each of the `N` edges is chosen
among all the `binom(n, 2)` pairs, those chosen before included. Parallel edges are counted once in
the graph. -/
noncomputable def probMulti (n N : ℕ) (A : SimpleGraph (Fin n) → Prop) : ℝ :=
  (Finset.card {f : Fin N → pairs n |
    A (SimpleGraph.fromEdgeSet (Set.range fun i => (f i : Sym2 (Fin n))))} : ℝ) / n.choose 2 ^ N

/-- **Introduction** (`model2`). The probabilities of the properties of `Γ_{n,N}` and of `Γ*_{n,N}`
are asymptotically equal, uniformly in the property, if the number `N` of edges is not too large,
namely `N = o(n)`. -/
theorem tendsto_prob_sub_probMulti {N : ℕ → ℕ}
    (hN : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A : SimpleGraph (Fin n) → Prop,
      |prob n (N n) A - probMulti n (N n) A| < ε := by
  sorry

/-- **Introduction** (`avg-degree`). `2N / n` is the average degree of the vertices of a graph with
`n` vertices and `N` edges. -/
theorem average_degree {n N : ℕ} {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N) :
    (∑ v, ((G.neighborSet v).ncard : ℝ)) / n = 2 * N / n := by
  sorry

/-- **Introduction** (`tree-edges`). A tree of order `k` has `k - 1` edges. -/
theorem tree_edges {k : ℕ} {T : SimpleGraph (Fin k)} (hT : T.IsTree) :
    T.edgeSet.ncard = k - 1 := by
  sorry

/-- **(7)** (`eq:7`). `binom(n, k) ~ n^k exp(-k²/2n - k³/6n²) / k!` for `k = o(n^{3/4})`. -/
theorem equation7 {k : ℕ → ℕ}
    (hk : (fun n => (k n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ)) :
    (fun n : ℕ => (n.choose (k n) : ℝ)) ~[atTop] fun n =>
      (n : ℝ) ^ k n * Real.exp (-(k n : ℝ) ^ 2 / (2 * n) - (k n : ℝ) ^ 3 / (6 * n ^ 2)) /
        (k n).factorial := by
  sorry

end Erdos1960
