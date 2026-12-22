module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

/-! # The theorem of Kővári, Sós and Turán

T. Kővári, V. T. Sós, P. Turán, *On a problem of K. Zarankiewicz*, Colloquium Mathematicum 3 (1954)
50-57: a graph with `n` points and without a saturated even subgraph of type `(a, a)` has
`O(n^{2 - 1/a})` edges. The proof counts the pairs of a point and `a` of its neighbours. -/

@[expose] public section

namespace External.KovariSosTuran1954

/-- **[13]** (`KST`). The number of edges of a graph with `n` points that does not contain a
saturated even subgraph of type `(a, a)` is at most of the order of magnitude `n^{2 - 1/a}`. -/
theorem extremalNumber_le {a : ℕ} (ha : 1 ≤ a) : ∃ C : ℝ, ∀ n : ℕ,
    (SimpleGraph.extremalNumber n (completeBipartiteGraph (Fin a) (Fin a)) : ℝ) ≤
      C * (n : ℝ) ^ (2 - 1 / (a : ℝ)) := by
  sorry

end External.KovariSosTuran1954
