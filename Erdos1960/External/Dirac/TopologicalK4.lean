module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Set.Card

/-! # Dirac's theorem on topological complete graphs of order 4

G. Dirac's result, which the paper quotes as unpublished: a graph with `n ≥ 2` points and at least
`2n - 2` edges contains a topological complete graph of order `4`. It was published in G. A. Dirac,
*In abstrakten Graphen vorhandene vollständige 4-Graphen und ihre Unterteilungen*, Mathematische
Nachrichten 22 (1960) 61-85. -/

@[expose] public section

/-- `G` contains a topological complete graph of order `k`: `k` points such that any two of them can
be connected by a path, and these paths do not intersect except in their endpoints. -/
def SimpleGraph.ContainsTopologicalComplete {V : Type*} (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (φ : Fin k ↪ V) (p : ∀ i j, G.Walk (φ i) (φ j)), (∀ i j, i < j → (p i j).IsPath) ∧
    (∀ i j l, i < j → φ l ∈ (p i j).support → l = i ∨ l = j) ∧
    ∀ i j i' j', i < j → i' < j' → (i, j) ≠ (i', j') →
      ∀ v ∈ (p i j).support, v ∈ (p i' j').support → v ∈ Set.range φ

namespace External.Dirac

/-- **Dirac** (`Dirac`). If `N ≥ 2n - 2`, where `n ≥ 2`, then every graph with `n` points and `N` edges
contains a topological complete graph of order `4`. -/
theorem containsTopologicalComplete_four {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (h : 2 * n - 2 ≤ G.edgeSet.ncard) : G.ContainsTopologicalComplete 4 := by
  sorry

end External.Dirac
