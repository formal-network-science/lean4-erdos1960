module

public import Erdos1960.Defs
public import NetSciRandomGraphs.UniformGraph.Count

/-! # Counting the graphs with given edges

The number of graphs with `n` vertices and `N` edges is `C_{n,N} = binom(binom(n, 2), N)`, and the
number of those that contain every pair of a set `S` and no pair of a set `T` is
`binom(binom(n, 2) - #S - #T, N - #S)`. Every exact formula of the paper for a probability or a mean
value comes from this count. The proofs are in the library NetSciRandomGraphs, whose definitions of
the graphs and of the pairs have the same bodies as those of this paper. -/

@[expose] public section

namespace Erdos1960

open Finset NetSciRandomGraphs

variable {n N : ℕ}

theorem graphs_eq (n N : ℕ) : graphs n N = UniformGraph.graphs n N := rfl

theorem pairs_eq (n : ℕ) : pairs n = UniformGraph.pairs n := rfl

theorem card_pairs (n : ℕ) : #(pairs n) = n.choose 2 := UniformGraph.card_pairs n

theorem mem_pairs {e : Sym2 (Fin n)} : e ∈ pairs n ↔ ¬ e.IsDiag := UniformGraph.mem_pairs

theorem mem_graphs {G : SimpleGraph (Fin n)} : G ∈ graphs n N ↔ G.edgeSet.ncard = N :=
  UniformGraph.mem_graphs

theorem edgeSet_subset_pairs (G : SimpleGraph (Fin n)) : G.edgeSet ⊆ pairs n :=
  UniformGraph.edgeSet_subset_pairs G

open Classical in
/-- The number of graphs with `N` edges that contain every pair of `S` and no pair of `T`. -/
theorem card_graphs_filter {S T : Finset (Sym2 (Fin n))} (hS : S ⊆ pairs n) (hT : T ⊆ pairs n)
    (hST : Disjoint S T) (hN : #S ≤ N) :
    #{G ∈ graphs n N | (S : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
      Disjoint (T : Set (Sym2 (Fin n))) G.edgeSet} = (n.choose 2 - #S - #T).choose (N - #S) :=
  UniformGraph.card_graphs_filter hS hT hST hN

/-- `C_{n,N} = binom(binom(n, 2), N)`: the number of graphs with `n` vertices and `N` edges. -/
theorem card_graphs (n N : ℕ) : #(graphs n N) = (n.choose 2).choose N :=
  UniformGraph.card_graphs n N

theorem card_graphs_pos (h : N ≤ n.choose 2) : 0 < #(graphs n N) := UniformGraph.card_graphs_pos h

end Erdos1960
