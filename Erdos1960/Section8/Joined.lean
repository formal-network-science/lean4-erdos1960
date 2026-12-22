module

public import Erdos1960.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! # Section 8: six joined groups of points

A graph with six disjoint connected groups of points, three of which are each joined to each of the
three others, contains a subdivision of the saturated even graph of type `(3, 3)`, and is not
planar. The graphs that the paper shows not to be planar are of this kind. -/

@[expose] public section

namespace Erdos1960

/-- Six disjoint connected groups of points, `A 0, A 1, A 2` and `B 0, B 1, B 2`, with an edge
between every `A i` and every `B j`. -/
structure IsJoined {V : Type*} (G : SimpleGraph V) (A B : Fin 3 → Set V) : Prop where
  connected_left : ∀ i, (G.induce (A i)).Connected
  connected_right : ∀ i, (G.induce (B i)).Connected
  disjoint_left : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  disjoint_right : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  disjoint : ∀ i j, Disjoint (A i) (B j)
  adj : ∀ i j, ∃ a ∈ A i, ∃ b ∈ B j, G.Adj a b

/-- A graph with six joined groups of points is not planar. -/
theorem IsJoined.not_isPlanar {V : Type*} {G : SimpleGraph V} {A B : Fin 3 → Set V}
    (h : IsJoined G A B) : ¬ IsPlanar G := by
  sorry

/-- A part of a planar graph is planar. -/
theorem IsPlanar.mono {V : Type*} {G H : SimpleGraph V} (h : G ≤ H) (hH : IsPlanar H) :
    IsPlanar G := by
  sorry

end Erdos1960
