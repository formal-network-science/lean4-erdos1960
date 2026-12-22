module

public import Erdos1960.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Counting the graphs with given edges

The number of graphs with `n` vertices and `N` edges is `C_{n,N} = binom(binom(n, 2), N)`, and the
number of those that contain every pair of a set `S` and no pair of a set `T` is
`binom(binom(n, 2) - #S - #T, N - #S)`: the remaining `N - #S` edges are chosen among the other
pairs. Every exact formula of the paper for a probability or a mean value comes from this count. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N : ℕ}

/-- The `binom(n, 2)` possible edges. -/
noncomputable def pairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset

theorem card_pairs (n : ℕ) : #(pairs n) = n.choose 2 := by
  rw [pairs, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

theorem mem_pairs {e : Sym2 (Fin n)} : e ∈ pairs n ↔ ¬ e.IsDiag := by
  simp [pairs]

theorem mem_graphs {G : SimpleGraph (Fin n)} : G ∈ graphs n N ↔ G.edgeSet.ncard = N := by
  simp [graphs]

theorem edgeSet_subset_pairs (G : SimpleGraph (Fin n)) : G.edgeSet ⊆ pairs n := fun e he => by
  rw [mem_coe, mem_pairs]; exact G.not_isDiag_of_mem_edgeSet he

open Classical in
/-- The number of graphs with `N` edges that contain every pair of `S` and no pair of `T`. -/
theorem card_graphs_filter {S T : Finset (Sym2 (Fin n))} (hS : S ⊆ pairs n) (hT : T ⊆ pairs n)
    (hST : Disjoint S T) (hN : #S ≤ N) :
    #{G ∈ graphs n N | (S : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
      Disjoint (T : Set (Sym2 (Fin n))) G.edgeSet} = (n.choose 2 - #S - #T).choose (N - #S) := by
  have hcard : #((pairs n \ S) \ T) = n.choose 2 - #S - #T := by
    rw [card_sdiff_of_subset, card_sdiff_of_subset hS, card_pairs]
    exact fun e he => mem_sdiff.2 ⟨hT he, fun h => disjoint_left.1 hST h he⟩
  rw [← hcard, ← card_powersetCard]
  refine card_nbij' (fun G => G.edgeFinset \ S)
    (fun U => SimpleGraph.fromEdgeSet (U ∪ S : Set (Sym2 (Fin n)))) ?_ ?_ ?_ ?_
  · intro G hG
    simp only [coe_filter, mem_graphs, Set.mem_ofPred_eq] at hG
    obtain ⟨hG, hSG, hTG⟩ := hG
    simp only [mem_coe, mem_powersetCard]
    constructor
    · intro e he
      simp only [mem_sdiff, SimpleGraph.mem_edgeFinset] at he ⊢
      exact ⟨⟨edgeSet_subset_pairs G he.1, he.2⟩, fun h => Set.disjoint_left.1 hTG h he.1⟩
    · rw [card_sdiff_of_subset, ← hG, Set.ncard_eq_toFinset_card']
      · rfl
      · intro e he; exact SimpleGraph.mem_edgeFinset.2 (hSG he)
  · intro U hU
    simp only [mem_coe, mem_powersetCard] at hU
    obtain ⟨hU, hUc⟩ := hU
    have hdiag : ∀ e ∈ (U ∪ S : Set (Sym2 (Fin n))), ¬ e.IsDiag := by
      rintro e (he | he)
      · exact mem_pairs.1 (mem_sdiff.1 (mem_sdiff.1 (hU he)).1).1
      · exact mem_pairs.1 (hS he)
    have hedge : (SimpleGraph.fromEdgeSet (U ∪ S : Set (Sym2 (Fin n)))).edgeSet =
        (U : Set (Sym2 (Fin n))) ∪ (S : Set (Sym2 (Fin n))) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_sdiff, Sym2.mem_diagSet, and_iff_left_iff_imp]
      exact hdiag e
    have hdisj : Disjoint U S := disjoint_left.2 fun e he =>
      (mem_sdiff.1 (mem_sdiff.1 (hU he)).1).2
    simp only [coe_filter, mem_graphs, Set.mem_ofPred_eq, hedge]
    refine ⟨?_, Set.subset_union_right, ?_⟩
    · rw [← coe_union, Set.ncard_coe_finset, card_union_of_disjoint hdisj, hUc]; omega
    · rw [Set.disjoint_left]
      rintro e he (h | h)
      · exact (mem_sdiff.1 (hU h)).2 he
      · exact disjoint_left.1 hST h he
  · intro G hG
    simp only [coe_filter, mem_graphs, Set.mem_ofPred_eq] at hG
    simp only [coe_sdiff, SimpleGraph.coe_edgeFinset, Set.sdiff_union_self,
      Set.union_eq_left.2 hG.2.1, SimpleGraph.fromEdgeSet_edgeSet]
  · intro U hU
    simp only [mem_coe, mem_powersetCard] at hU
    obtain ⟨hU, -⟩ := hU
    ext e
    simp only [mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff, Set.mem_union, mem_coe]
    constructor
    · rintro ⟨⟨h | h, -⟩, h'⟩
      · exact h
      · exact absurd h h'
    · intro h
      have := mem_sdiff.1 (mem_sdiff.1 (hU h)).1
      exact ⟨⟨Or.inl h, mem_pairs.1 this.1⟩, this.2⟩

/-- `C_{n,N} = binom(binom(n, 2), N)`: the number of graphs with `n` vertices and `N` edges. -/
theorem card_graphs (n N : ℕ) : #(graphs n N) = (n.choose 2).choose N := by
  classical
  have := card_graphs_filter (n := n) (N := N) (S := ∅) (T := ∅) (by simp) (by simp) (by simp)
    (by simp)
  simpa using this

theorem card_graphs_pos (h : N ≤ n.choose 2) : 0 < #(graphs n N) := by
  rw [card_graphs]; exact Nat.choose_pos h

end Erdos1960
