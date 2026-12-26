module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge

/-! # Adding an edge to a graph

A new edge either connects two components, and then lowers their number by `1`, or it joins two
points of one component and does not change the number of components. A property of finite graphs
that holds without edges and is preserved when an edge is added holds for every graph. -/

public section

namespace External.Berge1958

variable {V : Type*} {G : SimpleGraph V} {u v a b : V}

/-- A new edge between two points of one component does not change the number of components. -/
theorem card_connectedComponent_sup_edge_of_reachable (h : G.Reachable u v) :
    Nat.card (G ⊔ SimpleGraph.edge u v).ConnectedComponent = Nat.card G.ConnectedComponent := by
  refine (Nat.card_congr (Equiv.ofBijective
    (SimpleGraph.ConnectedComponent.map (.ofLE le_sup_left)) ⟨?_, ?_⟩)).symm
  · intro C D
    induction C using SimpleGraph.ConnectedComponent.ind with | _ a
    induction D using SimpleGraph.ConnectedComponent.ind with | _ b
    intro hab
    simp only [SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.ConnectedComponent.eq] at hab ⊢
    rcases SimpleGraph.reachable_sup_edge_iff.1 hab with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h'
    · exact (h1.trans h).trans h2
    · exact (h1.trans h.symm).trans h2
  · exact SimpleGraph.ConnectedComponent.surjective_map_ofLE le_sup_left

/-- A new edge between two components lowers the number of components by `1`. -/
theorem card_connectedComponent_sup_edge_of_not_reachable [Finite V] (h : ¬ G.Reachable u v) :
    Nat.card (G ⊔ SimpleGraph.edge u v).ConnectedComponent + 1 =
      Nat.card G.ConnectedComponent := by
  classical
  have huv : (G ⊔ SimpleGraph.edge u v).Reachable u v := by
    refine SimpleGraph.Adj.reachable (SimpleGraph.sup_adj .. |>.2 (Or.inr ?_))
    exact SimpleGraph.edge_adj .. |>.2 ⟨Or.inl ⟨rfl, rfl⟩, fun h' => h (h' ▸ .rfl)⟩
  let φ : {C : G.ConnectedComponent // C ≠ G.connectedComponentMk v} →
      (G ⊔ SimpleGraph.edge u v).ConnectedComponent :=
    fun C => SimpleGraph.ConnectedComponent.map (.ofLE le_sup_left) C.1
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨C, hC⟩ ⟨D, hD⟩
      induction C using SimpleGraph.ConnectedComponent.ind with | _ a
      induction D using SimpleGraph.ConnectedComponent.ind with | _ b
      intro hab
      simp only [φ, SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.ConnectedComponent.eq,
        ne_eq, Subtype.mk.injEq] at hab hC hD ⊢
      rcases SimpleGraph.reachable_sup_edge_iff.1 hab with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h'
      · exact absurd h2.symm hD
      · exact absurd h1 hC
    · intro C
      induction C using SimpleGraph.ConnectedComponent.ind with | _ a
      by_cases ha : G.Reachable a v
      · refine ⟨⟨G.connectedComponentMk u, by simpa using h⟩, ?_⟩
        simp only [φ, SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.ConnectedComponent.eq]
        exact huv.trans (ha.symm.mono le_sup_left)
      · exact ⟨⟨G.connectedComponentMk a, by simpa using ha⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hφ), ← Set.ncard_univ G.ConnectedComponent]
  change Nat.card ↥{C : G.ConnectedComponent | C ≠ G.connectedComponentMk v} + 1 = _
  rw [Nat.card_coe_set_eq, ← Set.ncard_sdiff_singleton_add_one
    (Set.mem_univ (G.connectedComponentMk v)) (Set.toFinite _)]
  congr 2
  ext C
  simp

/-- The number of edges after an edge is added. -/
theorem ncard_edgeSet_sup_edge [Finite V] (huv : u ≠ v) (h : ¬ G.Adj u v) :
    (G ⊔ SimpleGraph.edge u v).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne huv, Set.union_singleton,
    Set.ncard_insert_of_notMem h (Set.toFinite _)]

/-- **Adding the edges one after another.** A property of the graphs with the points `V` that holds
for the graph without edges and that is preserved when an edge is added holds for every graph. -/
theorem edge_induction [Finite V] {P : SimpleGraph V → Prop} (bot : P ⊥)
    (add : ∀ (G : SimpleGraph V) (u v : V), u ≠ v → ¬ G.Adj u v → P G →
      P (G ⊔ SimpleGraph.edge u v)) (G : SimpleGraph V) : P G := by
  induction hm : G.edgeSet.ncard generalizing G with
  | zero =>
    rw [Set.ncard_eq_zero (Set.toFinite _), SimpleGraph.edgeSet_eq_empty] at hm
    exact hm ▸ bot
  | succ m ih =>
    obtain ⟨e, he⟩ : G.edgeSet.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    induction e with
    | _ u v =>
      have huv : G.Adj u v := he
      have hG : G.deleteEdges {s(u, v)} ⊔ SimpleGraph.edge u v = G := by
        ext a b
        simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.edge_adj,
          Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩)
          · exact h.1
          · exact huv
          · exact huv.symm
        · intro h
          by_cases h' : a = u ∧ b = v ∨ a = v ∧ b = u
          · exact Or.inr ⟨by tauto, h.ne⟩
          · exact Or.inl ⟨h, h'⟩
      have hn : ¬ (G.deleteEdges {s(u, v)}).Adj u v := by simp
      have h1 := ncard_edgeSet_sup_edge huv.ne hn
      rw [hG] at h1
      rw [← hG]
      exact add _ u v huv.ne hn (ih _ (by omega))

end External.Berge1958
