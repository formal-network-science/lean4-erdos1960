module

public import Erdos1960.External.Berge1958.AddEdge
public import Erdos1960.Model.Evolution
public import Erdos1960.Model.Prob
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Section 6: a new edge

A new edge that joins two points of one component makes a new cycle. The edge that the evolution
adds to `Γ_{n,N}` is any of the pairs that are not yet edges, all of them equally probable; hence
the mean number of components is `n - N` plus the sum, over the steps, of the probabilities that
the new edge joins two points of one component. -/

@[expose] public section

namespace Erdos1960

open Finset

/-! ### New cycles -/

/-- A subgraph of `G` as a subgraph of a graph with more edges. -/
private def liftSubgraph {V : Type*} {G G' : SimpleGraph V} (h : G ≤ G') (H : G.Subgraph) :
    G'.Subgraph where
  verts := H.verts
  Adj := H.Adj
  adj_sub a := h (H.adj_sub a)
  edge_vert := H.edge_vert
  symm := H.symm

private theorem liftSubgraph_injective {V : Type*} {G G' : SimpleGraph V} (h : G ≤ G') :
    Function.Injective (liftSubgraph h) := fun _ _ hHK =>
  SimpleGraph.Subgraph.ext (congrArg (fun S : G'.Subgraph => S.verts) hHK)
    (congrArg (fun S : G'.Subgraph => S.Adj) hHK)

/-- More edges do not lower the number of cycles. -/
theorem allCycles_le_of_le {n : ℕ} {G G' : SimpleGraph (Fin n)} (h : G ≤ G') :
    allCycles G ≤ allCycles G' := by
  rw [allCycles, allCycles, ← Set.ncard_image_of_injective _ (liftSubgraph_injective h)]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨K, hK, rfl⟩
  exact hK

/-- An edge that belongs to a closed walk without repetitions belongs to a subgraph that is a
cycle. -/
theorem exists_cycleGraph_iso_of_isCycle {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk w w} (hp : p.IsCycle) (he : s(u, v) ∈ p.edges) :
    ∃ H : G.Subgraph, H.Adj u v ∧ Nonempty (SimpleGraph.cycleGraph p.length ≃g H.coe) := by
  classical
  let K : SimpleGraph V := SimpleGraph.fromEdgeSet {e | e ∈ p.edges}
  have hK : ∀ e, e ∈ K.edgeSet ↔ e ∈ p.edges := by
    intro e
    simp only [K, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
      Sym2.mem_diagSet, and_iff_left_iff_imp]
    exact fun h => G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet h)
  have hKG : K ≤ G := SimpleGraph.edgeSet_subset_edgeSet.1 fun e h =>
    p.edges_subset_edgeSet ((hK e).1 h)
  have h3 : 2 < p.length := hp.three_le_length
  obtain ⟨f⟩ := (SimpleGraph.cycleGraph_isContained_iff h3).2
    ⟨w, p.transfer K fun e h => (hK e).2 h, hp.transfer _, SimpleGraph.Walk.length_transfer ..⟩
  let f' : SimpleGraph.Copy (SimpleGraph.cycleGraph p.length) G :=
    (SimpleGraph.Copy.ofLE K G hKG).comp f
  refine ⟨f'.toSubgraph, ?_, ⟨f'.isoToSubgraph⟩⟩
  by_contra hn
  -- otherwise the copy avoids the edge `uv`, and there are not enough edges
  have h4 : (SimpleGraph.cycleGraph p.length).IsContained (K.deleteEdges {s(u, v)}) := by
    refine ⟨⟨⟨f, fun {i j} hij => ?_⟩, f.injective⟩⟩
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨f.toHom.map_adj hij, fun h => hn ?_⟩
    have h5 : f'.toSubgraph.Adj (f i) (f j) := by
      have := (f'.isoToSubgraph.map_adj_iff (v := i) (w := j)).2 hij
      exact this
    rcases Sym2.eq_iff.1 h with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · rwa [h6, h7] at h5
    · rw [h6, h7] at h5
      exact h5.symm
  obtain ⟨a, q, hq, hlen⟩ := (SimpleGraph.cycleGraph_isContained_iff h3).1 h4
  have h5 : q.edges.toFinset ⊆ p.edges.toFinset.erase s(u, v) := by
    intro e h
    rw [List.mem_toFinset] at h
    have h6 := q.edges_subset_edgeSet h
    rw [SimpleGraph.edgeSet_deleteEdges] at h6
    exact mem_erase.2 ⟨h6.2, List.mem_toFinset.2 ((hK e).1 h6.1)⟩
  have h6 := card_le_card h5
  rw [card_erase_of_mem (List.mem_toFinset.2 he),
    List.toFinset_card_of_nodup hq.isTrail.edges_nodup,
    List.toFinset_card_of_nodup hp.isTrail.edges_nodup, SimpleGraph.Walk.length_edges,
    SimpleGraph.Walk.length_edges, hlen] at h6
  omega

/-- **Section 6** (`eq:6.5:new-cycle`). A new edge that joins two points of one component makes at
least one new cycle. -/
theorem allCycles_lt_sup_edge {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} (huv : u ≠ v)
    (h : ¬ G.Adj u v) (hr : G.Reachable u v) :
    allCycles G < allCycles (G ⊔ SimpleGraph.edge u v) := by
  have hle : G ≤ G ⊔ SimpleGraph.edge u v := le_sup_left
  have hadj : (G ⊔ SimpleGraph.edge u v).Adj u v :=
    SimpleGraph.sup_adj .. |>.2 (Or.inr (SimpleGraph.edge_adj .. |>.2 ⟨Or.inl ⟨rfl, rfl⟩, huv⟩))
  have hr' : ((G ⊔ SimpleGraph.edge u v).deleteEdges {s(u, v)}).Reachable u v := by
    refine hr.mono fun a b hab => ?_
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨hle hab, fun h' => h ?_⟩
    rw [← SimpleGraph.mem_edgeSet, ← h']
    exact hab
  obtain ⟨w, p, hp, he⟩ := SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.1
    ⟨hadj, hr'⟩
  obtain ⟨H, hH, hiso⟩ := exists_cycleGraph_iso_of_isCycle hp he
  rw [allCycles, allCycles, ← Set.ncard_image_of_injective _ (liftSubgraph_injective hle)]
  refine Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ (Set.toFinite _)
  · rintro _ ⟨K, hK, rfl⟩
    exact hK
  · obtain ⟨K, -, hK⟩ := hsub (show H ∈ {H : (G ⊔ SimpleGraph.edge u v).Subgraph | ∃ k, 3 ≤ k ∧
      Nonempty (SimpleGraph.cycleGraph k ≃g H.coe)} from ⟨p.length, hp.three_le_length, hiso⟩)
    rw [← hK] at hH
    exact h (K.adj_sub hH)

/-! ### The next edge of the evolution -/

variable {n N : ℕ}

private theorem sup_fromEdgeSet_singleton (G : SimpleGraph (Fin n)) (u v : Fin n) :
    G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} = G ⊔ SimpleGraph.edge u v := rfl

open Classical in
private theorem mem_newPairs_iff_notMem_edgeSet {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ newPairs G ↔ ¬ e.IsDiag ∧ e ∉ G.edgeSet := by
  rw [newPairs, mem_filter, mem_pairs]

private theorem edgeSet_sup_singleton {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    (he : ¬ e.IsDiag) : (G ⊔ SimpleGraph.fromEdgeSet {e}).edgeSet = insert e G.edgeSet := by
  rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet, Set.union_comm]
  have : ({e} : Set (Sym2 (Fin n))) \ Sym2.diagSet = {e} := by
    rw [sdiff_eq_left, Set.disjoint_singleton_left]
    exact fun h => he (Sym2.mem_diagSet.1 h)
  rw [this, Set.singleton_union]

/-- The graphs with `N + 1` edges, with one of the edges, are the graphs with `N` edges, with one of
the pairs that are not yet edges. -/
private theorem sum_newPairs_eq (X : SimpleGraph (Fin n) → ℝ) :
    ∑ G ∈ graphs n N, ∑ e ∈ newPairs G, X (G ⊔ SimpleGraph.fromEdgeSet {e}) =
      ((N : ℝ) + 1) * ∑ G ∈ graphs n (N + 1), X G := by
  classical
  have h1 : ∀ G ∈ graphs n (N + 1), ((N : ℝ) + 1) * X G = ∑ _e ∈ (Set.toFinite G.edgeSet).toFinset,
      X G := by
    intro G hG
    have : #(Set.toFinite G.edgeSet).toFinset = N + 1 := by
      rw [← mem_graphs.1 hG, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    rw [sum_const, this, nsmul_eq_mul]
    push_cast
    ring
  rw [mul_sum, sum_congr rfl h1, sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨p.1 ⊔ SimpleGraph.fromEdgeSet {p.2}, p.2⟩)
    (fun p => ⟨p.1.deleteEdges {p.2}, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨G, e⟩ h
    rw [mem_sigma, mem_newPairs_iff_notMem_edgeSet, mem_graphs] at h
    obtain ⟨h2, h3, h4⟩ := h
    refine mem_sigma.2 ⟨mem_graphs.2 ?_, (Set.Finite.mem_toFinset _).2 ?_⟩
    · rw [edgeSet_sup_singleton h3, Set.ncard_insert_of_notMem h4 (Set.toFinite _), h2]
    · rw [edgeSet_sup_singleton h3]
      exact Set.mem_insert _ _
  · rintro ⟨G, e⟩ h
    rw [mem_sigma, mem_graphs, Set.Finite.mem_toFinset] at h
    obtain ⟨h2, h3⟩ := h
    rw [mem_sigma, mem_newPairs_iff_notMem_edgeSet, mem_graphs]
    simp only [SimpleGraph.edgeSet_deleteEdges]
    refine ⟨?_, G.not_isDiag_of_mem_edgeSet h3, by simp⟩
    rw [Set.ncard_sdiff_singleton_of_mem h3, h2, Nat.add_sub_cancel]
  · rintro ⟨G, e⟩ h
    rw [mem_sigma, mem_newPairs_iff_notMem_edgeSet, mem_graphs] at h
    obtain ⟨h2, h3, h4⟩ := h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    refine SimpleGraph.edgeSet_injective ?_
    rw [SimpleGraph.edgeSet_deleteEdges, edgeSet_sup_singleton h3,
      Set.insert_sdiff_self_of_notMem h4]
  · rintro ⟨G, e⟩ h
    rw [mem_sigma, mem_graphs, Set.Finite.mem_toFinset] at h
    obtain ⟨h2, h3⟩ := h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    refine SimpleGraph.edgeSet_injective ?_
    rw [edgeSet_sup_singleton (G.not_isDiag_of_mem_edgeSet h3), SimpleGraph.edgeSet_deleteEdges,
      Set.insert_sdiff_singleton, Set.insert_eq_of_mem h3]
  · rintro ⟨G, e⟩ _
    rfl

/-- **The next edge.** The random graph `Γ_{n,N+1}` is `Γ_{n,N}` with one more edge, which is any of
the pairs that are not yet edges, all of them equally probable. -/
theorem mean_succ_eq_newPairs (h : N < n.choose 2) (X : SimpleGraph (Fin n) → ℝ) :
    mean n (N + 1) X = mean n N fun G =>
      (∑ e ∈ newPairs G, X (G ⊔ SimpleGraph.fromEdgeSet {e})) / ((n.choose 2 : ℝ) - N) := by
  have h1 : (0 : ℝ) < #(graphs n N) := by exact_mod_cast card_graphs_pos h.le
  have h2 : (0 : ℝ) < #(graphs n (N + 1)) := by exact_mod_cast card_graphs_pos (Nat.succ_le_of_lt h)
  have h3 : (0 : ℝ) < (n.choose 2 : ℝ) - N := by
    rw [sub_pos]; exact_mod_cast h
  have h4 : (#(graphs n N) : ℝ) * ((n.choose 2 : ℝ) - N) = (N + 1) * #(graphs n (N + 1)) := by
    have h5 := sum_newPairs_eq (n := n) (N := N) fun _ => 1
    simp only [sum_const, nsmul_eq_mul, mul_one] at h5
    rw [← h5, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun G hG => ?_
    rw [card_newPairs hG, Nat.cast_sub h.le]
  rw [mean, mean, ← sum_div, sum_newPairs_eq, div_div, mul_comm ((n.choose 2 : ℝ) - N), h4,
    mul_div_mul_left _ _ (by positivity : (N : ℝ) + 1 ≠ 0)]

open Classical in
/-- The pairs that are not yet edges and that join two points of one component. -/
noncomputable def innerPairs (G : SimpleGraph (Fin n)) : Finset (Sym2 (Fin n)) :=
  {e ∈ newPairs G | ∀ a ∈ e, ∀ b ∈ e, G.Reachable a b}

open Classical in
/-- The number of components after a new edge. -/
private theorem components_sup_singleton {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    (he : e ∈ newPairs G) : (components (G ⊔ SimpleGraph.fromEdgeSet {e}) : ℝ) =
      (components G : ℝ) - 1 + if e ∈ innerPairs G then 1 else 0 := by
  induction e with
  | _ u v =>
    have h1 : s(u, v) ∈ innerPairs G ↔ G.Reachable u v := by
      rw [innerPairs, mem_filter, and_iff_right he]
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      exact ⟨fun h => h.1.2, fun h => ⟨⟨.rfl, h⟩, h.symm, .rfl⟩⟩
    rw [sup_fromEdgeSet_singleton]
    by_cases h : G.Reachable u v
    · rw [ite_eq_left (h1.2 h), components, components,
        External.Berge1958.card_connectedComponent_sup_edge_of_reachable h]
      ring
    · have h2 := External.Berge1958.card_connectedComponent_sup_edge_of_not_reachable h
      rw [ite_eq_right (mt h1.1 h), components, components, ← h2]
      push_cast
      ring

/-- The mean number of components after the next edge. -/
theorem mean_components_succ (h : N < n.choose 2) :
    mean n (N + 1) (fun G => (components G : ℝ)) = mean n N (fun G => (components G : ℝ)) - 1 +
      mean n N (fun G => (#(innerPairs G) : ℝ)) / ((n.choose 2 : ℝ) - N) := by
  classical
  have h3 : (0 : ℝ) < (n.choose 2 : ℝ) - N := by
    rw [sub_pos]; exact_mod_cast h
  have h1 : ∀ G ∈ graphs n N, (∑ e ∈ newPairs G,
      (components (G ⊔ SimpleGraph.fromEdgeSet {e}) : ℝ)) / ((n.choose 2 : ℝ) - N) =
        ((components G : ℝ) - 1) + ((n.choose 2 : ℝ) - N)⁻¹ * #(innerPairs G) := by
    intro G hG
    have h2 : #{e ∈ newPairs G | e ∈ innerPairs G} = #(innerPairs G) := by
      congr 1
      ext e
      simp only [innerPairs, mem_filter]
      tauto
    rw [sum_congr rfl fun e he => components_sup_singleton he, sum_add_distrib, sum_const,
      sum_boole, h2, card_newPairs hG, nsmul_eq_mul, Nat.cast_sub h.le, add_div,
      mul_div_cancel_left₀ _ h3.ne', div_eq_inv_mul]
  rw [mean_succ_eq_newPairs h, mean_congr h1, mean_add, mean_sub, mean_const_mul, mean_const h.le,
    inv_mul_eq_div]

/-- **Section 6** (`eq:6.5:process`). The mean number of components is `n - N` plus the sum, over
the steps of the evolution, of the probabilities that the new edge joins two points of one
component. -/
theorem mean_components_eq (h : N ≤ n.choose 2) :
    mean n N (fun G => (components G : ℝ)) = (n : ℝ) - N +
      ∑ t ∈ range N, mean n t (fun G => (#(innerPairs G) : ℝ)) / ((n.choose 2 : ℝ) - t) := by
  induction N with
  | zero =>
    have h1 : ∀ G ∈ graphs n 0, (components G : ℝ) = n := by
      intro G hG
      rw [mem_graphs, Set.ncard_eq_zero (Set.toFinite _), SimpleGraph.edgeSet_eq_empty] at hG
      have h2 := (SimpleGraph.isAcyclic_bot (V := Fin n)).ncard_edgeSet_add_card_connectedComponent
      rw [SimpleGraph.edgeSet_bot, Set.ncard_empty, zero_add, Nat.card_fin] at h2
      rw [hG, components, h2]
    rw [mean_congr h1, mean_const h]
    simp
  | succ N ih =>
    rw [mean_components_succ h, ih (by omega), sum_range_succ]
    push_cast
    ring

/-- The number of the pairs of points in one component is at most `∑_v |C(v)|`. -/
theorem card_innerPairs_le (G : SimpleGraph (Fin n)) :
    #(innerPairs G) ≤ ∑ v, (G.connectedComponentMk v).supp.ncard := by
  classical
  have h1 : innerPairs G ⊆ (univ.sigma fun v : Fin n =>
      ({w | G.Reachable w v} : Finset (Fin n))).image fun p => s(p.1, p.2) := by
    intro e he
    rw [innerPairs, mem_filter] at he
    induction e with
    | _ u v =>
      refine mem_image.2 ⟨⟨u, v⟩, mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩, rfl⟩
      exact he.2 v (Sym2.mem_mk_right _ _) u (Sym2.mem_mk_left _ _)
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [card_sigma]
  refine sum_le_sum fun v _ => le_of_eq ?_
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [SimpleGraph.ConnectedComponent.mem_supp_iff]

end Erdos1960
