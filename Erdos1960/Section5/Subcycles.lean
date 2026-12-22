module

public import Erdos1960.Section3.Copies
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Section 5: cycles as subgraphs and as closed walks

A cycle of order `k` contained in `G` is a subgraph isomorphic with the cycle `C_k`. No edge of such
a subgraph is a bridge, and a point belongs to such a subgraph if and only if a closed walk that is
a cycle starts in it. A connected graph with as many edges as points contains exactly one cycle. -/

@[expose] public section

namespace Erdos1960

open Finset
open SimpleGraph (cycleGraph Copy)

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- `H` is a cycle. -/
def IsCycleIn (H : G.Subgraph) : Prop :=
  ∃ k, 3 ≤ k ∧ Nonempty (cycleGraph k ≃g H.coe)

theorem allCycles_eq_ncard (G : SimpleGraph V) :
    allCycles G = {H : G.Subgraph | IsCycleIn H}.ncard := rfl

theorem IsCycleIn.exists_copy {H : G.Subgraph} (h : IsCycleIn H) :
    ∃ k, 3 ≤ k ∧ ∃ f : Copy (cycleGraph k) G, f.toSubgraph = H := by
  obtain ⟨k, hk, hH⟩ := h
  have : H ∈ Set.range (Copy.toSubgraph (H := cycleGraph k)) := by
    rw [Copy.range_toSubgraph]; exact hH
  exact ⟨k, hk, this⟩

theorem isCycleIn_toSubgraph (hk : 3 ≤ k) (f : Copy (cycleGraph k) G) :
    IsCycleIn f.toSubgraph := ⟨k, hk, ⟨f.isoToSubgraph⟩⟩

theorem edgeSet_toSubgraph {W : Type*} {F : SimpleGraph W} (f : Copy F G) :
    f.toSubgraph.edgeSet = Sym2.map f '' F.edgeSet := by
  rw [Copy.toSubgraph, SimpleGraph.Subgraph.edgeSet_map, SimpleGraph.Subgraph.edgeSet_top]
  rfl

/-- Every edge of `C_k` belongs to the closed walk around `C_k`. -/
theorem mem_edges_cycle {m : ℕ} {e : Sym2 (Fin (m + 3))} (he : e ∈ (cycleGraph (m + 3)).edgeSet) :
    e ∈ (SimpleGraph.cycleGraph.cycle m).edges := by
  classical
  have h1 : (SimpleGraph.cycleGraph.cycle m).edges.toFinset ⊆ (cycleGraph (m + 3)).edgeFinset :=
    fun e he => SimpleGraph.mem_edgeFinset.2
      (SimpleGraph.Walk.edges_subset_edgeSet _ (List.mem_toFinset.1 he))
  have h2 := eq_of_subset_of_card_le h1 (by
    rw [List.toFinset_card_of_nodup SimpleGraph.cycleGraph.isCycle_cycle.edges_nodup,
      SimpleGraph.Walk.length_edges, SimpleGraph.cycleGraph.length_cycle, ← Set.ncard_coe_finset,
      SimpleGraph.coe_edgeFinset, ncard_edgeSet_cycleGraph (by omega)])
  exact List.mem_toFinset.1 (h2 ▸ SimpleGraph.mem_edgeFinset.2 he)

/-- No edge of a cycle is a bridge. -/
theorem IsCycleIn.not_isBridge {H : G.Subgraph} (h : IsCycleIn H) {e : Sym2 V}
    (he : e ∈ H.edgeSet) : ¬ G.IsBridge e := by
  obtain ⟨k, hk, f, rfl⟩ := h.exists_copy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [edgeSet_toSubgraph] at he
  obtain ⟨d, hd, rfl⟩ := he
  intro hb
  refine hb.notMem_edges_of_isCycle (SimpleGraph.cycleGraph.isCycle_cycle.map f.injective) ?_
  rw [SimpleGraph.Walk.edges_map]
  exact List.mem_map_of_mem (mem_edges_cycle hd)

/-- A cycle that does not contain the edge `e` is a cycle of the graph without `e`. -/
theorem IsCycleIn.not_isAcyclic {H : G.Subgraph} (h : IsCycleIn H) {e : Sym2 V}
    (he : e ∉ H.edgeSet) : ¬ (G.deleteEdges {e}).IsAcyclic := by
  obtain ⟨k, hk, f, rfl⟩ := h.exists_copy
  rw [edgeSet_toSubgraph] at he
  rw [SimpleGraph.isAcyclic_iff_free_cycleGraph]
  intro h1
  refine h1 k hk ⟨⟨⟨f, fun {i j} hij => ?_⟩, f.injective⟩⟩
  rw [SimpleGraph.deleteEdges_adj]
  exact ⟨f.toHom.map_adj hij, fun h2 => he ⟨s(i, j), hij, h2⟩⟩

/-- If the graph without the edge `e` contains a cycle, then `G` contains a cycle without `e`. -/
theorem exists_isCycleIn {e : Sym2 V} (h : ¬ (G.deleteEdges {e}).IsAcyclic) :
    ∃ H : G.Subgraph, IsCycleIn H ∧ e ∉ H.edgeSet := by
  rw [SimpleGraph.isAcyclic_iff_free_cycleGraph] at h
  push Not at h
  obtain ⟨k, hk, h⟩ := h
  obtain ⟨f⟩ := h
  refine ⟨((Copy.ofLE _ _ (G.deleteEdges_le {e})).comp f).toSubgraph,
    isCycleIn_toSubgraph hk _, ?_⟩
  rw [edgeSet_toSubgraph]
  rintro ⟨d, hd, hde⟩
  induction d with
  | _ i j =>
    have h1 := f.toHom.map_adj hd
    rw [SimpleGraph.deleteEdges_adj] at h1
    exact h1.2 hde

/-- The points of a cycle are the endpoints of its edges. -/
theorem IsCycleIn.mem_verts_iff {H : G.Subgraph} (h : IsCycleIn H) {v : V} :
    v ∈ H.verts ↔ ∃ e ∈ H.edgeSet, v ∈ e := by
  constructor
  · intro hv
    obtain ⟨k, hk, ⟨φ⟩⟩ := h
    obtain ⟨w, hw⟩ : ((cycleGraph k).neighborSet (φ.symm ⟨v, hv⟩)).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _), ncard_neighborSet_cycleGraph hk]
      exact two_pos
    have h1 := φ.toHom.map_adj ((SimpleGraph.mem_neighborSet _ _ _).1 hw)
    have h2 : H.Adj (φ (φ.symm ⟨v, hv⟩)) (φ w) := h1
    rw [φ.apply_symm_apply] at h2
    exact ⟨_, SimpleGraph.Subgraph.mem_edgeSet.2 h2, Sym2.mem_mk_left _ _⟩
  · rintro ⟨e, he, hv⟩
    exact SimpleGraph.Subgraph.mem_verts_of_mem_edge he hv

/-- A cycle is determined by its edges. -/
theorem IsCycleIn.eq_of_edgeSet_eq {H H' : G.Subgraph} (h : IsCycleIn H)
    (h' : IsCycleIn H') (he : H.edgeSet = H'.edgeSet) : H = H' := by
  refine SimpleGraph.Subgraph.ext ?_ ?_
  · ext v
    rw [h.mem_verts_iff, h'.mem_verts_iff, he]
  · ext u v
    rw [← SimpleGraph.Subgraph.mem_edgeSet, ← SimpleGraph.Subgraph.mem_edgeSet, he]

/-- A point belongs to a cycle if and only if some closed walk that starts in it is a cycle. -/
theorem exists_isCycle_iff {v : V} :
    (∃ p : G.Walk v v, p.IsCycle) ↔ ∃ H : G.Subgraph, IsCycleIn H ∧ v ∈ H.verts := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    have key {i j : Fin p.length} (h : (j - i).val = 1) :
        G.Adj (p.getVert i) (p.getVert j) := by
      rcases Nat.lt_or_ge j i with hij | hij
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hij)] at h
        rw [show (i : ℕ) = p.length - 1 by lia, show (j : ℕ) = 0 by lia,
          SimpleGraph.Walk.getVert_zero]
        exact p.adj_penultimate hp.not_nil
      · grind [SimpleGraph.Walk.adj_getVert_succ, Fin.sub_val_of_le]
    have h3 := hp.three_le_length
    let f : Copy (cycleGraph p.length) G :=
      ⟨⟨fun i => p.getVert i, fun hij =>
        (SimpleGraph.cycleGraph_adj'.mp hij).elim (key · |>.symm) key⟩, fun i j hij => by
        have := hp.getVert_injOn'
        simp only [RelHom.coeFn_mk] at hij
        exact Fin.ext (this i.2 j.2 hij)⟩
    refine ⟨f.toSubgraph, isCycleIn_toSubgraph h3 f, ?_⟩
    refine ⟨⟨0, by omega⟩, Set.mem_univ _, ?_⟩
    exact p.getVert_zero
  · rintro ⟨H, hH, hv⟩
    obtain ⟨k, hk, f, rfl⟩ := hH.exists_copy
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨u, -, rfl⟩ := hv
    have hu := SimpleGraph.cycleGraph.mem_support_cycle u
    exact ⟨((SimpleGraph.cycleGraph.cycle m).rotate u hu).map f.toHom,
      (SimpleGraph.cycleGraph.isCycle_cycle.rotate hu).map f.injective⟩

theorem ncard_edgeSet_deleteEdges [Finite V] {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).edgeSet.ncard + 1 = G.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_sdiff_singleton_add_one he (Set.toFinite _)]

/-- A connected graph has as many edges as points if and only if it contains exactly one cycle. -/
theorem ncard_edgeSet_eq_card_iff [Finite V] (hG : G.Connected) :
    G.edgeSet.ncard = Nat.card V ↔ allCycles G = 1 := by
  rw [allCycles_eq_ncard, Set.ncard_eq_one]
  constructor
  · intro h
    have h1 : ¬ G.IsAcyclic := fun h1 => by
      have := (SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.1 ⟨hG, h1⟩).2
      omega
    -- two cycles would leave a tree with a cycle
    have key : ∀ {H H' : G.Subgraph}, IsCycleIn H → IsCycleIn H' →
        H.edgeSet ⊆ H'.edgeSet := by
      intro H H' hH hH' e he
      by_contra he'
      have h2 := hG.preconnected.connected_deleteEdges_of_not_isBridge (hH.not_isBridge he)
      have h3 := ncard_edgeSet_deleteEdges (H.edgeSet_subset he)
      have h4 : (G.deleteEdges {e}).IsTree :=
        SimpleGraph.isTree_iff_connected_and_card.2 ⟨h2, by rw [Nat.card_coe_set_eq]; omega⟩
      exact hH'.not_isAcyclic he' h4.isAcyclic
    rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle] at h1
    obtain ⟨v, p, hp⟩ := h1
    obtain ⟨H, hH, -⟩ := exists_isCycle_iff.1 ⟨p, hp⟩
    refine ⟨H, Set.eq_singleton_iff_unique_mem.2 ⟨hH, fun H' hH' => ?_⟩⟩
    exact hH'.eq_of_edgeSet_eq hH ((key hH' hH).antisymm (key hH hH'))
  · rintro ⟨H, hH⟩
    have h1 : IsCycleIn H := by
      have : H ∈ {H : G.Subgraph | IsCycleIn H} := by rw [hH]; rfl
      exact this
    obtain ⟨v, hv⟩ : H.verts.Nonempty := by
      obtain ⟨k, hk, ⟨φ⟩⟩ := h1
      exact ⟨_, (φ ⟨0, by omega⟩).2⟩
    obtain ⟨e, he, -⟩ := h1.mem_verts_iff.1 hv
    have h2 := hG.preconnected.connected_deleteEdges_of_not_isBridge (h1.not_isBridge he)
    have h3 := ncard_edgeSet_deleteEdges (H.edgeSet_subset he)
    have h4 : (G.deleteEdges {e}).IsAcyclic := by
      by_contra h4
      obtain ⟨H', hH', he'⟩ := exists_isCycleIn h4
      have : H' ∈ {H : G.Subgraph | IsCycleIn H} := hH'
      rw [hH, Set.mem_singleton_iff] at this
      rw [this] at he'
      exact he' he
    have h5 := (SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.1 ⟨h2, h4⟩).2
    omega

end Erdos1960
