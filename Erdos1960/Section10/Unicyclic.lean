module

public import Erdos1960.External.Dirac.TopologicalK4
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Tactic.FinCases

/-! # Section 10: connected graphs with one cycle

A connected graph with as many edges as points becomes a tree when an edge of its cycle is deleted.
Its points can be coloured by `3` colours, or by `2` when the cycle is of even order, and it
contains no topological complete graph of order `4`. -/

@[expose] public section

namespace Erdos1960.Remarks

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- When an edge of a cycle of a connected graph with as many edges as points is deleted, the rest
is a tree. -/
theorem isTree_deleteEdges [Finite V] (hG : G.Connected) (he : G.edgeSet.ncard = Nat.card V)
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) {e : Sym2 V} (hec : e ∈ c.edges) :
    (G.deleteEdges {e}).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨hG.preconnected.connected_deleteEdges_of_not_isBridge
    fun hb => hb.notMem_edges_of_isCycle hc hec, ?_⟩
  have h1 : (G.deleteEdges {e}).edgeSet = G.edgeSet \ {e} := by
    rw [edgeSet_deleteEdges]
  rw [Nat.card_coe_set_eq, h1, Set.ncard_sdiff_singleton_of_mem (c.edges_subset_edgeSet hec), he]
  have : 0 < Nat.card V := by
    have := Nonempty.intro v
    exact Nat.card_pos
  omega

theorem exists_isTree_deleteEdges [Finite V] (hG : G.Connected)
    (he : G.edgeSet.ncard = Nat.card V) :
    ∃ u v, G.Adj u v ∧ (G.deleteEdges {s(u, v)}).IsTree := by
  have := hG.nonempty
  obtain ⟨w, c, hc⟩ := exists_isCycle_of_card_le he.ge
  obtain ⟨e, hec⟩ := List.exists_mem_of_ne_nil c.edges fun h => hc.not_nil (by
    rw [← Walk.length_eq_zero_iff, ← Walk.length_edges, h, List.length_nil])
  induction e with
  | _ u v => exact ⟨u, v, c.adj_of_mem_edges hec, isTree_deleteEdges hG he hc hec⟩

/-- A graph that becomes acyclic when one edge is deleted can be coloured by `3` colours: one
endpoint of the edge gets a colour of its own. -/
theorem colorable_three_of_deleteEdges {u v : V} (h : (G.deleteEdges {s(u, v)}).IsAcyclic) :
    G.Colorable 3 := by
  classical
  obtain ⟨C⟩ := h.colorable_two
  refine ⟨Coloring.mk (fun x => if x = u then 2 else (C x).castSucc) fun {a b} hab => ?_⟩
  by_cases ha : a = u
  · have hb : b ≠ u := fun hb => hab.ne (ha.trans hb.symm)
    rw [ite_eq_left ha, ite_eq_right hb]
    exact fun h => (C b).castSucc_lt_last.ne h.symm
  · by_cases hb : b = u
    · rw [ite_eq_right ha, ite_eq_left hb]
      exact fun h => (C a).castSucc_lt_last.ne h
    · rw [ite_eq_right ha, ite_eq_right hb]
      have h1 : (G.deleteEdges {s(u, v)}).Adj a b := by
        rw [deleteEdges_adj]
        refine ⟨hab, fun h => ?_⟩
        rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h) with ⟨h, -⟩ | ⟨-, h⟩
        · exact ha h
        · exact hb h
      exact fun h => C.valid h1 (Fin.castSucc_injective _ h)

/-- A connected graph with as many edges as points can be coloured by `3` colours. -/
theorem colorable_three [Finite V] (hG : G.Connected) (he : G.edgeSet.ncard = Nat.card V) :
    G.Colorable 3 := by
  obtain ⟨u, v, -, h⟩ := exists_isTree_deleteEdges hG he
  exact colorable_three_of_deleteEdges h.isAcyclic

/-- A connected graph with as many edges as points that contains a cycle of even order can be
coloured by `2` colours: the endpoints of an edge of the cycle are joined, when the edge is deleted,
by a path of odd length, so that they have different colours in the rest, which is a tree. -/
theorem colorable_two_of_even [Finite V] (hG : G.Connected) (he : G.edgeSet.ncard = Nat.card V)
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) (hj : Even c.length) : G.Colorable 2 := by
  cases c with
  | nil => exact absurd hc.not_nil (by simp)
  | @cons _ w _ h p =>
    have hp := (Walk.cons_isCycle_iff p h).1 hc
    have hT := isTree_deleteEdges hG he hc (e := s(v, w)) (by simp)
    have hT2 : (G.deleteEdges {s(v, w)}).Colorable (Fintype.card Bool) := hT.colorable_two
    let C : (G.deleteEdges {s(v, w)}).Coloring Bool := hT2.toColoring (by simp)
    let q : (G.deleteEdges {s(v, w)}).Walk w v := p.toDeleteEdge _ hp.2
    have hq : ¬ Even q.length := by
      rw [show q.length = p.length by simp [q, Walk.toDeleteEdge]]
      rw [Walk.length_cons] at hj
      exact fun h => by
        have := Nat.not_even_iff_odd.2 (Even.add_one h)
        exact this hj
    have hne : C v ≠ C w := by
      intro h
      exact hq ((C.even_length_iff_congr q).2 (by rw [h]))
    have hC : ∀ {a b : V}, G.Adj a b → C a ≠ C b := by
      intro a b hab
      by_cases h1 : s(a, b) = s(v, w)
      · rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact hne.symm
      · exact C.valid (by rw [deleteEdges_adj]; exact ⟨hab, h1⟩)
    simpa using (Coloring.mk C hC : G.Coloring Bool).colorable

/-- Three points of an acyclic graph are not joined by three paths of which any two have at most the
common endpoint in common. -/
theorem no_triangle_of_paths (h : G.IsAcyclic) {x y z : V} {p : G.Walk x y} {q : G.Walk y z}
    {r : G.Walk x z} (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (hpq : ∀ w ∈ p.support, w ∈ q.support → w = y) (hy : y ∉ r.support) : False := by
  have h1 : (p.append q).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hp, hq.tail, fun w hw hw' => ?_⟩
    have h2 := hpq w hw (List.mem_of_mem_tail hw')
    subst h2
    have h3 := hq.support_nodup
    rw [← Walk.cons_tail_support] at h3
    exact (List.nodup_cons.1 h3).1 hw'
  have h2 := (h.subsingleton_path x z).elim ⟨p.append q, h1⟩ ⟨r, hr⟩
  have h3 : p.append q = r := congrArg Subtype.val h2
  refine hy (h3 ▸ ?_)
  rw [Walk.mem_support_append_iff]
  exact Or.inl p.end_mem_support

/-- A graph that becomes acyclic when one edge is deleted contains no topological complete graph of
order `4`: the edge belongs to at most one of the six paths, and three of the four points are joined
by paths that do not use it. -/
theorem not_containsTopologicalComplete_of_deleteEdges {e : Sym2 V}
    (h : (G.deleteEdges {e}).IsAcyclic) : ¬ G.ContainsTopologicalComplete 4 := by
  rintro ⟨φ, p, hp, h1, h2⟩
  -- at most one of the paths uses the edge
  have key : ∀ i j i' j' : Fin 4, i < j → i' < j' → e ∈ (p i j).edges → e ∈ (p i' j').edges →
      i = i' ∧ j = j' := by
    intro i j i' j' hij hij' he he'
    by_contra hne
    have hne' : (i, j) ≠ (i', j') := fun h => hne (Prod.ext_iff.1 h)
    induction e with
    | _ u v =>
      have huv : u ≠ v := ((p i j).adj_of_mem_edges he).ne
      have hu := (p i j).fst_mem_support_of_mem_edges he
      have hv := (p i j).snd_mem_support_of_mem_edges he
      have hu' := (p i' j').fst_mem_support_of_mem_edges he'
      have hv' := (p i' j').snd_mem_support_of_mem_edges he'
      obtain ⟨l, rfl⟩ := h2 i j i' j' hij hij' hne' u hu hu'
      obtain ⟨m, rfl⟩ := h2 i j i' j' hij hij' hne' v hv hv'
      have hlm : l ≠ m := fun h => huv (congrArg φ h)
      have a1 := h1 i j l hij hu
      have a2 := h1 i j m hij hv
      have a3 := h1 i' j' l hij' hu'
      have a4 := h1 i' j' m hij' hv'
      simp only [Fin.ext_iff, Fin.lt_def, ne_eq] at *
      omega
  -- three points joined by paths that do not use the edge
  have tri : ∀ x y z : Fin 4, x < y → y < z → e ∉ (p x y).edges → e ∉ (p y z).edges →
      e ∉ (p x z).edges → False := by
    intro x y z hxy hyz a b c
    refine no_triangle_of_paths h (p := (p x y).toDeleteEdge e a) (q := (p y z).toDeleteEdge e b)
      (r := (p x z).toDeleteEdge e c) ?_ ?_ ?_ ?_ ?_
    · exact (hp x y hxy).transfer _
    · exact (hp y z hyz).transfer _
    · exact (hp x z (hxy.trans hyz)).transfer _
    · intro w hw hw'
      simp only [Walk.toDeleteEdge, Walk.toDeleteEdges, Walk.support_transfer] at hw hw'
      obtain ⟨l, rfl⟩ := h2 x y y z hxy hyz (fun h => hxy.ne (congrArg Prod.fst h)) w hw hw'
      have a1 := h1 x y l hxy hw
      have a2 := h1 y z l hyz hw'
      congr 1
      simp only [Fin.ext_iff, Fin.lt_def] at *
      omega
    · intro hw
      simp only [Walk.toDeleteEdge, Walk.toDeleteEdges, Walk.support_transfer] at hw
      rcases h1 x z y (hxy.trans hyz) hw with h | h
      · exact hxy.ne h.symm
      · exact hyz.ne h
  by_cases a : e ∈ (p 0 1).edges ∨ e ∈ (p 0 2).edges ∨ e ∈ (p 0 3).edges
  · refine tri 1 2 3 (by decide) (by decide) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;>
      rcases a with a | a | a <;>
      exact absurd (key _ _ _ _ (by decide) (by decide) a h) (by decide)
  · push Not at a
    by_cases b : e ∈ (p 1 2).edges
    · refine tri 0 1 3 (by decide) (by decide) a.1 (fun h => ?_) a.2.2
      exact absurd (key _ _ _ _ (by decide) (by decide) b h) (by decide)
    · exact tri 0 1 2 (by decide) (by decide) a.1 b a.2.1

/-- A topological complete graph lies in one component. -/
theorem exists_component_containsTopologicalComplete {k : ℕ} (hk : 0 < k)
    (h : G.ContainsTopologicalComplete k) :
    ∃ C : G.ConnectedComponent, (G.induce C.supp).ContainsTopologicalComplete k := by
  obtain ⟨φ, p, hp, h1, h2⟩ := h
  set C := G.connectedComponentMk (φ ⟨0, hk⟩) with hC
  have hsupp : ∀ i j, ∀ v ∈ (p i j).support, v ∈ C.supp := fun i j v hv => by
    rw [ConnectedComponent.mem_supp_iff, hC, ConnectedComponent.eq]
    exact ((p i j).reachable_of_mem_support hv (p i j).start_mem_support).trans
      (p ⟨0, hk⟩ i).reachable.symm
  have hφ : ∀ i, φ i ∈ C.supp := fun i => hsupp i i _ (p i i).start_mem_support
  refine ⟨C, ⟨fun i => ⟨φ i, hφ i⟩, fun i j hij => φ.injective (congrArg Subtype.val hij)⟩,
    fun i j => (p i j).induce C.supp (hsupp i j), fun i j hij => ?_, fun i j l hij hl => ?_,
    fun i j i' j' hij hij' hne v hv hv' => ?_⟩
  · refine Walk.IsPath.of_map (f := (Embedding.induce C.supp).toHom) ?_
    rw [Walk.map_induce]
    exact hp i j hij
  · have h3 : φ l ∈ (((p i j).induce C.supp (hsupp i j)).map
        (Embedding.induce C.supp).toHom).support := by
      rw [Walk.support_map]
      exact List.mem_map_of_mem hl
    rw [Walk.map_induce] at h3
    exact h1 i j l hij h3
  · obtain ⟨l, hl⟩ := h2 i j i' j' hij hij' hne v (by simpa using hv) (by simpa using hv')
    exact ⟨l, Subtype.ext hl⟩

/-- A graph of which every component is a tree or has as many edges as points contains no
topological complete graph of order `4`. -/
theorem not_containsTopologicalComplete_of_components [Finite V]
    (h : ∀ C : G.ConnectedComponent, (G.induce C.supp).IsTree ∨
      (G.induce C.supp).edgeSet.ncard = C.supp.ncard) : ¬ G.ContainsTopologicalComplete 4 := by
  intro h4
  obtain ⟨C, hC⟩ := exists_component_containsTopologicalComplete four_pos h4
  rcases h C with h1 | h1
  · obtain ⟨v, hv⟩ := C.nonempty_supp
    exact not_containsTopologicalComplete_of_deleteEdges (e := s(⟨v, hv⟩, ⟨v, hv⟩))
      (h1.isAcyclic.anti (deleteEdges_le _)) hC
  · obtain ⟨u, v, -, h2⟩ := exists_isTree_deleteEdges C.connected_toSimpleGraph
      (h1.trans (Nat.card_coe_set_eq _).symm)
    exact not_containsTopologicalComplete_of_deleteEdges h2.isAcyclic hC

end Erdos1960.Remarks
