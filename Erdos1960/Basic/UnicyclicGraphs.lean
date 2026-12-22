module

public import Erdos1960.Basic.LabelledTrees
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp

/-! # Connected graphs with as many edges as points

A connected graph with as many edges as points has exactly one cycle. The number of these graphs on
`n` labelled points is found by counting in two ways the pairs of such a graph and an edge of its
cycle with an orientation: when the edge `ab` is removed, there remains a tree in which `a` and `b`
are at the distance `ℓ - 1`, where `ℓ` is the length of the cycle, and a cycle of length `ℓ` has
`2 ℓ` oriented edges. -/

@[expose] public section

namespace SimpleGraph

open Finset

variable {V : Type*} [Finite V]

/-- In a connected graph with as many edges as points, the edges of a cycle are the edges whose
removal leaves the graph connected. -/
theorem Connected.mem_edges_isCycle_iff {H : SimpleGraph V} (hH : H.Connected)
    (hcard : H.edgeSet.ncard = Nat.card V) {u : V} {c : H.Walk u u} (hc : c.IsCycle) (e : Sym2 V) :
    e ∈ c.edges ↔ e ∈ H.edgeSet ∧ (H.deleteEdges {e}).Connected := by
  constructor
  · intro he
    exact ⟨c.edges_subset_edgeSet he, hH.preconnected.connected_deleteEdges_of_not_isBridge
      fun hb => hb.notMem_edges_of_isCycle hc he⟩
  · rintro ⟨he, hconn⟩
    by_contra hce
    have htree : (H.deleteEdges {e}).IsTree := by
      refine isTree_iff_connected_and_card.2 ⟨hconn, ?_⟩
      rw [Nat.card_coe_set_eq, edgeSet_deleteEdges, ← hcard]
      exact Set.ncard_sdiff_singleton_add_one he (Set.toFinite _)
    have hc' := Walk.IsCycle.toDeleteEdges H ({e} : Set (Sym2 V)) hc
      (fun e' he' (h : e' = e) => hce (h ▸ he'))
    exact htree.isAcyclic _ hc'

variable [Fintype V] [DecidableEq V]

omit [Finite V] in
/-- A set of edges without loops has twice as many orientations as elements. -/
private theorem card_filter_mk_mem (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    #{p : V × V | s(p.1, p.2) ∈ E} = 2 * #E := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : V × V => s(p.1, p.2)) (t := E)
    fun p hp => by simpa using hp, Finset.sum_const_nat (m := 2), mul_comm]
  intro e he
  induction e with
  | h a b =>
  have hab : a ≠ b := by simpa using hE _ he
  have : ({p ∈ ({p : V × V | s(p.1, p.2) ∈ E} : Finset (V × V)) | s(p.1, p.2) = s(a, b)}) =
      {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, Sym2.eq_iff, mem_insert, mem_singleton,
      Prod.mk.injEq, and_iff_right_iff_imp]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact he
    · rwa [Sym2.eq_swap]
  rw [this, Finset.card_pair (by simp [hab])]

open Classical in
/-- The oriented edges whose removal leaves the graph connected. -/
private noncomputable def cyclePairs (H : SimpleGraph V) : Finset (V × V) :=
  {p | H.Adj p.1 p.2 ∧ (H.deleteEdges {s(p.1, p.2)}).Connected}

omit [Finite V] in
/-- A cycle of length `ℓ` has `2 ℓ` oriented edges `ab`, and `a` and `b` are at the distance `ℓ - 1`
when the edge is removed. -/
private theorem card_cyclePairs {H : SimpleGraph V} (hH : H.Connected)
    (hcard : H.edgeSet.ncard = Nat.card V) {p : V × V} (hp : p ∈ cyclePairs H) :
    #(cyclePairs H) = 2 * ((H.deleteEdges {s(p.1, p.2)}).dist p.1 p.2 + 1) := by
  obtain ⟨a, b⟩ := p
  simp only [cyclePairs, mem_filter, mem_univ, true_and] at hp ⊢
  obtain ⟨hab, hconn⟩ := hp
  obtain ⟨q, hq, hql⟩ := hconn.exists_path_of_dist a b
  have hle : H.deleteEdges {s(a, b)} ≤ H := deleteEdges_le _
  have hc : (Walk.cons hab.symm (q.mapLe hle)).IsCycle := by
    rw [Walk.cons_isCycle_iff, Walk.isPath_mapLe, Walk.edges_mapLe_eq_edges]
    refine ⟨hq, fun h => ?_⟩
    have := q.edges_subset_edgeSet h
    rw [edgeSet_deleteEdges, Sym2.eq_swap] at this
    exact this.2 rfl
  set c := Walk.cons hab.symm (q.mapLe hle) with hcdef
  have hcl : c.length = (H.deleteEdges {s(a, b)}).dist a b + 1 := by
    rw [hcdef, Walk.length_cons, Walk.length_mapLe, hql]
  have h1 : #c.edges.toFinset = c.length := by
    rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, Walk.length_edges]
  rw [← hcl, ← h1, ← card_filter_mk_mem]
  · congr 1
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]
    rw [hH.mem_edges_isCycle_iff hcard hc, mem_edgeSet]
  · intro e he
    exact H.not_isDiag_of_mem_edgeSet (c.edges_subset_edgeSet (List.mem_toFinset.1 he))

omit [Finite V] [DecidableEq V] in
/-- A connected graph with as many edges as points has a cycle. -/
private theorem cyclePairs_nonempty {H : SimpleGraph V} (hH : H.Connected)
    (hcard : H.edgeSet.ncard = Nat.card V) : (cyclePairs H).Nonempty := by
  have := hH.nonempty
  obtain ⟨u, c, hc⟩ := exists_isCycle_of_card_le hcard.ge
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil c.edges (fun h => hc.not_nil (by
    rw [← Walk.length_eq_zero_iff, ← Walk.length_edges, h, List.length_nil]))
  have := (hH.mem_edges_isCycle_iff hcard hc e).1 he
  induction e with
  | h a b => exact ⟨(a, b), by simpa [cyclePairs] using this⟩

open Classical in
omit [Finite V] in
/-- The connected graphs with as many edges as points, sorted by an oriented edge `ab` of the cycle:
such a graph is a tree in which `a` and `b` are not adjacent, together with the edge `ab`. Each
graph is counted with the weight `1 / (2 ℓ)`. -/
private theorem card_unicyclic_eq_sum :
    (#{H : SimpleGraph V | H.Connected ∧ H.edgeSet.ncard = Nat.card V} : ℝ) =
      ∑ p ∈ (univ : Finset V).offDiag, ∑ T : SimpleGraph V with T.IsTree ∧ 2 ≤ T.dist p.1 p.2,
        1 / (2 * ((T.dist p.1 p.2 : ℝ) + 1)) := by
  have h1 : ∀ H ∈ ({H : SimpleGraph V | H.Connected ∧ H.edgeSet.ncard = Nat.card V} :
      Finset (SimpleGraph V)), ∑ p ∈ cyclePairs H,
        1 / (2 * (((H.deleteEdges {s(p.1, p.2)}).dist p.1 p.2 : ℝ) + 1)) = 1 := by
    intro H hH
    simp only [mem_filter, mem_univ, true_and] at hH
    have h2 : ∀ p ∈ cyclePairs H,
        1 / (2 * (((H.deleteEdges {s(p.1, p.2)}).dist p.1 p.2 : ℝ) + 1)) =
          1 / (#(cyclePairs H) : ℝ) := fun p hp => by
      rw [card_cyclePairs hH.1 hH.2 hp]; push_cast; rfl
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel]
    exact Nat.cast_ne_zero.2 (cyclePairs_nonempty hH.1 hH.2).card_pos.ne'
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← Finset.sum_congr rfl h1,
    Finset.sum_comm' (t' := (univ : Finset V).offDiag)
      (s' := fun p => {H : SimpleGraph V | (H.Connected ∧ H.edgeSet.ncard = Nat.card V) ∧
        H.Adj p.1 p.2 ∧ (H.deleteEdges {s(p.1, p.2)}).Connected})]
  · refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
    have hab : a ≠ b := by simpa using hab
    refine Finset.sum_nbij' (fun H => H.deleteEdges {s(a, b)}) (fun T => T ⊔ edge a b)
      ?_ ?_ ?_ ?_ fun H _ => rfl
    · intro H hH
      simp only [mem_filter, mem_univ, true_and] at hH ⊢
      obtain ⟨⟨hH, hcard⟩, hadj, hconn⟩ := hH
      refine ⟨isTree_iff_connected_and_card.2 ⟨hconn, ?_⟩,
        hconn.one_lt_dist_of_ne_of_not_adj hab (by simp)⟩
      rw [Nat.card_coe_set_eq, edgeSet_deleteEdges, ← hcard]
      exact Set.ncard_sdiff_singleton_add_one hadj (Set.toFinite _)
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT ⊢
      obtain ⟨hT, hd⟩ := hT
      have hnadj : ¬ T.Adj a b := fun h => by
        rw [dist_eq_one_iff_adj.2 h] at hd; omega
      have hdel : (T ⊔ edge a b).deleteEdges {s(a, b)} = T := by
        ext x y
        simp only [deleteEdges_adj, sup_adj, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact h
          · exact absurd h.1 (by tauto)
        · intro h
          refine ⟨.inl h, ?_⟩
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [hnadj h, hnadj h.symm]
      refine ⟨⟨hT.connected.mono le_sup_left, ?_⟩, ?_, by rw [hdel]; exact hT.connected⟩
      · have he : (edge a b).edgeSet = {s(a, b)} := by
          rw [edgeSet_edge, sdiff_eq_left, Set.disjoint_singleton_left]
          simpa using hab
        rw [edgeSet_sup, he, Set.union_singleton,
          Set.ncard_insert_of_notMem (by simpa using hnadj) (Set.toFinite _)]
        exact hT.ncard_edgeSet_add_one
      · simp [edge_adj, hab]
    · intro H hH
      simp only [mem_filter, mem_univ, true_and] at hH
      ext x y
      simp only [deleteEdges_adj, sup_adj, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩)
        exacts [h.1, hH.2.1, hH.2.1.symm]
      · intro h
        by_cases h' : x = a ∧ y = b ∨ x = b ∧ y = a
        · exact .inr ⟨by tauto, h.ne⟩
        · exact .inl ⟨h, h'⟩
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      obtain ⟨hT, hd⟩ := hT
      have hnadj : ¬ T.Adj a b := fun h => by
        rw [dist_eq_one_iff_adj.2 h] at hd; omega
      ext x y
      simp only [deleteEdges_adj, sup_adj, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h.1 (by tauto)
      · intro h
        refine ⟨.inl h, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [hnadj h, hnadj h.symm]
  · intro H p
    simp only [mem_filter, mem_univ, true_and, cyclePairs, mem_offDiag]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.1.ne⟩, fun h => ⟨h.1.1, h.1.2⟩⟩

open Classical in
omit [Finite V] in
/-- The trees with `a` and `b` at a distance of at least `2`, sorted by the distance. -/
private theorem sum_isTree_dist {a b : V} (hab : a ≠ b) :
    ∑ T : SimpleGraph V with T.IsTree ∧ 2 ≤ T.dist a b, 1 / (2 * ((T.dist a b : ℝ) + 1)) =
      ∑ m ∈ range (Nat.card V - 2), (Nat.card V - 2).descFactorial (m + 1) *
        (Nat.card V : ℝ) ^ (Nat.card V - (m + 3)) / (2 * Nat.card V) := by
  have hn : (Nat.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.card_ne_zero.2 ⟨⟨a⟩, inferInstance⟩)
  rw [← Finset.sum_fiberwise_of_maps_to (t := range (Nat.card V - 2))
    (g := fun T : SimpleGraph V => T.dist a b - 2)]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h1 : ∀ T ∈ ({T ∈ ({T : SimpleGraph V | T.IsTree ∧ 2 ≤ T.dist a b} :
        Finset (SimpleGraph V)) | T.dist a b - 2 = m}),
        1 / (2 * ((T.dist a b : ℝ) + 1)) = 1 / (2 * ((m : ℝ) + 3)) := by
      intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      have : T.dist a b = m + 2 := by omega
      rw [this]; push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    have h2 : #({T ∈ ({T : SimpleGraph V | T.IsTree ∧ 2 ≤ T.dist a b} :
        Finset (SimpleGraph V)) | T.dist a b - 2 = m}) =
        {T : SimpleGraph V | T.IsTree ∧ T.dist a b = m + 1 + 1}.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext T
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h, h'⟩, h''⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨h, by omega⟩, by omega⟩
    have h3 : (({T : SimpleGraph V | T.IsTree ∧ T.dist a b = m + 1 + 1}.ncard : ℕ) : ℝ) *
        Nat.card V = (Nat.card V - 2).descFactorial (m + 1) *
          (((m : ℝ) + 3) * (Nat.card V : ℝ) ^ (Nat.card V - (m + 3))) := by
      have := ncard_isTree_dist_mul hab (m + 1)
      have h4 := congrArg (Nat.cast : ℕ → ℝ) this
      push_cast at h4
      rw [h4]
      ring
    have h5 : (m : ℝ) + 3 ≠ 0 := by positivity
    rw [h2, eq_div_iff (by positivity), mul_comm (2 : ℝ) (Nat.card V : ℝ)]
    calc _ = ((({T : SimpleGraph V | T.IsTree ∧ T.dist a b = m + 1 + 1}.ncard : ℕ) : ℝ) *
        Nat.card V) / (m + 3) := by field_simp
      _ = _ := by rw [h3]; field_simp
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    obtain ⟨q, hq, hql⟩ := hT.1.connected.exists_path_of_dist a b
    have := hq.length_lt_natCard
    simp only [mem_range]
    omega

/-- **The number of connected graphs with as many edges as points.** On `n ≥ 1` labelled points it
is `((n - 1)! / 2) ∑ n^j / j!`, where `j` runs from `0` to `n - 3`. -/
theorem ncard_connected_ncard_edgeSet_eq_card (V : Type*) [Finite V] [Nonempty V] :
    ({H : SimpleGraph V | H.Connected ∧ H.edgeSet.ncard = Nat.card V}.ncard : ℝ) =
      1 / 2 * (Nat.card V - 1).factorial *
        ∑ j ∈ range (Nat.card V - 2), (Nat.card V : ℝ) ^ j / j.factorial := by
  classical
  have := Fintype.ofFinite V
  have h1 : {H : SimpleGraph V | H.Connected ∧ H.edgeSet.ncard = Nat.card V}.ncard =
      #{H : SimpleGraph V | H.Connected ∧ H.edgeSet.ncard = Nat.card V} := by
    rw [← Set.ncard_coe_finset]; simp
  rw [h1, card_unicyclic_eq_sum, Finset.sum_congr rfl fun p hp =>
    sum_isTree_dist (by simpa using hp), Finset.sum_const, Finset.offDiag_card, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  have hn : 0 < Nat.card V := Nat.card_pos
  generalize Nat.card V = n at hn
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · simp [show n - 2 = 0 by omega]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [← Finset.sum_range_reflect (fun j => ((k + 3 : ℕ) : ℝ) ^ j / j.factorial), nsmul_eq_mul,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm : m ≤ k := by simp only [mem_range] at hm; omega
  have h4 : k + 3 - (m + 3) = k - m := by omega
  have h5 : k + 3 - 2 - 1 - m = k - m := by omega
  have h6 : k + 3 - 2 = k + 1 := by omega
  have h7 : k + 3 - 1 = k + 2 := by omega
  have h8 : (k + 3) * (k + 3) - (k + 3) = (k + 3) * (k + 2) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.le_mul_self _)]; ring
  have h9 : ((k - m).factorial : ℝ) * (k + 1).descFactorial (m + 1) = (k + 1).factorial := by
    have := Nat.factorial_mul_descFactorial (show m + 1 ≤ k + 1 by omega)
    rw [show k + 1 - (m + 1) = k - m by omega] at this
    exact_mod_cast this
  have h10 : ((k + 2).factorial : ℝ) = (k + 2) * (k + 1).factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h11 : ((k - m).factorial : ℝ) ≠ 0 := by positivity
  rw [h4, h5, h6, h7, h8, h10, ← h9]
  push_cast
  field_simp

end SimpleGraph
