module

public import Erdos1960.Section1.Theorem1

/-! # Section 1: the corollaries of Theorem 1

Trees, connected graphs with one cycle, cycles, complete graphs and saturated even graphs are
balanced, which gives the threshold functions of their presence. -/

@[expose] public section

namespace Erdos1960

open Section1

open Finset

variable {k : ℕ}

/-- A subgraph has as many edges as the graph on its own points. -/
theorem Section1.ncard_edgeSet_subgraph_coe {V : Type*} {G : SimpleGraph V} (S : G.Subgraph) :
    S.coe.edgeSet.ncard = S.edgeSet.ncard := by
  rw [← S.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective)]

/-- The balancedness as an inequality between products of numbers of points and of edges. -/
theorem isBalanced_iff_mul_le {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} :
    IsBalanced G ↔ ∀ H : G.Subgraph, H.verts.Nonempty →
      H.edgeSet.ncard * Nat.card V ≤ H.verts.ncard * G.edgeSet.ncard := by
  refine forall₂_congr fun H hH => ?_
  have h1 : (0 : ℝ) < H.verts.ncard := by exact_mod_cast (Set.ncard_pos (Set.toFinite _)).2 hH
  have h2 : (0 : ℝ) < Nat.card V := by exact_mod_cast Nat.card_pos
  rw [div_le_div_iff₀ h1 h2, ← Nat.cast_le (α := ℝ)]
  push_cast
  constructor <;> intro h <;> linarith

/-- Balancedness is preserved by isomorphisms. -/
theorem IsBalanced.of_iso {V W : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    {G' : SimpleGraph W} (hG : IsBalanced G) (φ : G ≃g G') : IsBalanced G' := by
  have : Finite W := Finite.of_equiv V φ.toEquiv
  have : Nonempty W := φ.toEquiv.nonempty_congr.1 inferInstance
  refine isBalanced_iff_mul_le.2 fun H _ => ?_
  have h1 : H.coe.IsContained G := H.coe_isContained.trans ⟨φ.symm.toCopy⟩
  have h2 := hG.edges_mul_le h1
  rwa [ncard_edgeSet_subgraph_coe, Nat.card_coe_set_eq, Nat.card_congr φ.toEquiv,
    ← Nat.card_coe_set_eq G.edgeSet, Nat.card_congr φ.mapEdgeSet, Nat.card_coe_set_eq] at h2

/-- **Section 1** (`s1:balanced-tree`). Trees are balanced. -/
theorem isBalanced_of_isTree {H : SimpleGraph (Fin k)} (h : H.IsTree) : IsBalanced H := by
  have := h.connected.nonempty
  refine isBalanced_iff_mul_le.2 fun S hS => ?_
  have := hS.to_subtype
  have h1 := (h.isAcyclic.subgraph S).ncard_edgeSet_add_one_le_card
  rw [ncard_edgeSet_subgraph_coe, Nat.card_coe_set_eq] at h1
  have h2 := h.ncard_edgeSet_add_one
  have h3 : S.verts.ncard ≤ Nat.card (Fin k) := by
    rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _)
  nlinarith

/-- **Section 1** (`s1:balanced-unicyclic`). Connected graphs with as many edges as points are
balanced. -/
theorem isBalanced_of_connected {H : SimpleGraph (Fin k)} (h : H.Connected)
    (he : H.edgeSet.ncard = k) : IsBalanced H := by
  have := h.nonempty
  refine isBalanced_iff_mul_le.2 fun S hS => ?_
  obtain ⟨T, hT, hTt⟩ := h.exists_isTree_le
  -- the edges of `S` in a spanning tree `T` form a graph without cycles on the points of `S`
  let S' : T.Subgraph :=
    { verts := S.verts
      Adj := fun u v => S.Adj u v ∧ T.Adj u v
      adj_sub := fun h => h.2
      edge_vert := fun h => S.edge_vert h.1
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩ }
  have : Nonempty S'.verts := hS.to_subtype
  have h1 := (hTt.isAcyclic.subgraph S').ncard_edgeSet_add_one_le_card
  rw [ncard_edgeSet_subgraph_coe, Nat.card_coe_set_eq] at h1
  have h2 : S'.edgeSet = S.edgeSet ∩ T.edgeSet := Set.ext fun e => e.ind fun _ _ => Iff.rfl
  rw [h2] at h1
  -- only one edge of the graph is not in `T`
  have h3 := hTt.ncard_edgeSet_add_one
  have h4 := Set.ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono hT) (Set.toFinite _)
  have h5 : (S.edgeSet \ T.edgeSet).ncard ≤ (H.edgeSet \ T.edgeSet).ncard :=
    Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left S.edgeSet_subset) (Set.toFinite _)
  have h6 := Set.ncard_inter_add_ncard_sdiff_eq_ncard S.edgeSet T.edgeSet (Set.toFinite _)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h3 ⊢
  rw [he] at h4 ⊢
  have h7 : S.verts.ncard = S'.verts.ncard := rfl
  exact Nat.mul_le_mul_right k (by omega)

/-- A cycle of order `k ≥ 3` has `k` edges. -/
theorem Section1.ncard_edgeSet_cycleGraph (hk : 3 ≤ k) :
    (SimpleGraph.cycleGraph k).edgeSet.ncard = k := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  have h := (SimpleGraph.cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset]
  omega

/-- Cycles are connected. -/
theorem Section1.connected_cycleGraph (hk : 3 ≤ k) : (SimpleGraph.cycleGraph k).Connected := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact SimpleGraph.connected_cycleGraph_add_one

/-- **Section 1** (`s1:balanced-cycle`). Cycles are balanced. -/
theorem isBalanced_cycleGraph (hk : 3 ≤ k) : IsBalanced (SimpleGraph.cycleGraph k) :=
  isBalanced_of_connected (connected_cycleGraph hk) (ncard_edgeSet_cycleGraph hk)

/-- A complete graph of order `k` has `binom(k, 2)` edges. -/
theorem Section1.ncard_edgeSet_top (k : ℕ) :
    (⊤ : SimpleGraph (Fin k)).edgeSet.ncard = k.choose 2 := by
  classical
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- **Section 1** (`s1:balanced-complete`). Complete graphs are balanced. -/
theorem isBalanced_top (k : ℕ) : IsBalanced (⊤ : SimpleGraph (Fin k)) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact fun S hS => hS.some.elim0
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine isBalanced_iff_mul_le.2 fun S hS => ?_
  have h1 : S.edgeSet.ncard ≤ S.verts.ncard.choose 2 := by
    rw [← ncard_edgeSet_subgraph_coe, Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset,
      Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact SimpleGraph.card_edgeFinset_le_card_choose_two
  have h2 : S.verts.ncard ≤ k := by
    have := Set.ncard_le_ncard (Set.subset_univ S.verts)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, ncard_edgeSet_top]
  have h3 : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := fun m => by
    rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)]
  have h4 : 2 * (S.verts.ncard.choose 2 * k) ≤ 2 * (S.verts.ncard * k.choose 2) := by
    calc 2 * (S.verts.ncard.choose 2 * k) = S.verts.ncard * (S.verts.ncard - 1) * k := by
          rw [← h3]; ring
      _ ≤ S.verts.ncard * (k - 1) * k := by gcongr
      _ = S.verts.ncard * (k * (k - 1)) := by ring
      _ = _ := by rw [← h3]; ring
  exact (Nat.mul_le_mul_right k h1).trans (by omega)

/-- A saturated even graph of type `(a, b)` has `a b` edges. -/
theorem Section1.ncard_edgeSet_completeBipartiteGraph (a b : ℕ) :
    (completeBipartiteGraph (Fin a) (Fin b)).edgeSet.ncard = a * b := by
  rw [Set.ncard, SimpleGraph.encard_edgeSet_completeBipartiteGraph]
  simp

/-- Saturated even graphs of type `(a, b)`, `a, b ≥ 1`, are connected. -/
theorem Section1.connected_completeBipartiteGraph {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (completeBipartiteGraph (Fin a) (Fin b)).Connected := by
  have hadj : ∀ i j, (completeBipartiteGraph (Fin a) (Fin b)).Adj (.inl i) (.inr j) := by simp
  let i₀ : Fin a := ⟨0, ha⟩
  let j₀ : Fin b := ⟨0, hb⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨.inl i₀, ?_⟩
  rintro (i | j)
  · exact (hadj i₀ j₀).reachable.trans (hadj i j₀).symm.reachable
  · exact (hadj i₀ j).reachable

/-- **Section 1** (`s1:balanced-even`). Saturated even graphs are balanced. -/
theorem isBalanced_completeBipartiteGraph (a b : ℕ) :
    IsBalanced (completeBipartiteGraph (Fin a) (Fin b)) := by
  classical
  cases isEmpty_or_nonempty (Fin a ⊕ Fin b) with
  | inl h => exact fun S hS => (h.elim hS.some)
  | inr h =>
  refine isBalanced_iff_mul_le.2 fun S _ => ?_
  let A : Finset (Fin a) := {i | .inl i ∈ S.verts}
  let B : Finset (Fin b) := {j | .inr j ∈ S.verts}
  have h1 : S.verts.ncard = #A + #B := by
    rw [← card_disjSum, ← Set.ncard_coe_finset]
    congr 1
    ext (i | j) <;> simp [A, B]
  have h2 : S.edgeSet.ncard ≤ #A * #B := by
    rw [← card_product]
    refine le_trans (le_trans (Set.ncard_le_ncard (t := ((A ×ˢ B).image
      fun x => s(Sum.inl x.1, Sum.inr x.2) : Finset (Sym2 (Fin a ⊕ Fin b)))) ?_ (Set.toFinite _))
      (Set.ncard_coe_finset _).le) card_image_le
    intro e
    refine e.ind fun u v huv => ?_
    have huv : S.Adj u v := huv
    have h3 := S.adj_sub huv
    have h4 := S.edge_vert huv
    have h5 := S.edge_vert huv.symm
    rcases u with i | j <;> rcases v with i' | j'
    · simp at h3
    · simp only [coe_image, Set.mem_image, mem_coe, mem_product]
      exact ⟨(i, j'), ⟨by simpa [A] using h4, by simpa [B] using h5⟩, rfl⟩
    · simp only [coe_image, Set.mem_image, mem_coe, mem_product]
      exact ⟨(i', j), ⟨by simpa [A] using h5, by simpa [B] using h4⟩, Sym2.eq_swap⟩
    · simp at h3
  have hA : #A ≤ a := by simpa using card_le_univ A
  have hB : #B ≤ b := by simpa using card_le_univ B
  rw [h1, ncard_edgeSet_completeBipartiteGraph, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  calc S.edgeSet.ncard * (a + b) ≤ #A * #B * (a + b) := Nat.mul_le_mul_right _ h2
    _ = #A * (a * #B) + #B * (#A * b) := by ring
    _ ≤ #A * (a * b) + #B * (a * b) := by gcongr
    _ = _ := by ring

/-! ### The classes of the corollaries -/

/-- The class of the trees of order `k`. -/
theorem isBalancedClass_isTree (hk : 1 ≤ k) :
    IsBalancedClass (k - 1) {T : SimpleGraph (Fin k) | T.IsTree} where
  nonempty := ⟨SimpleGraph.pathGraph k, SimpleGraph.isTree_pathGraph.2 (by omega)⟩
  connected := fun _ h => h.connected
  balanced := fun _ h => isBalanced_of_isTree h
  edges := fun T h => by
    have h1 := SimpleGraph.IsTree.ncard_edgeSet_add_one h
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    omega

/-- The class of the connected graphs with `k` points and `k` edges. -/
theorem isBalancedClass_unicyclic (hk : 3 ≤ k) :
    IsBalancedClass k {H : SimpleGraph (Fin k) | H.Connected ∧ H.edgeSet.ncard = k} where
  nonempty := ⟨SimpleGraph.cycleGraph k, connected_cycleGraph hk, ncard_edgeSet_cycleGraph hk⟩
  connected := fun _ h => h.1
  balanced := fun _ h => isBalanced_of_connected h.1 h.2
  edges := fun _ h => h.2

/-- The class that consists of one connected balanced graph. -/
theorem isBalancedClass_singleton {l : ℕ} {H : SimpleGraph (Fin k)} (hc : H.Connected)
    (hb : IsBalanced H) (hl : H.edgeSet.ncard = l) : IsBalancedClass l {H} where
  nonempty := ⟨H, rfl⟩
  connected := by rintro _ rfl; exact hc
  balanced := by rintro _ rfl; exact hb
  edges := by rintro _ rfl; exact hl

/-- The class that consists of one graph. -/
theorem containsSome_singleton (H : SimpleGraph (Fin k)) (n : ℕ) (G : SimpleGraph (Fin n)) :
    ContainsSome {H} n G ↔ H.IsContained G := by
  simp [ContainsSome]

/-- The saturated even graph of type `(a, b)` on the points `1, …, a + b`. -/
def Section1.evenGraph (a b : ℕ) : SimpleGraph (Fin (a + b)) :=
  (completeBipartiteGraph (Fin a) (Fin b)).map finSumFinEquiv.toEmbedding

/-- The two forms of the saturated even graph of type `(a, b)` are isomorphic. -/
def Section1.evenGraphIso (a b : ℕ) : completeBipartiteGraph (Fin a) (Fin b) ≃g evenGraph a b :=
  SimpleGraph.Iso.map finSumFinEquiv _

/-- The class of the saturated even graph of type `(a, b)`. -/
theorem isBalancedClass_even {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsBalancedClass (a * b) {evenGraph a b} := by
  have : Nonempty (Fin a ⊕ Fin b) := ⟨.inl ⟨0, ha⟩⟩
  refine isBalancedClass_singleton ((evenGraphIso a b).connected_iff.1
    (connected_completeBipartiteGraph ha hb))
    ((isBalanced_completeBipartiteGraph a b).of_iso (evenGraphIso a b)) ?_
  rw [← ncard_edgeSet_completeBipartiteGraph a b, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (evenGraphIso a b).mapEdgeSet).symm

/-- The presence of a saturated even subgraph of type `(a, b)`. -/
theorem containsSome_even (a b n : ℕ) (G : SimpleGraph (Fin n)) :
    ContainsSome {evenGraph a b} n G ↔
      (completeBipartiteGraph (Fin a) (Fin b)).IsContained G := by
  rw [containsSome_singleton]
  exact ⟨fun h => SimpleGraph.IsContained.trans ⟨(evenGraphIso a b).toCopy⟩ h,
    fun h => SimpleGraph.IsContained.trans ⟨(evenGraphIso a b).symm.toCopy⟩ h⟩

/-- `2 - k/(k - 1) = (k - 2)/(k - 1)`. -/
theorem Section1.exponent_tree (hk : 2 ≤ k) :
    2 - (k : ℝ) / (k - 1 : ℕ) = (k - 2 : ℝ) / (k - 1) := by
  have h : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  field_simp
  ring

/-- `2 - k / binom(k, 2) = 2 (1 - 1/(k - 1))`. -/
theorem Section1.exponent_complete (hk : 2 ≤ k) :
    2 - (k : ℝ) / (k.choose 2 : ℕ) = 2 * (1 - 1 / (k - 1 : ℝ)) := by
  have h0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h : (k : ℝ) - 1 ≠ 0 := by linarith
  have h' : (k : ℝ) ≠ 0 := by linarith
  rw [Nat.cast_choose_two]
  field_simp

/-- The class of the complete graph of order `k`. -/
theorem isBalancedClass_top (hk : 1 ≤ k) :
    IsBalancedClass (k.choose 2) {(⊤ : SimpleGraph (Fin k))} := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact isBalancedClass_singleton SimpleGraph.connected_top (isBalanced_top k) (ncard_edgeSet_top k)

/-- **Corollary 1** (`cor:1`). The threshold function for the property that the random graph
contains a tree of order `k ≥ 3` is `n^{(k-2)/(k-1)}`. -/
theorem corollary1 (hk : 3 ≤ k) :
    IsThreshold (fun n G => ∃ T : SimpleGraph (Fin k), T.IsTree ∧ T.IsContained G)
      fun n => (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1)) := by
  have h := theorem1_isThreshold hk (isBalancedClass_isTree (by omega))
  rwa [exponent_tree (by omega)] at h

/-- **Corollary 2** (`cor:2`). The threshold function for the property that the random graph
contains a connected subgraph with `k ≥ 3` points and `k` edges is `n`. -/
theorem corollary2 (hk : 3 ≤ k) :
    IsThreshold (fun n G => ∃ H : SimpleGraph (Fin k), (H.Connected ∧ H.edgeSet.ncard = k) ∧
      H.IsContained G) fun n => (n : ℝ) := by
  have h := theorem1_isThreshold hk (isBalancedClass_unicyclic hk)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [div_self hk0, show (2 : ℝ) - 1 = 1 by norm_num] at h
  simp only [Real.rpow_one] at h
  exact h

/-- **Corollary 3** (`cor:3`). The threshold function for the property that the random graph
contains a cycle of order `k ≥ 3` is `n`. -/
theorem corollary3 (hk : 3 ≤ k) :
    IsThreshold (fun n G => (SimpleGraph.cycleGraph k).IsContained G) fun n => (n : ℝ) := by
  have h := theorem1_isThreshold hk (isBalancedClass_singleton (connected_cycleGraph hk)
    (isBalanced_cycleGraph hk) (ncard_edgeSet_cycleGraph hk))
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [div_self hk0, show (2 : ℝ) - 1 = 1 by norm_num] at h
  simp only [Real.rpow_one] at h
  rwa [show ContainsSome {SimpleGraph.cycleGraph k} = fun n G =>
    (SimpleGraph.cycleGraph k).IsContained G from
      funext fun _ => funext fun G => propext (containsSome_singleton _ _ G)] at h

/-- **Corollary 4** (`cor:4`). The threshold function for the property that the random graph
contains a complete subgraph of order `k ≥ 3` is `n^{2(1 - 1/(k-1))}`. -/
theorem corollary4 (hk : 3 ≤ k) :
    IsThreshold (fun n G => (⊤ : SimpleGraph (Fin k)).IsContained G)
      fun n => (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ))) := by
  have h := theorem1_isThreshold hk (isBalancedClass_top (by omega))
  rwa [exponent_complete (by omega), show ContainsSome {(⊤ : SimpleGraph (Fin k))} = fun n G =>
    (⊤ : SimpleGraph (Fin k)).IsContained G from
      funext fun _ => funext fun G => propext (containsSome_singleton _ _ G)] at h

/-- **Corollary 5** (`cor:5`). The threshold function for the property that the random graph
contains a saturated even subgraph of type `(a, b)`, `a` and `b` not both `1`, is
`n^{2 - (a+b)/ab}`. For `a = b = 1` the function is constant. -/
theorem corollary5 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 3 ≤ a + b) :
    IsThreshold (fun n G => (completeBipartiteGraph (Fin a) (Fin b)).IsContained G)
      fun n => (n : ℝ) ^ (2 - (a + b : ℝ) / (a * b)) := by
  have h := theorem1_isThreshold hab (isBalancedClass_even ha hb)
  rw [show ContainsSome {evenGraph a b} = fun n G =>
    (completeBipartiteGraph (Fin a) (Fin b)).IsContained G from
      funext fun _ => funext fun G => propext (containsSome_even a b _ G)] at h
  push_cast at h
  exact h

end Erdos1960
