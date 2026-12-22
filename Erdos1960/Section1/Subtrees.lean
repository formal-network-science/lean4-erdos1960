module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-! # Section 1: trees contained in a connected graph

A connected graph with at least `k` points contains a tree of order `k`: we remove points one after
another, without destroying the connectedness, and take a spanning tree of what remains. -/

@[expose] public section

namespace Erdos1960

namespace Section1
end Section1

open Section1

/-- A connected graph with at least `k ≥ 1` points contains a tree of order `k`. -/
theorem Section1.exists_isTree_isContained_of_connected {k : ℕ} (hk : 1 ≤ k) :
    ∀ (m : ℕ) {V : Type*} [Finite V] {G : SimpleGraph V}, G.Connected → Nat.card V = m → k ≤ m →
      ∃ T : SimpleGraph (Fin k), T.IsTree ∧ T.IsContained G := by
  intro m
  induction m with
  | zero => intro V _ G _ _ h; omega
  | succ m ih =>
    intro V _ G hG hV hkm
    rcases Nat.lt_or_ge m k with h | h
    · obtain rfl : k = m + 1 := by omega
      obtain ⟨T, hT, hTt⟩ := hG.exists_isTree_le
      let e : V ≃ Fin (m + 1) := Finite.equivFinOfCardEq hV
      let φ : T ≃g T.map e.toEmbedding := SimpleGraph.Iso.map e T
      exact ⟨T.map e.toEmbedding, φ.isTree_iff.1 hTt,
        (SimpleGraph.IsContained.trans ⟨φ.symm.toCopy⟩ ⟨SimpleGraph.Copy.ofLE _ _ hT⟩)⟩
    · have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 (by omega)
      obtain ⟨v, hv⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
      have hc : Nat.card ({v}ᶜ : Set V) = m := by
        have := Set.ncard_add_ncard_compl ({v} : Set V)
        rw [Set.ncard_singleton, hV] at this
        rw [Nat.card_coe_set_eq]; omega
      obtain ⟨T, hT, hTc⟩ := ih hv hc h
      exact ⟨T, hT, hTc.trans ⟨(SimpleGraph.Embedding.induce _).toCopy⟩⟩

/-- A graph with a component of at least `k ≥ 1` points contains a tree of order `k`. -/
theorem Section1.exists_isTree_isContained_of_component {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    {G : SimpleGraph V} (C : G.ConnectedComponent) (hC : k ≤ C.supp.ncard) :
    ∃ T : SimpleGraph (Fin k), T.IsTree ∧ T.IsContained G := by
  obtain ⟨T, hT, hTc⟩ := exists_isTree_isContained_of_connected hk C.supp.ncard
    C.connected_toSimpleGraph (Nat.card_coe_set_eq _) hC
  exact ⟨T, hT, hTc.trans ⟨(SimpleGraph.Embedding.induce _).toCopy⟩⟩

/-- A connected graph that is contained in `G` has at most as many points as some component of
`G`. -/
theorem Section1.exists_component_of_isContained {V W : Type*} [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (hH : H.Connected) (h : H.IsContained G) :
    ∃ C : G.ConnectedComponent, Nat.card W ≤ C.supp.ncard := by
  obtain ⟨f⟩ := h
  obtain ⟨w⟩ := hH.nonempty
  refine ⟨G.connectedComponentMk (f w), ?_⟩
  rw [← Set.ncard_univ, ← Set.ncard_image_of_injective _ f.injective]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨u, -, rfl⟩
  exact SimpleGraph.ConnectedComponent.eq.2 ((hH.preconnected u w).map f.toHom)

end Erdos1960
