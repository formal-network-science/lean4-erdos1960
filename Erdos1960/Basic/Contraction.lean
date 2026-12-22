module

public import Erdos1960.Basic.GraphModel
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card

/-! # Contraction of an edge, and graphs with many edges

* `SimpleGraph.IsModel.of_map`: when the points of the connected fibres of a map are identified, a
  model of `K` in the new graph gives a model of `K` in the old one.
* `SimpleGraph.ncard_edgeSet_le_map_contract`: the contraction of an edge `xy` loses this edge and
  one edge for every common neighbour of `x` and `y`.
* `SimpleGraph.exists_isModel_three`: a graph with `n ≥ 1` points and at least `n` edges contains
  three disjoint connected sets of points, any two of them joined by an edge.
* `SimpleGraph.exists_isModel_four`: a graph with `n ≥ 2` points and at least `2n - 2` edges
  contains four such sets.
-/

@[expose] public section

namespace SimpleGraph

variable {V W ι : Type*}

/-- When the points of the connected fibres of a map are identified, a connected set of points of
the new graph has a connected preimage in the old one. -/
theorem connected_induce_preimage {G : SimpleGraph V} {f : V → W}
    (hf : ∀ w, (G.induce (f ⁻¹' {w})).Connected) {T : Set W}
    (hT : ((G.map f).induce T).Connected) : (G.induce (f ⁻¹' T)).Connected := by
  -- Two points of the same fibre are joined in it.
  have hfib : ∀ (u v : V) (hu : f u ∈ T) (hv : f v ∈ T), f u = f v →
      (G.induce (f ⁻¹' T)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v hu hv huv
    have hsub : f ⁻¹' {f v} ⊆ f ⁻¹' T := fun z hz => by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
      exact Set.mem_preimage.2 (hz ▸ hv)
    exact ((hf (f v)).preconnected ⟨u, huv⟩ ⟨v, rfl⟩).map (G.induceHomOfLE hsub).toHom
  have hwalk : ∀ {a b : T}, ((G.map f).induce T).Walk a b → ∀ (u v : V) (hu : f u = a)
      (hv : f v = b), (G.induce (f ⁻¹' T)).Reachable ⟨u, Set.mem_preimage.2 (hu ▸ a.2)⟩
        ⟨v, Set.mem_preimage.2 (hv ▸ b.2)⟩ := by
    intro a b w
    induction w with
    | nil => exact fun u v hu hv => hfib u v _ _ (hu.trans hv.symm)
    | @cons a a' b h w ih =>
      intro u v hu hv
      obtain ⟨-, u', v', hadj, hu', hv'⟩ := h
      have hu'T : f u' ∈ T := hu' ▸ a.2
      have hv'T : f v' ∈ T := hv' ▸ a'.2
      have hstep : (G.induce (f ⁻¹' T)).Adj ⟨u', hu'T⟩ ⟨v', hv'T⟩ := hadj
      exact ((hfib u u' _ hu'T (hu.trans hu'.symm)).trans hstep.reachable).trans (ih v' v hv' hv)
  obtain ⟨t⟩ := hT.nonempty
  obtain ⟨u, hu⟩ := (hf t).nonempty
  have : Nonempty (f ⁻¹' T) := ⟨⟨u, by
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hu; exact Set.mem_preimage.2 (hu ▸ t.2)⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨w⟩ := hT.preconnected ⟨f a, a.2⟩ ⟨f b, b.2⟩
  exact hwalk w a b rfl rfl

/-- When the points of the connected fibres of a map are identified, a model of `K` in the new graph
gives a model of `K` in the old one. -/
theorem IsModel.of_map {K : SimpleGraph ι} {G : SimpleGraph V} {f : V → W}
    (hf : ∀ w, (G.induce (f ⁻¹' {w})).Connected) {S : ι → Set W} (h : K.IsModel (G.map f) S) :
    K.IsModel G fun i => f ⁻¹' S i where
  connected i := connected_induce_preimage hf (h.connected i)
  disjoint i j hij := (h.disjoint i j hij).preimage f
  adj i j hij := by
    obtain ⟨a, ha, b, hb, -, u, v, huv, rfl, rfl⟩ := h.adj i j hij
    exact ⟨u, ha, v, hb, huv⟩

/-- The image of a model under an injective homomorphism. -/
theorem IsModel.image {K : SimpleGraph ι} {G : SimpleGraph V} {H : SimpleGraph W} {S : ι → Set V}
    (h : K.IsModel G S) (f : G →g H) (hf : Function.Injective f) :
    K.IsModel H fun i => f '' S i where
  connected i := by
    let g : G.induce (S i) →g H.induce (f '' S i) :=
      ⟨fun v => ⟨f v, Set.mem_image_of_mem f v.2⟩, fun hadj => f.map_adj hadj⟩
    refine (h.connected i).map g ?_
    rintro ⟨_, v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  disjoint i j hij := (Set.disjoint_image_iff hf).2 (h.disjoint i j hij)
  adj i j hij := by
    obtain ⟨a, ha, b, hb, hab⟩ := h.adj i j hij
    exact ⟨f a, Set.mem_image_of_mem f ha, f b, Set.mem_image_of_mem f hb, f.map_adj hab⟩

open Classical in
/-- The map that identifies the point `y` with the point `x`. -/
noncomputable def contractMap (x y : V) (hxy : x ≠ y) (v : V) : {v // v ≠ y} :=
  if hv : v = y then ⟨x, hxy⟩ else ⟨v, hv⟩

theorem contractMap_self {x y : V} (hxy : x ≠ y) : contractMap x y hxy y = ⟨x, hxy⟩ := by
  simp [contractMap]

theorem contractMap_of_ne {x y v : V} (hxy : x ≠ y) (hv : v ≠ y) :
    contractMap x y hxy v = ⟨v, hv⟩ := by
  simp [contractMap, hv]

/-- The points that the contraction of an edge identifies are connected. -/
theorem connected_fibre_contractMap {G : SimpleGraph V} {x y : V} (h : G.Adj x y)
    (w : {v // v ≠ y}) : (G.induce (contractMap x y h.ne ⁻¹' {w})).Connected := by
  by_cases hw : w = ⟨x, h.ne⟩
  · have : contractMap x y h.ne ⁻¹' {w} = {x, y} := by
      ext v
      by_cases hv : v = y
      · simp [hv, contractMap_self, hw]
      · simp [contractMap_of_ne h.ne hv, hw, hv]
    rw [this]
    exact induce_pair_connected_of_adj h
  · have : contractMap x y h.ne ⁻¹' {w} = {(w : V)} := by
      ext v
      by_cases hv : v = y
      · simp only [hv, Set.mem_preimage, contractMap_self, Set.mem_singleton_iff]
        exact iff_of_false (fun h => hw h.symm) fun h => w.2 h.symm
      · simp [contractMap_of_ne h.ne hv, Subtype.ext_iff]
    rw [this]
    exact G.connected_induce_singleton _

/-- The contraction of the edge `xy` loses this edge and at most one edge for every common neighbour
of `x` and `y`. -/
theorem ncard_edgeSet_le_map_contract [Finite V] {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    G.edgeSet.ncard ≤ (G.map (contractMap x y h.ne)).edgeSet.ncard + 1 +
      (G.commonNeighbors x y).ncard := by
  classical
  set f := contractMap x y h.ne with hf
  have hval : ∀ v, (f v : V) = if v = y then x else v := fun v => by
    rw [hf]; unfold contractMap; split_ifs <;> rfl
  let R : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ e ≠ s(x, y) ∧
    ∀ z ∈ G.commonNeighbors x y, e ≠ s(y, z)}
  have hcov : G.edgeSet ⊆ R ∪ {s(x, y)} ∪ (fun z => s(y, z)) '' G.commonNeighbors x y := by
    intro e he
    by_cases h1 : e = s(x, y)
    · exact Or.inl (Or.inr h1)
    · by_cases h2 : ∃ z ∈ G.commonNeighbors x y, e = s(y, z)
      · obtain ⟨z, hz, rfl⟩ := h2
        exact Or.inr ⟨z, hz, rfl⟩
      · push Not at h2
        exact Or.inl (Or.inl ⟨he, h1, h2⟩)
  have hR : R.ncard ≤ (G.map f).edgeSet.ncard := by
    refine Set.ncard_le_ncard_of_injOn (Sym2.map f) ?_ ?_ (Set.toFinite _)
    · rintro e ⟨he, hne, hz⟩
      induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeSet] at he
      simp only [mem_commonNeighbors] at hz
      have hab := he.ne
      refine ⟨fun h' => ?_, a, b, he, rfl, rfl⟩
      replace h' : (f a : V) = f b := congrArg Subtype.val h'
      rw [hval, hval] at h'
      rw [ne_eq, Sym2.eq_iff] at hne
      split_ifs at h' <;> grind
    · rintro e ⟨he, hne, hz⟩ e' ⟨he', hne', hz'⟩ hee'
      induction e using Sym2.ind with | _ a b =>
      induction e' using Sym2.ind with | _ c d =>
      rw [mem_edgeSet] at he he'
      simp only [mem_commonNeighbors] at hz hz'
      simp only [Sym2.map_mk, Sym2.eq_iff, Subtype.ext_iff, hval] at hee'
      have := he.ne
      have := he'.ne
      have hs := he.symm
      have hs' := he'.symm
      simp only [ne_eq, Sym2.eq_iff] at hne hne' hz hz' ⊢
      split_ifs at hee' <;> grind
  calc G.edgeSet.ncard ≤ _ := Set.ncard_le_ncard hcov (Set.toFinite _)
    _ ≤ (R ∪ {s(x, y)}).ncard + _ := Set.ncard_union_le _ _
    _ ≤ (R.ncard + 1) + (G.commonNeighbors x y).ncard := by
      gcongr
      · exact (Set.ncard_union_le _ _).trans (by simp)
      · exact Set.ncard_image_le (Set.toFinite _)
    _ ≤ _ := by gcongr

/-- The number of points other than a given one. -/
theorem card_ne_eq [Finite V] {n : ℕ} (h : Nat.card V = n + 1) (y : V) :
    Nat.card {v // v ≠ y} = n := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at h ⊢
  rw [Fintype.card_subtype_compl, h, Fintype.card_subtype_eq, Nat.add_sub_cancel]

/-- A graph with `n ≥ 1` points and at least `n` edges contains three disjoint connected sets of
points, any two of them joined by an edge. An edge whose ends have no common neighbour is
contracted; if there is no such edge, the graph contains a triangle. -/
theorem exists_isModel_three : ∀ (n : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V),
    Nat.card V = n → 1 ≤ n → n ≤ G.edgeSet.ncard →
      ∃ S : Fin 3 → Set V, (⊤ : SimpleGraph (Fin 3)).IsModel G S := by
  intro n
  induction n with
  | zero => intro V _ G _ h; omega
  | succ n ih =>
    intro V _ G hV _ hG
    have : G.edgeSet.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    obtain ⟨e, he⟩ := this
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeSet] at he
    by_cases hz : ∃ z, z ∈ G.commonNeighbors x y
    · obtain ⟨z, hz⟩ := hz
      rw [mem_commonNeighbors] at hz
      refine ⟨fun i => {(![x, y, z] : Fin 3 → V) i}, fun i => G.connected_induce_singleton _,
        fun i j hij => ?_,
        fun i j hij => ⟨_, rfl, _, rfl, ?_⟩⟩
      · rw [Set.disjoint_singleton]
        have h1 := he.ne
        have h2 := hz.1.ne
        have h3 := hz.2.ne
        fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
      · have h1 := he.symm
        have h2 := hz.1.symm
        have h3 := hz.2.symm
        fin_cases i <;> fin_cases j <;> simp_all
    · have hc : (G.commonNeighbors x y).ncard = 0 := by
        rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
        exact fun z h => hz ⟨z, h⟩
      have h1 := ncard_edgeSet_le_map_contract he
      have h2 : Nat.card {v // v ≠ y} = n := card_ne_eq hV y
      have h3 : 1 ≤ n := by
        rw [← h2]
        have : Nonempty {v // v ≠ y} := ⟨⟨x, he.ne⟩⟩
        exact Nat.card_pos
      obtain ⟨S, hS⟩ := ih (G.map (contractMap x y he.ne)) h2 h3 (by omega)
      exact ⟨_, hS.of_map (connected_fibre_contractMap he)⟩

/-- A graph with `n ≥ 2` points and at least `2n - 2` edges contains four disjoint connected sets of
points, any two of them joined by an edge. An edge whose ends have at most one common neighbour is
contracted. If there is no such edge, every neighbour of a point `x` is adjacent to at least two
others, so that the neighbours of `x` contain three such sets, to which `{x}` is added. -/
theorem exists_isModel_four : ∀ (n : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V),
    Nat.card V = n → 2 ≤ n → 2 * n - 2 ≤ G.edgeSet.ncard →
      ∃ S : Fin 4 → Set V, (⊤ : SimpleGraph (Fin 4)).IsModel G S := by
  intro n
  induction n with
  | zero => intro V _ G _ h; omega
  | succ n ih =>
    intro V _ G hV hn hG
    classical
    have := Fintype.ofFinite V
    by_cases hc : ∃ x y, G.Adj x y ∧ (G.commonNeighbors x y).ncard ≤ 1
    · obtain ⟨x, y, h, hc⟩ := hc
      have h1 := ncard_edgeSet_le_map_contract h
      have h3 : 2 ≤ n := by
        by_contra hn'
        have hc2 := G.card_edgeFinset_le_card_choose_two
        rw [← Nat.card_eq_fintype_card, hV, show n + 1 = 2 by omega] at hc2
        rw [← coe_edgeFinset, Set.ncard_coe_finset] at hG
        simp at hc2
        omega
      obtain ⟨S, hS⟩ := ih (G.map (contractMap x y h.ne)) (card_ne_eq hV y) h3 (by omega)
      exact ⟨_, hS.of_map (connected_fibre_contractMap h)⟩
    · push Not at hc
      have : G.edgeSet.Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]; omega
      obtain ⟨e, he⟩ := this
      induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeSet] at he
      let H := G.induce (G.neighborSet x)
      have hdeg : ∀ v : G.neighborSet x, 2 ≤ H.degree v := by
        intro v
        refine le_trans (hc x v v.2 : 2 ≤ _) ?_
        rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans
          (Set.ncard_image_le (f := Subtype.val) (Set.toFinite (H.neighborSet v)))
        exact fun z hz => ⟨⟨z, hz.1⟩, hz.2, rfl⟩
      have hsum := H.sum_degrees_eq_twice_card_edges
      have hle : Fintype.card (G.neighborSet x) * 2 ≤ ∑ v, H.degree v := by
        rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        exact Finset.sum_le_sum fun v _ => hdeg v
      obtain ⟨S, hS⟩ := exists_isModel_three (Nat.card (G.neighborSet x)) H rfl
        (by have : Nonempty (G.neighborSet x) := ⟨⟨y, he⟩⟩; exact Nat.card_pos) (by
          rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
          omega)
      have hS' := hS.image (Embedding.induce (G.neighborSet x)).toHom Subtype.val_injective
      refine ⟨Fin.cons {x} fun i => Subtype.val '' S i, ?_, ?_, ?_⟩
      · exact Fin.cases (G.connected_induce_singleton x) fun i => hS'.connected i
      · have h0 : ∀ i, Disjoint {x} (Subtype.val '' S i) := by
          intro i
          rw [Set.disjoint_singleton_left]
          rintro ⟨v, -, hv⟩
          exact G.ne_of_adj v.2 hv.symm
        refine Fin.cases (Fin.cases (fun h => absurd rfl h) fun j _ => h0 j) fun i =>
          Fin.cases (fun _ => (h0 i).symm) fun j hij => hS'.disjoint i j fun h => hij (h ▸ rfl)
      · have h0 : ∀ i, ∃ b ∈ Subtype.val '' S i, G.Adj x b := by
          intro i
          obtain ⟨v⟩ := (hS.connected i).nonempty
          exact ⟨v, ⟨v, v.2, rfl⟩, v.1.2⟩
        refine Fin.cases (Fin.cases (fun h => absurd rfl h.ne) fun j _ => ?_) fun i =>
          Fin.cases (fun _ => ?_) fun j hij => hS'.adj i j ?_
        · obtain ⟨b, hb, hxb⟩ := h0 j
          exact ⟨x, rfl, b, hb, hxb⟩
        · obtain ⟨b, hb, hxb⟩ := h0 i
          exact ⟨b, hb, x, rfl, hxb.symm⟩
        · simpa using hij

end SimpleGraph
