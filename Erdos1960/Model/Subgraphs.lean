module

public import Erdos1960.Model.Count
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Finite.Prod
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Subgraphs of the complete graph

The subgraphs of the complete graph on `n` points of a given type, counted by the choice of their
points and of a graph of this type on `k` labelled points; and the components of a graph as isolated
subgraphs of the complete graph. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N k : ℕ}

/-! ### Counting by labelled graphs -/

/-- The subgraph of the complete graph on `Fin n` with the points `A` and the edges that the graph
`H` has on them. -/
def ofLabelled {A : Finset (Fin n)} (e : Fin k ≃ A) (H : SimpleGraph (Fin k)) :
    (⊤ : SimpleGraph (Fin n)).Subgraph where
  verts := A
  Adj u v := ∃ (hu : u ∈ A) (hv : v ∈ A), H.Adj (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩)
  adj_sub := by
    rintro u v ⟨hu, hv, h⟩
    rw [SimpleGraph.top_adj]
    rintro rfl
    exact h.ne rfl
  edge_vert := fun ⟨hu, _⟩ => hu
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩

/-- The graph `H` is isomorphic with the subgraph made from it. -/
def ofLabelledIso {A : Finset (Fin n)} (e : Fin k ≃ A) (H : SimpleGraph (Fin k)) :
    H ≃g (ofLabelled e H).coe where
  toEquiv := e
  map_rel_iff' := by
    intro i j
    have h : (ofLabelled e H).coe.Adj (e i) (e j) ↔ H.Adj (e.symm (e i)) (e.symm (e j)) :=
      ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨(e i).2, (e j).2, h⟩⟩
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    exact h

/-- **Counting by labelled graphs.** The number of the subgraphs of the complete graph on `n` points
that have `k` points, all in the set `B`, and a property `P` that is preserved by isomorphisms is
`binom(b, k)` times the number of the graphs on `k` labelled points with this property, where `b` is
the number of the points of `B`. -/
theorem ncard_subgraphs_within (P : ∀ {V : Type}, SimpleGraph V → Prop)
    (hP : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, (G ≃g H) → P G → P H)
    (B : Finset (Fin n)) (k : ℕ) :
    {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
      S.verts ⊆ B ∧ S.verts.ncard = k ∧ P S.coe}.ncard =
      (#B).choose k * {H : SimpleGraph (Fin k) | P H}.ncard := by
  classical
  let e : ∀ A : {A : Finset (Fin n) // A ∈ B.powersetCard k}, Fin k ≃ A.1 := fun A =>
    (Fintype.equivFinOfCardEq (by simp [(mem_powersetCard.1 A.2).2])).symm
  let f : {A : Finset (Fin n) // A ∈ B.powersetCard k} × {H : SimpleGraph (Fin k) // P H} →
      (⊤ : SimpleGraph (Fin n)).Subgraph := fun p => ofLabelled (e p.1) p.2.1
  have hf : Function.Injective f := by
    rintro ⟨A, H⟩ ⟨A', H'⟩ h
    have h1 : A = A' := by
      have : (A.1 : Set (Fin n)) = A'.1 := congrArg SimpleGraph.Subgraph.verts h
      exact Subtype.ext (by exact_mod_cast this)
    subst h1
    refine Prod.ext rfl (Subtype.ext ?_)
    ext i j
    have := congrArg (fun S : (⊤ : SimpleGraph (Fin n)).Subgraph => S.Adj (e A i) (e A j)) h
    simpa [f, ofLabelled] using this
  have hr : Set.range f =
      {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
        S.verts ⊆ B ∧ S.verts.ncard = k ∧ P S.coe} := by
    ext S
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨A, H⟩, rfl⟩
      have hA := mem_powersetCard.1 A.2
      exact ⟨by simpa [f, ofLabelled] using hA.1, by simp [f, ofLabelled, hA.2],
        hP (ofLabelledIso (e A) H.1) H.2⟩
    · rintro ⟨hB, hc, hS⟩
      let A : {A : Finset (Fin n) // A ∈ B.powersetCard k} :=
        ⟨S.verts.toFinset, mem_powersetCard.2
          ⟨fun v hv => hB (Set.mem_toFinset.1 hv), by rw [← hc, Set.ncard_eq_toFinset_card']⟩⟩
      have hA : ∀ {v}, v ∈ A.1 ↔ v ∈ S.verts := by simp [A]
      let g : Fin k ≃ S.verts := (e A).trans (Equiv.subtypeEquivRight fun v => hA)
      let H : SimpleGraph (Fin k) := S.coe.comap g
      refine ⟨⟨A, ⟨H, hP (SimpleGraph.Iso.comap g S.coe).symm hS⟩⟩, ?_⟩
      refine SimpleGraph.Subgraph.ext (by simp [f, ofLabelled, A]) ?_
      funext u v
      refine propext ⟨?_, fun h => ?_⟩
      · rintro ⟨hu, hv, h⟩
        simpa [H, g] using h
      · refine ⟨hA.2 (S.edge_vert h), hA.2 (S.edge_vert h.symm), ?_⟩
        simpa [H, g] using h
  rw [← hr, ← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_prod]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_powersetCard]

/-- The number of the subgraphs of the complete graph on `n` points that have `k` points and a
property `P` that is preserved by isomorphisms. -/
theorem ncard_subgraphs (P : ∀ {V : Type}, SimpleGraph V → Prop)
    (hP : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, (G ≃g H) → P G → P H) (n k : ℕ) :
    {S : (⊤ : SimpleGraph (Fin n)).Subgraph | S.verts.ncard = k ∧ P S.coe}.ncard =
      n.choose k * {H : SimpleGraph (Fin k) | P H}.ncard := by
  simpa using ncard_subgraphs_within P hP (univ : Finset (Fin n)) k

/-- **Counting tuples by labelled graphs.** The number of the `r`-tuples of subgraphs of the
complete graph without common points, the `i`-th one with `κ i` points, all in `B`, and with the
property `P i`. -/
theorem ncard_disjoint_tuples (P : ℕ → ∀ {V : Type}, SimpleGraph V → Prop)
    (hP : ∀ i {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, (G ≃g H) → P i G → P i H)
    {r : ℕ} (κ : Fin r → ℕ) (B : Finset (Fin n)) :
    {S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph |
      (∀ i, (S i).verts ⊆ B ∧ (S i).verts.ncard = κ i ∧ P (κ i) (S i).coe) ∧
        Pairwise fun i j => Disjoint (S i).verts (S j).verts}.ncard * ∏ i, (κ i).factorial =
      (#B).descFactorial (∑ i, κ i) *
        ∏ i, {H : SimpleGraph (Fin (κ i)) | P (κ i) H}.ncard := by
  classical
  induction r generalizing B with
  | zero =>
    have : {S : Fin 0 → (⊤ : SimpleGraph (Fin n)).Subgraph |
      (∀ i, (S i).verts ⊆ B ∧ (S i).verts.ncard = κ i ∧ P (κ i) (S i).coe) ∧
        Pairwise fun i j => Disjoint (S i).verts (S j).verts} = Set.univ :=
      Set.eq_univ_of_forall fun S => ⟨fun i => i.elim0, fun i => i.elim0⟩
    rw [this]; simp [Set.ncard_univ]
  | succ r ih =>
    -- the first subgraph, and then the others among the remaining points
    let A : Finset (⊤ : SimpleGraph (Fin n)).Subgraph :=
      Set.toFinset {S | S.verts ⊆ B ∧ S.verts.ncard = κ 0 ∧ P (κ 0) S.coe}
    let R : (⊤ : SimpleGraph (Fin n)).Subgraph →
        Finset (Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph) := fun S₀ =>
      Set.toFinset {S | (∀ i, (S i).verts ⊆ (B \ S₀.verts.toFinset : Finset (Fin n)) ∧
        (S i).verts.ncard = κ i.succ ∧ P (κ i.succ) (S i).coe) ∧
        Pairwise fun i j => Disjoint (S i).verts (S j).verts}
    have hcard : {S : Fin (r + 1) → (⊤ : SimpleGraph (Fin n)).Subgraph |
        (∀ i, (S i).verts ⊆ B ∧ (S i).verts.ncard = κ i ∧ P (κ i) (S i).coe) ∧
          Pairwise fun i j => Disjoint (S i).verts (S j).verts}.ncard = ∑ S₀ ∈ A, #(R S₀) := by
      rw [← card_sigma, Set.ncard_eq_toFinset_card']
      refine card_nbij' (fun S => ⟨S 0, fun i => S i.succ⟩) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Set.coe_toFinset, Set.mem_ofPred_eq] at hS
        simp only [mem_coe, mem_sigma, A, R, Set.mem_toFinset, Set.mem_ofPred_eq]
        refine ⟨hS.1 0, fun i => ⟨fun v hv => ?_, (hS.1 i.succ).2⟩,
          fun i j hij => hS.2 fun h => hij (Fin.succ_injective _ h)⟩
        simp only [coe_sdiff, Set.coe_toFinset]
        exact ⟨(hS.1 i.succ).1 hv, fun h =>
          Set.disjoint_left.1 (hS.2 (Fin.succ_ne_zero i)) hv h⟩
      · rintro ⟨S₀, S⟩ hS
        simp only [mem_coe, mem_sigma, A, R, Set.mem_toFinset, Set.mem_ofPred_eq, coe_sdiff,
          Set.coe_toFinset] at hS
        obtain ⟨h0, h1, h2⟩ := hS
        simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
        have hd : ∀ i, Disjoint S₀.verts (S i).verts := fun i =>
          Set.disjoint_right.2 fun v hv => ((h1 i).1 hv).2
        refine ⟨fun i => ?_, fun i j hij => ?_⟩
        · refine Fin.cases ?_ (fun i => ?_) i
          · exact h0
          · simpa using ⟨fun v hv => ((h1 i).1 hv).1, (h1 i).2⟩
        · induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => exact absurd rfl hij
            | succ j => simpa using hd j
          | succ i =>
            induction j using Fin.cases with
            | zero => simpa using (hd i).symm
            | succ j => simpa using h2 fun h => hij (congrArg _ h)
      · intro S _
        exact Fin.cons_self_tail S
      · rintro ⟨S₀, S⟩ _
        simp
    have hR : ∀ S₀ ∈ A, #(R S₀) * ∏ i : Fin r, (κ i.succ).factorial =
        (#B - κ 0).descFactorial (∑ i : Fin r, κ i.succ) *
          ∏ i : Fin r, {H : SimpleGraph (Fin (κ i.succ)) | P (κ i.succ) H}.ncard := by
      intro S₀ hS₀
      simp only [A, Set.mem_toFinset, Set.mem_ofPred_eq] at hS₀
      have := ih (fun i => κ i.succ) (B \ S₀.verts.toFinset)
      rw [Set.ncard_eq_toFinset_card'] at this
      rw [this, card_sdiff_of_subset fun v hv => hS₀.1 (Set.mem_toFinset.1 hv),
        ← Set.ncard_eq_toFinset_card', hS₀.2.1]
    have hA : #A * (κ 0).factorial = (#B).descFactorial (κ 0) *
        {H : SimpleGraph (Fin (κ 0)) | P (κ 0) H}.ncard := by
      have := ncard_subgraphs_within (P (κ 0)) (hP (κ 0)) B (κ 0)
      rw [Set.ncard_eq_toFinset_card'] at this
      rw [this, Nat.descFactorial_eq_factorial_mul_choose]
      ring
    have hd : (#B).descFactorial (κ 0) * (#B - κ 0).descFactorial (∑ i : Fin r, κ i.succ) =
        (#B).descFactorial (∑ i, κ i) := by
      rw [Fin.sum_univ_succ, mul_comm]
      have := Nat.descFactorial_mul_descFactorial (n := #B)
        (Nat.le_add_right (κ 0) (∑ i : Fin r, κ i.succ))
      rwa [Nat.add_sub_cancel_left] at this
    rw [hcard, Fin.prod_univ_succ, sum_mul]
    calc ∑ S₀ ∈ A, #(R S₀) * ((κ 0).factorial * ∏ i : Fin r, (κ i.succ).factorial)
        = ∑ S₀ ∈ A, (κ 0).factorial * ((#B - κ 0).descFactorial (∑ i : Fin r, κ i.succ) *
          ∏ i : Fin r, {H : SimpleGraph (Fin (κ i.succ)) | P (κ i.succ) H}.ncard) :=
          sum_congr rfl fun S₀ hS₀ => by rw [← hR S₀ hS₀]; ring
      _ = #A * (κ 0).factorial * ((#B - κ 0).descFactorial (∑ i : Fin r, κ i.succ) *
          ∏ i : Fin r, {H : SimpleGraph (Fin (κ i.succ)) | P (κ i.succ) H}.ncard) := by
          rw [sum_const, smul_eq_mul]; ring
      _ = _ := by rw [hA, ← hd, Fin.prod_univ_succ]; ring

/-! ### Components as isolated subgraphs -/

/-- The component `C` of `G` as a subgraph of the complete graph. -/
def compSubgraph {V : Type*} {G : SimpleGraph V} (C : G.ConnectedComponent) :
    (⊤ : SimpleGraph V).Subgraph where
  verts := C.supp
  Adj u v := u ∈ C.supp ∧ G.Adj u v
  adj_sub h := h.2.ne
  edge_vert h := h.1
  symm := ⟨fun _ _ h => ⟨C.mem_supp_of_adj_mem_supp h.1 h.2, h.2.symm⟩⟩

theorem compSubgraph_injective {V : Type*} {G : SimpleGraph V} :
    Function.Injective (compSubgraph : G.ConnectedComponent → _) := fun _ _ h =>
  SimpleGraph.ConnectedComponent.supp_injective (congrArg SimpleGraph.Subgraph.verts h)

/-- The subgraph of the component `C` is the graph that `G` induces on its points. -/
theorem compSubgraph_coe {V : Type*} {G : SimpleGraph V} (C : G.ConnectedComponent) :
    (compSubgraph C).coe = G.induce C.supp := by
  ext u v
  exact ⟨fun h => h.2, fun h => ⟨u.2, h⟩⟩

/-- An edge of the complete graph belongs to an isolated subgraph if one of its endpoints is a
point of the subgraph and `G` contains it. -/
theorem IsIsolated.adj_iff {S : (⊤ : SimpleGraph (Fin n)).Subgraph} {G : SimpleGraph (Fin n)}
    (h : IsIsolated S G) {u v : Fin n} (hu : u ∈ S.verts) : G.Adj u v ↔ S.Adj u v := by
  have := h s(u, v) ⟨u, hu, by simp⟩
  simpa using this

theorem isIsolated_compSubgraph {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent) :
    IsIsolated (compSubgraph C) G := by
  rintro ⟨u, v⟩ ⟨w, hw, hwe⟩
  change G.Adj u v ↔ (u ∈ C.supp ∧ G.Adj u v)
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  rcases Sym2.mem_iff.1 hwe with rfl | rfl
  · exact hw
  · exact C.mem_supp_of_adj_mem_supp hw h.symm

/-- A connected isolated subgraph is the component of each of its points. -/
theorem IsIsolated.eq_compSubgraph {S : (⊤ : SimpleGraph (Fin n)).Subgraph}
    {G : SimpleGraph (Fin n)} (h : IsIsolated S G) (hS : S.coe.Connected) {v : Fin n}
    (hv : v ∈ S.verts) : S = compSubgraph (G.connectedComponentMk v) := by
  have hverts : S.verts = (G.connectedComponentMk v).supp := by
    ext w
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro hw
      let φ : S.coe →g G := ⟨Subtype.val, fun {a b} hab => (h.adj_iff a.2).2 hab⟩
      exact (hS.preconnected ⟨w, hw⟩ ⟨v, hv⟩).map φ
    · rintro ⟨p⟩
      have : ∀ {a b : Fin n}, G.Walk a b → b ∈ S.verts → a ∈ S.verts := by
        intro a b p
        induction p with
        | nil => exact id
        | cons hab _ ih => exact fun hb => S.edge_vert ((h.adj_iff (ih hb)).1 hab.symm).symm
      exact this p hv
  refine SimpleGraph.Subgraph.ext hverts ?_
  funext a b
  refine propext ⟨fun hab => ⟨hverts ▸ S.edge_vert hab, (h.adj_iff (S.edge_vert hab)).2 hab⟩, ?_⟩
  rintro ⟨ha, hab⟩
  exact (h.adj_iff (hverts ▸ ha)).1 hab

/-- The components of `G` with a property are the connected isolated subgraphs with this
property. -/
theorem ncard_components (P : (⊤ : SimpleGraph (Fin n)).Subgraph → Prop)
    (G : SimpleGraph (Fin n)) :
    {C : G.ConnectedComponent | P (compSubgraph C)}.ncard =
      {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
        (S.coe.Connected ∧ P S) ∧ IsIsolated S G}.ncard := by
  rw [← Set.ncard_image_of_injective _ compSubgraph_injective]
  congr 1
  ext S
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨C, hC, rfl⟩
    refine ⟨⟨?_, hC⟩, isIsolated_compSubgraph C⟩
    rw [compSubgraph_coe]
    exact C.connected_toSimpleGraph
  · rintro ⟨⟨hS, hP⟩, hi⟩
    obtain ⟨⟨v, hv⟩⟩ := hS.nonempty
    have := hi.eq_compSubgraph hS hv
    exact ⟨G.connectedComponentMk v, this ▸ hP, this.symm⟩

/-- Two different connected subgraphs with a common point are not both isolated. -/
theorem IsIsolated.eq_of_not_disjoint {S₁ S₂ : (⊤ : SimpleGraph (Fin n)).Subgraph}
    {G : SimpleGraph (Fin n)} (h₁ : IsIsolated S₁ G) (h₂ : IsIsolated S₂ G)
    (hc₁ : S₁.coe.Connected) (hc₂ : S₂.coe.Connected) (h : ¬ Disjoint S₁.verts S₂.verts) :
    S₁ = S₂ := by
  obtain ⟨v, hv₁, hv₂⟩ := Set.not_disjoint_iff.1 h
  rw [h₁.eq_compSubgraph hc₁ hv₁, h₂.eq_compSubgraph hc₂ hv₂]

end Erdos1960
