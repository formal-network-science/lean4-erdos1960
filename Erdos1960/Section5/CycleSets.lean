module

public import Erdos1960.Model.CycleEdges
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Section 5: cycles with common edges

The cycles of order `k` on `n` points as sets of edges, and two facts on cycles with a common edge.
Of two different cycles with a common edge, one contains a path that joins two points of the other
one outside of it; and the union of some cycles, two of which have a common edge, has more edges
than points. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n k : ℕ}

/-! ### The cycles as sets of edges -/

open Classical in
/-- The cycles of order `k` on `n` points, as sets of edges. -/
noncomputable def cycleSets (n k : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  {Z | ∃ _ : NeZero k, 3 ≤ k ∧ ∃ f : Fin k → Fin n, Function.Injective f ∧ cycleEdges f = Z}

/-- A set of edges is a cycle of order `k` when it is the set of the edges of a cyclic sequence of
`k` different points. -/
theorem mem_cycleSets {Z : Finset (Sym2 (Fin n))} : Z ∈ cycleSets n k ↔
    ∃ _ : NeZero k, 3 ≤ k ∧ ∃ f : Fin k → Fin n, Function.Injective f ∧ cycleEdges f = Z := by
  simp [cycleSets]

/-- A cycle of order `k` has `k` edges. -/
theorem card_of_mem_cycleSets {Z : Finset (Sym2 (Fin n))} (hZ : Z ∈ cycleSets n k) : #Z = k := by
  obtain ⟨_, hk, f, hf, rfl⟩ := mem_cycleSets.1 hZ
  exact card_cycleEdges hk hf

/-- The edges of a cycle are pairs of different points. -/
theorem subset_pairs_of_mem_cycleSets {Z : Finset (Sym2 (Fin n))} (hZ : Z ∈ cycleSets n k) :
    Z ⊆ pairs n := by
  obtain ⟨_, hk, f, hf, rfl⟩ := mem_cycleSets.1 hZ
  exact cycleEdges_subset_pairs hk hf

/-- Two points of the cycle graph are adjacent when they are consecutive. -/
theorem cycleGraph_adj_iff [NeZero k] (hk : 3 ≤ k) {i j : Fin k} :
    (SimpleGraph.cycleGraph k).Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
  have h1 : ((1 : Fin k) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have key : ∀ a b : Fin k, (a - b).val = 1 ↔ a = b + 1 := fun a b => by
    rw [← h1, Fin.val_inj, sub_eq_iff_eq_add, add_comm]
  rw [SimpleGraph.cycleGraph_adj', key, key, or_comm]

/-- The edges of a subgraph that is a cycle of order `k`. -/
private theorem edgeSet_eq_cycleEdges [NeZero k] (hk : 3 ≤ k) {G : SimpleGraph (Fin n)}
    {H : G.Subgraph} (φ : SimpleGraph.cycleGraph k ≃g H.coe) :
    H.edgeSet = cycleEdges fun i => (φ i : Fin n) := by
  ext e
  rw [mem_coe, mem_cycleEdges]
  constructor
  · induction e with
    | _ u v =>
      intro h
      rw [SimpleGraph.Subgraph.mem_edgeSet] at h
      have h1 : H.coe.Adj ⟨u, H.edge_vert h⟩ ⟨v, H.edge_vert h.symm⟩ := h
      obtain ⟨i, hi⟩ := φ.surjective ⟨u, H.edge_vert h⟩
      obtain ⟨j, hj⟩ := φ.surjective ⟨v, H.edge_vert h.symm⟩
      rw [← hi, ← hj, φ.map_adj_iff, cycleGraph_adj_iff hk] at h1
      rcases h1 with rfl | rfl
      · exact ⟨i, by rw [hi, hj]⟩
      · exact ⟨j, by rw [hi, hj, Sym2.eq_swap]⟩
  · rintro ⟨i, rfl⟩
    exact φ.map_adj_iff.2 ((cycleGraph_adj_iff hk).2 (Or.inl rfl))

private theorem verts_eq_range {G : SimpleGraph (Fin n)}
    {H : G.Subgraph} (φ : SimpleGraph.cycleGraph k ≃g H.coe) :
    H.verts = Set.range fun i => (φ i : Fin n) := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, hi⟩ := φ.surjective ⟨v, hv⟩
    exact ⟨i, by simp [hi]⟩
  · rintro ⟨i, rfl⟩
    exact (φ i).2

/-- The points of a cyclic sequence are the endpoints of its edges. -/
theorem mem_range_iff_cycleEdges [NeZero k] {f : Fin k → Fin n} {v : Fin n} :
    v ∈ Set.range f ↔ ∃ e ∈ cycleEdges f, v ∈ e := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, edge_mem_cycleEdges f i, Sym2.mem_mk_left _ _⟩
  · rintro ⟨e, he, hv⟩
    obtain ⟨i, rfl⟩ := mem_cycleEdges.1 he
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

open Classical in
/-- `γ_k` is the number of the cycles of order `k` on `n` points whose edges belong to the graph. -/
theorem cycleCount_eq_card (hk : 3 ≤ k) (G : SimpleGraph (Fin n)) :
    cycleCount k G = #((cycleSets n k).filter fun Z : Finset (Sym2 (Fin n)) =>
      (Z : Set (Sym2 (Fin n))) ⊆ G.edgeSet) := by
  have : NeZero k := ⟨by omega⟩
  have hinj : Set.InjOn (fun H : G.Subgraph => H.edgeSet)
      {H | Nonempty (SimpleGraph.cycleGraph k ≃g H.coe)} := by
    rintro H ⟨φ⟩ H' ⟨φ'⟩ h
    have h : H.edgeSet = H'.edgeSet := h
    have hv : H.verts = H'.verts := by
      ext v
      rw [verts_eq_range φ, verts_eq_range φ', mem_range_iff_cycleEdges, mem_range_iff_cycleEdges]
      simp only [← mem_coe, ← edgeSet_eq_cycleEdges hk]
      rw [h]
    refine SimpleGraph.Subgraph.ext hv ?_
    funext u v
    rw [← SimpleGraph.Subgraph.mem_edgeSet, ← SimpleGraph.Subgraph.mem_edgeSet, h]
  rw [cycleCount, ← hinj.ncard_image, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ (Finset.coe_injective (α := Sym2 (Fin n)))]
  congr 1
  ext E
  simp only [Set.mem_image, Set.mem_ofPred_eq, coe_filter]
  constructor
  · rintro ⟨H, ⟨φ⟩, rfl⟩
    refine ⟨cycleEdges fun i => (φ i : Fin n),
      ⟨mem_cycleSets.2 ⟨inferInstance, hk, _, ?_, rfl⟩, ?_⟩,
      (edgeSet_eq_cycleEdges hk φ).symm⟩
    · exact Subtype.val_injective.comp φ.injective
    · rw [← edgeSet_eq_cycleEdges hk φ]
      exact H.edgeSet_subset
  · rintro ⟨Z, ⟨hZ, hZG⟩, rfl⟩
    obtain ⟨_, _, f, hf, rfl⟩ := mem_cycleSets.1 hZ
    let H : G.Subgraph :=
      { verts := Set.range f
        Adj := fun u v => s(u, v) ∈ cycleEdges f
        adj_sub := fun h => hZG h
        edge_vert := fun h => mem_range_iff_cycleEdges.2 ⟨_, h, Sym2.mem_mk_left _ _⟩
        symm := ⟨fun u v h => by rwa [Sym2.eq_swap]⟩ }
    let φ : SimpleGraph.cycleGraph k ≃g H.coe :=
      { toEquiv := Equiv.ofInjective f hf
        map_rel_iff' := by
          intro i j
          change s(f i, f j) ∈ cycleEdges f ↔ _
          rw [mem_cycleEdges, cycleGraph_adj_iff hk]
          constructor
          · rintro ⟨l, hl⟩
            rcases Sym2.eq_iff.1 hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (by rw [← hf h1, hf h2])
            · exact Or.inr (by rw [← hf h1, hf h2])
          · rintro (rfl | rfl)
            · exact ⟨i, rfl⟩
            · exact ⟨j, Sym2.eq_swap⟩ }
    refine ⟨H, ⟨φ⟩, ?_⟩
    ext e
    induction e with
    | _ u v => rfl

/-- A graph contains a cycle of order `k` when some closed walk of length `k` is a cycle. -/
theorem cycleCount_pos_iff (hk : 3 ≤ k) (G : SimpleGraph (Fin n)) :
    0 < cycleCount k G ↔ ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧ p.length = k := by
  classical
  have : NeZero k := ⟨by omega⟩
  rw [← SimpleGraph.cycleGraph_isContained_iff (by omega), cycleCount_eq_card hk, card_pos]
  constructor
  · rintro ⟨Z, hZ⟩
    obtain ⟨hZ, hZG⟩ := mem_filter.1 hZ
    obtain ⟨_, _, f, hf, rfl⟩ := mem_cycleSets.1 hZ
    refine ⟨⟨⟨f, fun {i j} hij => ?_⟩, hf⟩⟩
    rcases (cycleGraph_adj_iff hk).1 hij with rfl | rfl
    · exact hZG (mem_coe.2 (edge_mem_cycleEdges f i))
    · exact (hZG (mem_coe.2 (edge_mem_cycleEdges f j)) : G.Adj _ _).symm
  · rintro ⟨h⟩
    refine ⟨cycleEdges h, mem_filter.2 ⟨mem_cycleSets.2 ⟨inferInstance, hk, _, h.injective, rfl⟩,
      fun e he => ?_⟩⟩
    obtain ⟨i, rfl⟩ := mem_cycleEdges.1 (mem_coe.1 he)
    exact h.toHom.map_adj ((cycleGraph_adj_iff hk).2 (Or.inl rfl))

/-! ### The points of a set of edges -/

/-- The endpoints of the edges of `Z`. -/
def endpoints (Z : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  {v | ∃ e ∈ Z, v ∈ e}

/-- The endpoints of `Z` are the points that belong to one of its edges. -/
theorem mem_endpoints {Z : Finset (Sym2 (Fin n))} {v : Fin n} :
    v ∈ endpoints Z ↔ ∃ e ∈ Z, v ∈ e := by
  simp [endpoints]

/-- More edges have more endpoints. -/
theorem endpoints_mono {Z Z' : Finset (Sym2 (Fin n))} (h : Z ⊆ Z') :
    endpoints Z ⊆ endpoints Z' := fun _ hv => by
  obtain ⟨e, he, hv⟩ := mem_endpoints.1 hv
  exact mem_endpoints.2 ⟨e, h he, hv⟩

/-- The endpoints of the edges of a cycle are its points. -/
theorem endpoints_cycleEdges [NeZero k] (f : Fin k → Fin n) :
    endpoints (cycleEdges f) = univ.image f := by
  ext v
  rw [mem_endpoints, ← mem_range_iff_cycleEdges]
  simp

/-- A cycle of order `k` has `k` points. -/
theorem card_endpoints_of_mem_cycleSets {Z : Finset (Sym2 (Fin n))} (hZ : Z ∈ cycleSets n k) :
    #(endpoints Z) = k := by
  obtain ⟨_, _, f, hf, rfl⟩ := mem_cycleSets.1 hZ
  rw [endpoints_cycleEdges, card_image_of_injective _ hf, card_univ, Fintype.card_fin]

/-! ### Two cycles with a common edge -/

/-- If a property holds for some place of a cyclic sequence and not for all of them, it holds at
some place and not at the next one. -/
theorem exists_and_not_add_one [NeZero k] {P : Fin k → Prop} {a b : Fin k} (ha : P a)
    (hb : ¬ P b) : ∃ i, P i ∧ ¬ P (i + 1) := by
  by_contra h
  push Not at h
  have key : ∀ m : ℕ, P (a + Fin.ofNat k m) := by
    intro m
    induction m with
    | zero => simpa using ha
    | succ m ih =>
      have h1 := h _ ih
      have h2 : Fin.ofNat k m + 1 = Fin.ofNat k (m + 1) := by
        apply Fin.ext
        simp [Fin.val_add, Fin.ofNat]
      rwa [add_assoc, h2] at h1
  refine hb ?_
  have := key (b - a).val
  rwa [show Fin.ofNat k (b - a).val = b - a from Fin.ext (Nat.mod_eq_of_lt (b - a).isLt),
    add_sub_cancel] at this

/-- The edges of a path with the points `y 0, …, y l`. -/
def pathEdges {l : ℕ} (y : Fin (l + 1) → Fin n) : Finset (Sym2 (Fin n)) :=
  univ.image fun j : Fin l => s(y j.castSucc, y j.succ)

/-- An ear of length `l` of the set `Z` of edges: a sequence of `l` different pairs outside of `Z`,
each with a common point with the next one, that starts and ends in points of `Z`. -/
structure IsEar (Z : Finset (Sym2 (Fin n))) {l : ℕ} (y : Fin (l + 1) → Fin n) : Prop where
  /-- It starts in a point of `Z`. -/
  first : y 0 ∈ endpoints Z
  /-- It ends in a point of `Z`. -/
  last : y (Fin.last l) ∈ endpoints Z
  /-- Its pairs are pairs of different points. -/
  subset : pathEdges y ⊆ pairs n
  /-- Its pairs are not in `Z`. -/
  disjoint : Disjoint (pathEdges y) Z
  /-- Its pairs are different. -/
  card : #(pathEdges y) = l

/-- If a cycle of order at most `m` has a common edge with the set `Z`, and is not contained in it,
a part of the cycle is an ear of `Z`. -/
theorem exists_isEar {Z Z' : Finset (Sym2 (Fin n))} (hZ' : Z' ∈ cycleSets n k)
    (h : ¬ Disjoint Z' Z) (h' : ¬ Z' ⊆ Z) : ∃ l, 1 ≤ l ∧ l ≤ k ∧ ∃ y : Fin (l + 1) → Fin n,
      IsEar Z y ∧ pathEdges y ⊆ Z' := by
  classical
  have hZp := subset_pairs_of_mem_cycleSets hZ'
  obtain ⟨_, hk, g, hg, rfl⟩ := mem_cycleSets.1 hZ'
  obtain ⟨e, he, heZ⟩ := not_disjoint_iff.1 h
  obtain ⟨e', he', heZ'⟩ := not_subset.1 h'
  obtain ⟨a, rfl⟩ := mem_cycleEdges.1 he
  obtain ⟨b, rfl⟩ := mem_cycleEdges.1 he'
  obtain ⟨i, hi, hi'⟩ := exists_and_not_add_one (P := fun i => s(g i, g (i + 1)) ∈ Z) heZ heZ'
  have hcast : ∀ m : ℕ, Fin.ofNat k m + 1 = Fin.ofNat k (m + 1) := fun m => by
    apply Fin.ext
    simp [Fin.val_add, Fin.ofNat]
  let P : ℕ → Prop := fun m =>
    s(g (i + 1 + Fin.ofNat k m), g (i + 1 + Fin.ofNat k m + 1)) ∈ Z
  have hP : P (k - 1) := by
    have : i + 1 + Fin.ofNat k (k - 1) = i := by
      rw [add_assoc, add_comm 1, hcast, Nat.sub_add_cancel (by omega)]
      have : Fin.ofNat k k = 0 := Fin.ext (by simp [Fin.ofNat])
      rw [this, add_zero]
    simp only [P, this]
    exact hi
  have hex : ∃ m, P m := ⟨_, hP⟩
  set l := Nat.find hex with hl
  have hl0 : l ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← hl, h0] at this
    refine hi' ?_
    simpa [P] using this
  have hlk : l ≤ k - 1 := Nat.find_min' hex hP
  let y : Fin (l + 1) → Fin n := fun j => g (i + 1 + Fin.ofNat k j)
  have hedge : ∀ j : Fin l, s(y j.castSucc, y j.succ) =
      s(g (i + 1 + Fin.ofNat k j), g (i + 1 + Fin.ofNat k j + 1)) := fun j => by
    simp only [y, Fin.val_castSucc, Fin.val_succ]
    rw [← hcast, add_assoc (i + 1)]
  have hsub : pathEdges y ⊆ cycleEdges g := by
    intro e he
    obtain ⟨j, -, rfl⟩ := mem_image.1 he
    rw [hedge]
    exact edge_mem_cycleEdges g _
  refine ⟨l, by omega, by omega, y, ⟨?_, ?_, hsub.trans hZp, ?_, ?_⟩, hsub⟩
  · refine mem_endpoints.2 ⟨_, hi, ?_⟩
    simp [y]
  · refine mem_endpoints.2 ⟨_, Nat.find_spec hex, ?_⟩
    simp [y, ← hl]
  · rw [disjoint_left]
    intro e he
    obtain ⟨j, -, rfl⟩ := mem_image.1 he
    rw [hedge]
    exact Nat.find_min hex j.isLt
  · rw [pathEdges, card_image_of_injective, card_univ, Fintype.card_fin]
    intro j j' hjj
    simp only [hedge] at hjj
    have h1 := edge_injective hk hg hjj
    have h2 := add_left_cancel h1
    have h3 := congrArg Fin.val h2
    simp only [Fin.ofNat] at h3
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    exact Fin.ext h3

/-! ### More edges than points -/

/-- Every point of a cycle has two neighbours on it. -/
theorem exists_neighbours {Z : Finset (Sym2 (Fin n))} (hZ : Z ∈ cycleSets n k) {v : Fin n}
    (hv : v ∈ endpoints Z) : ∃ a b, a ≠ b ∧ s(v, a) ∈ Z ∧ s(v, b) ∈ Z := by
  obtain ⟨_, hk, f, hf, rfl⟩ := mem_cycleSets.1 hZ
  rw [endpoints_cycleEdges] at hv
  obtain ⟨i, -, rfl⟩ := mem_image.1 hv
  refine ⟨f (i + 1), f (i - 1), fun h => ?_, edge_mem_cycleEdges f i, ?_⟩
  · have h1 := edge_injective hk hf (a₁ := i) (a₂ := i - 1) (by
      simp only [sub_add_cancel]
      rw [← h, Sym2.eq_swap])
    have h2 : (1 : Fin k) = 0 := by
      have := congrArg (· - i) h1
      simpa [sub_right_comm] using this
    have h3 := congrArg Fin.val h2
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at h3
    simp at h3
  · have := edge_mem_cycleEdges f (i - 1)
    rwa [sub_add_cancel, Sym2.eq_swap] at this

open Classical in
/-- The union of some cycles, two of which are different and have a common edge, has more edges than
points. -/
theorem card_endpoints_lt {T : Finset (Finset (Sym2 (Fin n)))}
    (hT : ∀ Z ∈ T, ∃ k, Z ∈ cycleSets n k) {Z Z' : Finset (Sym2 (Fin n))} (hZ : Z ∈ T)
    (hZ' : Z' ∈ T) (hne : Z ≠ Z') (hd : ¬ Disjoint Z Z') :
    #(endpoints (T.biUnion id)) < #(T.biUnion id) := by
  set E := T.biUnion id with hE
  have hEp : E ⊆ pairs n := biUnion_subset.2 fun Z hZ => by
    obtain ⟨k, hk⟩ := hT Z hZ
    exact subset_pairs_of_mem_cycleSets hk
  have hsub : ∀ Z ∈ T, Z ⊆ E := fun Z hZ => subset_biUnion_of_mem id hZ
  let H : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
  have hadj : ∀ {u v}, s(u, v) ∈ E → H.Adj u v := fun {u v} h => by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨h, by simpa using mem_pairs.1 (hEp h)⟩
  have hHE : H.edgeFinset = E := by
    apply Finset.coe_injective
    rw [SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, Sym2.mem_diagSet, and_iff_left_iff_imp]
    exact fun he => mem_pairs.1 (hEp he)
  have hdeg2 : ∀ v ∈ endpoints E, 2 ≤ H.degree v := by
    intro v hv
    obtain ⟨e, he, hve⟩ := mem_endpoints.1 hv
    obtain ⟨Z, hZ, heZ⟩ := mem_biUnion.1 he
    obtain ⟨k, hk⟩ := hT Z hZ
    obtain ⟨a, b, hab, ha, hb⟩ := exists_neighbours hk (mem_endpoints.2 ⟨e, heZ, hve⟩)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_pair hab]
    refine card_le_card fun x hx => ?_
    rw [SimpleGraph.mem_neighborFinset]
    rcases mem_insert.1 hx with rfl | hx
    · exact hadj (hsub Z hZ ha)
    · rw [mem_singleton.1 hx]; exact hadj (hsub Z hZ hb)
  -- a point where the two cycles separate
  have key : ∀ {Z Z'}, Z ∈ T → Z' ∈ T → ¬ Disjoint Z' Z → ¬ Z' ⊆ Z →
      ∃ v ∈ endpoints E, 3 ≤ H.degree v := by
    intro Z Z' hZ hZ' hd hs
    obtain ⟨k, hk⟩ := hT Z hZ
    obtain ⟨k', hk'⟩ := hT Z' hZ'
    obtain ⟨_, _, g, hg, rfl⟩ := mem_cycleSets.1 hk'
    obtain ⟨e, he, heZ⟩ := not_disjoint_iff.1 hd
    obtain ⟨e', he', heZ'⟩ := not_subset.1 hs
    obtain ⟨a, rfl⟩ := mem_cycleEdges.1 he
    obtain ⟨b, rfl⟩ := mem_cycleEdges.1 he'
    obtain ⟨i, hi, hi'⟩ := exists_and_not_add_one (P := fun i => s(g i, g (i + 1)) ∈ Z) heZ heZ'
    have hv : g (i + 1) ∈ endpoints Z := mem_endpoints.2 ⟨_, hi, Sym2.mem_mk_right _ _⟩
    obtain ⟨a, b, hab, ha, hb⟩ := exists_neighbours hk hv
    refine ⟨g (i + 1), endpoints_mono (hsub Z hZ) hv, ?_⟩
    have hc : #({g (i + 1 + 1), a, b} : Finset (Fin n)) = 3 := by
      refine card_eq_three.2 ⟨_, _, _, ?_, ?_, hab, rfl⟩
      · rintro rfl; exact hi' ha
      · rintro rfl; exact hi' hb
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hc]
    refine card_le_card fun x hx => ?_
    rw [SimpleGraph.mem_neighborFinset]
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hadj (hsub _ hZ' (edge_mem_cycleEdges g (i + 1)))
    · exact hadj (hsub Z hZ ha)
    · exact hadj (hsub Z hZ hb)
  obtain ⟨v, hv, hv3⟩ : ∃ v ∈ endpoints E, 3 ≤ H.degree v := by
    by_cases hs : Z' ⊆ Z
    · refine key hZ' hZ hd fun hs' => hne (hs'.antisymm hs)
    · exact key hZ hZ' (fun h => hd h.symm) hs
  have hsum : ∑ v, H.degree v = 2 * #E := by
    rw [H.sum_degrees_eq_twice_card_edges]
    congr 2
    convert hHE
  have h1 : 2 * #(endpoints E) < ∑ v ∈ endpoints E, H.degree v := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_lt_sum hdeg2 ⟨v, hv, by omega⟩
  have h2 : ∑ v ∈ endpoints E, H.degree v ≤ ∑ v, H.degree v :=
    sum_le_sum_of_subset (subset_univ _)
  omega

end Erdos1960
