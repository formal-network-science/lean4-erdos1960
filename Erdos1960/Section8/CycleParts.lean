module

public import Erdos1960.Section8.CyclePoints
public import Erdos1960.Section8.NewEdges

/-! # Section 8: the parts of a cycle with crossing diagonals

The parts of the cycle in a graph `G`: edges `u v`, with two branches at each endpoint, and families
of components. The new edges between components of the same family join many of them to a large
part. When other new edges lead from the branches to the large parts, and no further new edge joins
two points of the shortest paths, there is a cycle with crossing diagonals. -/

@[expose] public section

namespace Erdos1960

open Finset

/-- The parts of a cycle with `d` crossing diagonals in the graph `G`, which consists of the graph
`H` and of the edges from the endpoints `a i` of the diagonals to the points `x i c`. The branches
`B i c`, with `b` points each, contain the points `x i c`. The family `i` consists of the sets
`T i 0, …, T i (M - 1)` with `q` points each. The endpoints of different diagonals, the branches,
and the sets of the families belong to different components of `H`. -/
structure CycleParts {n : ℕ} (G : SimpleGraph (Fin n)) (d M b q : ℕ) where
  /-- The graph without the edges from the endpoints of the diagonals to the branches. -/
  H : SimpleGraph (Fin n)
  /-- The endpoints of the diagonals. -/
  a : Fin (2 * d) → Fin n
  /-- The points of the branches that are joined to the endpoints. -/
  x : Fin (2 * d) → Fin 2 → Fin n
  /-- The points of the branches. -/
  B : Fin (2 * d) → Fin 2 → Finset (Fin n)
  /-- The sets of the families. -/
  T : Fin (2 * d) → Fin M → Finset (Fin n)
  /-- The component of each part. -/
  comp : Fin d ⊕ (Fin (2 * d) × Fin 2) ⊕ (Fin (2 * d) × Fin M) → H.ConnectedComponent
  comp_injective : Function.Injective comp
  sup_eq : G = H ⊔ SimpleGraph.fromEdgeSet {e | ∃ i c, e = s(a i, x i c)}
  adj : ∀ i i' : Fin (2 * d), i.modNat = i'.modNat → i ≠ i' → H.Adj (a i) (a i')
  comp_a : ∀ i, H.connectedComponentMk (a i) = comp (.inl i.modNat)
  comp_x : ∀ i c, H.connectedComponentMk (x i c) = comp (.inr (.inl (i, c)))
  comp_B : ∀ i c, ∀ y ∈ B i c, H.connectedComponentMk y = comp (.inr (.inl (i, c)))
  comp_T : ∀ i k, ∀ z ∈ T i k, H.connectedComponentMk z = comp (.inr (.inr (i, k)))
  card_B : ∀ i c, #(B i c) = b
  card_T : ∀ i k, #(T i k) = q

namespace CycleParts

variable {n d M b q : ℕ} {G : SimpleGraph (Fin n)} (P : CycleParts G d M b q)

/-- The points of the family `i`. -/
def family (i : Fin (2 * d)) : Finset (Fin n) := univ.biUnion (P.T i)

theorem mem_family {i : Fin (2 * d)} {v : Fin n} : v ∈ P.family i ↔ ∃ k, v ∈ P.T i k := by
  simp [family]

theorem card_family_le (i : Fin (2 * d)) : #(P.family i) ≤ M * q := by
  refine card_biUnion_le.trans (le_of_eq ?_)
  simp [P.card_T]

open Classical in
/-- The pairs of points of the same family that are not joined by an edge. -/
noncomputable def inside : Finset (Sym2 (Fin n)) :=
  {e ∈ newPairs G | ∃ i, ∀ v ∈ e, v ∈ P.family i}

theorem mem_inside {e : Sym2 (Fin n)} :
    e ∈ P.inside ↔ e ∈ newPairs G ∧ ∃ i, ∀ v ∈ e, v ∈ P.family i := by
  classical
  simp [inside]

theorem inside_subset : P.inside ⊆ newPairs G := fun _ h => (P.mem_inside.1 h).1

theorem card_inside_le : #P.inside ≤ 2 * d * (M * q) ^ 2 := by
  classical
  have h : P.inside ⊆ univ.biUnion fun i =>
      (P.family i ×ˢ P.family i).image fun p => s(p.1, p.2) := by
    intro e he
    obtain ⟨-, i, hi⟩ := P.mem_inside.1 he
    induction e with
    | _ u v => exact mem_biUnion.2 ⟨i, mem_univ _, mem_image.2 ⟨(u, v), mem_product.2
        ⟨hi u (by simp), hi v (by simp)⟩, rfl⟩⟩
  calc #P.inside ≤ ∑ i : Fin (2 * d), #((P.family i ×ˢ P.family i).image fun p => s(p.1, p.2)) :=
        (card_le_card h).trans card_biUnion_le
    _ ≤ ∑ _i : Fin (2 * d), (M * q) ^ 2 := by
        refine sum_le_sum fun i _ => card_image_le.trans ?_
        rw [card_product, sq]
        exact Nat.mul_le_mul (P.card_family_le i) (P.card_family_le i)
    _ = _ := by simp

/-- The graph `H` with the new edges `I`. -/
def joined (I : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  P.H ⊔ SimpleGraph.fromEdgeSet (I : Set (Sym2 (Fin n)))

theorem le_joined (I : Finset (Sym2 (Fin n))) : P.H ≤ P.joined I := le_sup_left

theorem joined_mono {I J : Finset (Sym2 (Fin n))} (h : I ⊆ J) : P.joined I ≤ P.joined J :=
  sup_le_sup le_rfl (SimpleGraph.fromEdgeSet_mono (by exact_mod_cast h))

open Classical in
/-- The part of a point after new edges in the families: the family, or the component of `H`. -/
noncomputable def label (v : Fin n) : Fin (2 * d) ⊕ P.H.ConnectedComponent :=
  if h : ∃ i k, P.H.connectedComponentMk v = P.comp (.inr (.inr (i, k))) then .inl h.choose
  else .inr (P.H.connectedComponentMk v)

theorem label_of_family {i : Fin (2 * d)} {v : Fin n} (h : v ∈ P.family i) :
    P.label v = .inl i := by
  obtain ⟨k, hk⟩ := P.mem_family.1 h
  have h1 : ∃ i k, P.H.connectedComponentMk v = P.comp (.inr (.inr (i, k))) :=
    ⟨i, k, P.comp_T i k v hk⟩
  rw [label, dite_eq_left h1]
  obtain ⟨k', hk'⟩ := h1.choose_spec
  have := P.comp_injective ((P.comp_T i k v hk).symm.trans hk')
  simp only [Sum.inr.injEq, Prod.mk.injEq] at this
  rw [← this.1]

theorem label_of_comp {v : Fin n} {p : Fin d ⊕ (Fin (2 * d) × Fin 2) ⊕ (Fin (2 * d) × Fin M)}
    (h : P.H.connectedComponentMk v = P.comp p) (hp : ∀ ik, p ≠ .inr (.inr ik)) :
    P.label v = .inr (P.comp p) := by
  have h1 : ¬ ∃ i k, P.H.connectedComponentMk v = P.comp (.inr (.inr (i, k))) := by
    rintro ⟨i, k, h1⟩
    exact hp (i, k) (P.comp_injective (h.symm.trans h1))
  rw [label, dite_eq_right h1, h]

/-- New edges in the families join only points of the same part. -/
theorem label_eq {I : Finset (Sym2 (Fin n))} (hI : I ⊆ P.inside) {u v : Fin n}
    (h : (P.joined I).Reachable u v) : P.label u = P.label v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons u v _ hadj _ ih =>
    refine Eq.trans ?_ ih
    rw [joined, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj] at hadj
    rcases hadj with hadj | ⟨he, -⟩
    · have := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
      unfold label
      rw [this]
    · obtain ⟨-, i, hi⟩ := P.mem_inside.1 (hI (mem_coe.1 he))
      rw [P.label_of_family (hi u (by simp)), P.label_of_family (hi v (by simp))]

/-- A point of a family is not joined by an edge of `G` to a point of another component of `H`. -/
theorem mem_newPairs_of_family {i : Fin (2 * d)} {u v : Fin n} (hv : v ∈ P.family i)
    (h : P.H.connectedComponentMk u ≠ P.H.connectedComponentMk v) : s(u, v) ∈ newPairs G := by
  rw [mem_newPairs, Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet]
  refine ⟨fun h' => h (h' ▸ rfl), fun hadj => ?_⟩
  rw [P.sup_eq, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj] at hadj
  rcases hadj with hadj | ⟨⟨i', c, he⟩, -⟩
  · exact h (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
  · obtain ⟨k, hk⟩ := P.mem_family.1 hv
    have h1 := P.comp_T i k v hk
    rcases Sym2.eq_iff.1 he with ⟨-, h2⟩ | ⟨-, h2⟩
    · rw [h2, P.comp_x] at h1
      simpa using P.comp_injective h1
    · rw [h2, P.comp_a] at h1
      simpa using P.comp_injective h1

/-! ### Distances after new edges in the families -/

/-- When no two points of a component of `H` have a distance larger than `l`, two points of a
component have a distance at most `M (l + 1)` after new edges in the families. -/
theorem dist_joined_le {l : ℕ} (hl : ∀ u v, P.H.dist u v ≤ l) (hM : 1 ≤ M)
    {I : Finset (Sym2 (Fin n))} (hI : I ⊆ P.inside) {u v : Fin n}
    (h : (P.joined I).Reachable u v) : (P.joined I).dist u v ≤ M * (l + 1) := by
  classical
  set K := P.joined I with hK
  set D := K.dist u v with hD
  let γ : ℕ → Fin n := geodesic K u v
  have hγ : ∀ r ≤ D, K.dist u (γ r) = r := fun r hr => dist_geodesic h hr
  -- the points of the path in one component of `H`
  have h1 : ∀ C ∈ (range (D + 1)).image fun r => P.H.connectedComponentMk (γ r),
      #{r ∈ range (D + 1) | P.H.connectedComponentMk (γ r) = C} ≤ l + 1 := by
    intro C _
    have h2 : ∀ r ≤ D, ∀ r' ≤ D, P.H.connectedComponentMk (γ r) = P.H.connectedComponentMk (γ r') →
        r' ≤ r + l := by
      intro r hr r' hr' hC
      have h3 := SimpleGraph.ConnectedComponent.exact hC
      have h4 : K.dist (γ r) (γ r') ≤ l :=
        (h3.dist_anti (P.le_joined I)).trans (hl _ _)
      have h5 := SimpleGraph.Reachable.dist_triangle_left (reachable_geodesic h r) (γ r')
      have h6 := hγ r hr
      have h7 := hγ r' hr'
      change K.dist u (γ r') ≤ K.dist u (γ r) + K.dist (γ r) (γ r') at h5
      omega
    rcases Finset.eq_empty_or_nonempty
      {r ∈ range (D + 1) | P.H.connectedComponentMk (γ r) = C} with h0 | h0
    · rw [h0]; simp
    · obtain ⟨hm, hmC⟩ := mem_filter.1 (min'_mem _ h0)
      set m := min' _ h0
      refine (card_le_card (t := Icc m (m + l)) fun r hr => ?_).trans (by rw [Nat.card_Icc]; omega)
      obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
      rw [mem_range] at hm hr1
      exact mem_Icc.2 ⟨min'_le _ _ hr, h2 m (by omega) r (by omega) (hmC.trans hr2.symm)⟩
  have h2 := card_le_mul_card_image (s := range (D + 1)) (l + 1) h1
  rw [card_range] at h2
  -- the number of these components
  have h3 : #((range (D + 1)).image fun r => P.H.connectedComponentMk (γ r)) ≤ M := by
    have hlab : ∀ r, P.label (γ r) = P.label u := fun r =>
      (P.label_eq hI (reachable_geodesic h r)).symm
    by_cases hu : ∃ i k, P.H.connectedComponentMk u = P.comp (.inr (.inr (i, k)))
    · obtain ⟨i, hi⟩ : ∃ i, P.label u = .inl i := ⟨_, by rw [label, dite_eq_left hu]⟩
      refine (card_le_card (t := univ.image fun k : Fin M => P.comp (.inr (.inr (i, k))))
        fun C hC => ?_).trans (card_image_le.trans (by simp))
      obtain ⟨r, -, rfl⟩ := mem_image.1 hC
      have h4 := (hlab r).trans hi
      unfold label at h4
      split_ifs at h4 with h5
      obtain ⟨k, hk⟩ := h5.choose_spec
      rw [Sum.inl.inj h4] at hk
      exact mem_image.2 ⟨k, mem_univ _, hk.symm⟩
    · refine le_trans (card_le_one.2 ?_) hM
      intro C hC C' hC'
      obtain ⟨r, -, rfl⟩ := mem_image.1 hC
      obtain ⟨r', -, rfl⟩ := mem_image.1 hC'
      have key : ∀ r, P.H.connectedComponentMk (γ r) = P.H.connectedComponentMk u := by
        intro r
        have h4 := hlab r
        unfold label at h4
        rw [dite_eq_right hu] at h4
        split_ifs at h4 with h5
        exact Sum.inr.inj h4
      exact (key r).trans (key r').symm
  calc D ≤ (l + 1) * M := by
        have := Nat.mul_le_mul_left (l + 1) h3
        omega
    _ = _ := mul_comm _ _

/-! ### The cycle -/

variable [NeZero d]

/-- The points of the cycle, when the edges from the branches to the large parts lead from `y i c`
to `z i c`. -/
def points (y z : Fin (2 * d) → Fin 2 → Fin n) : CyclePoints d (Fin n) := ⟨P.a, P.x, y, z⟩

/-- The label of a part. -/
private noncomputable def partLabel :
    Fin d ⊕ (Fin (2 * d) × Fin 2) ⊕ Fin (2 * d) → Fin (2 * d) ⊕ P.H.ConnectedComponent
  | .inl j => .inr (P.comp (.inl j))
  | .inr (.inl p) => .inr (P.comp (.inr (.inl p)))
  | .inr (.inr i) => .inl i

omit [NeZero d] in
private theorem partLabel_injective : Function.Injective P.partLabel := by
  rintro (j | p | i) (j' | p' | i') h
  all_goals simp [partLabel, P.comp_injective.eq_iff] at h
  all_goals simp [h]

/-- **The cycle.** The new edges `S` contain the pairs `y i c`, `z i c`, from the branches to the
families; in each family the two points in question are joined by new edges in the family; and no
other new edge joins two points of the shortest paths. Then there is a cycle with crossing
diagonals. -/
theorem hasCrossingCycle {l : ℕ} (hl : ∀ u v, P.H.dist u v ≤ l) (hM : 1 ≤ M)
    {S : Finset (Sym2 (Fin n))} {y z : Fin (2 * d) → Fin 2 → Fin n}
    (hy : ∀ i c, y i c ∈ P.B i c) (hz : ∀ i c, z i c ∈ P.family (CyclePoints.target i c))
    (hlink : ∀ i c, s(y i c, z i c) ∈ S)
    (hreach : ∀ i, (P.joined (S ∩ P.inside)).Reachable (z i 0) (z (i + 1) 1))
    (hno : ∀ k r k' r', r ≤ M * (l + 1) → r' ≤ M * (l + 1) →
      s(geodesic (P.joined (S ∩ P.inside)) ((P.points y z).start k) ((P.points y z).stop k) r,
        geodesic (P.joined (S ∩ P.inside)) ((P.points y z).start k') ((P.points y z).stop k') r') ∈
          S \ P.inside →
      ∃ i c, s(geodesic (P.joined (S ∩ P.inside)) ((P.points y z).start k)
          ((P.points y z).stop k) r,
        geodesic (P.joined (S ∩ P.inside)) ((P.points y z).start k')
          ((P.points y z).stop k') r') = s(y i c, z i c)) :
    HasCrossingCycle d (2 * d * 4 * (M * (l + 1) + 1))
      (G ⊔ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) := by
  classical
  set I := S ∩ P.inside with hI
  have hIin : I ⊆ P.inside := inter_subset_right
  set K := P.joined I with hK
  set Q := P.points y z with hQ
  let D : Set (Sym2 (Fin n)) := {e | ∃ i c, e = s(P.a i, P.x i c)}
  have hlinkout : ∀ i c, s(y i c, z i c) ∉ P.inside := by
    intro i c h
    obtain ⟨-, i', hi'⟩ := P.mem_inside.1 h
    obtain ⟨k, hk⟩ := P.mem_family.1 (hi' (y i c) (by simp))
    have h1 := (P.comp_B i c _ (hy i c)).symm.trans (P.comp_T i' k _ hk)
    simpa using P.comp_injective h1
  have hsup : G ⊔ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n))) =
      K ⊔ SimpleGraph.fromEdgeSet (((S \ P.inside : Finset _) : Set (Sym2 (Fin n))) ∪ D) := by
    have h1 : G = P.H ⊔ SimpleGraph.fromEdgeSet D := P.sup_eq
    rw [hK, joined, sup_assoc, SimpleGraph.fromEdgeSet_union,
      ← sup_assoc (SimpleGraph.fromEdgeSet (I : Set (Sym2 (Fin n)))),
      ← SimpleGraph.fromEdgeSet_union, ← coe_union, union_comm I, hI, sdiff_union_inter]
    conv_lhs => rw [h1]
    rw [sup_assoc, sup_comm (SimpleGraph.fromEdgeSet D)]
  rw [hsup]
  -- the labels of the points of the cycle
  have hlab : ∀ k, P.label (Q.start k) = P.partLabel (CyclePoints.part k) := by
    intro k
    have hxl : ∀ i c, P.label (P.x i c) = .inr (P.comp (.inr (.inl (i, c)))) := fun i c =>
      P.label_of_comp (P.comp_x i c) (by simp)
    have hyl : ∀ i c, P.label (y i c) = .inr (P.comp (.inr (.inl (i, c)))) := fun i c =>
      P.label_of_comp (P.comp_B i c _ (hy i c)) (by simp)
    unfold CyclePoints.start CyclePoints.part
    generalize k.modNat = c
    fin_cases c
    · exact P.label_of_comp (P.comp_a _) (by simp)
    · exact hxl _ _
    · exact P.label_of_family (hz _ 0)
    · exact hyl _ _
  have hxy : ∀ i c, K.Reachable (P.x i c) (y i c) := fun i c =>
    (SimpleGraph.ConnectedComponent.exact
      ((P.comp_x i c).trans (P.comp_B i c _ (hy i c)).symm)).mono (P.le_joined I)
  have hr : ∀ k, K.Reachable (Q.start k) (Q.stop k) := by
    intro k
    unfold CyclePoints.start CyclePoints.stop
    generalize k.modNat = c
    fin_cases c
    · exact SimpleGraph.Reachable.refl _
    · exact hxy _ _
    · exact hreach _
    · exact (hxy _ _).symm
  refine Q.exists_isCrossingCycle _ (l := M * (l + 1))
    (fun i i' h h' => P.le_joined I (P.adj i i' h h')) hr
    (fun k => P.dist_joined_le hl hM hIin (hr k)) (fun k k' h => ?_) (Q.link_mem ?_ ?_) ?_
  · have := P.label_eq hIin h
    rw [hlab, hlab] at this
    exact P.partLabel_injective this
  · exact fun i c => Or.inr ⟨i, c, rfl⟩
  · exact fun i c => Or.inl (mem_coe.2 (mem_sdiff.2 ⟨hlink i c, hlinkout i c⟩))
  · rintro k r k' r' hr hr' (h | ⟨i, c, h⟩)
    · obtain ⟨i, c, h⟩ := hno k r k' r' hr hr' (mem_coe.1 h)
      obtain ⟨k'', hk⟩ := Q.exists_link_y i c
      exact ⟨k'', h.trans hk⟩
    · obtain ⟨k'', hk⟩ := Q.exists_link_x i c
      exact ⟨k'', h.trans hk⟩

end CycleParts

end Erdos1960
