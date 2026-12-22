module

public import Erdos1960.Model.Isolated
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 9: probabilities that tend to `1`, and the points of the small components

Properties that hold with probability tending to `1`, for sequences `N(n) ~ cn`; the number of the
points in components of a given kind, by the sizes of the components; and a bound for the mean
number of the components with given numbers of points and edges. -/

@[expose] public section

namespace Erdos1960.Section9

open Filter Topology Finset

/-! ### Probabilities that tend to `1` -/

section Limits

variable {N : ℕ → ℕ} {c : ℝ}

/-- When `N(n) / n` has a limit, `N(n)` is for large `n` at most the number of the pairs. -/
theorem admissible_of_tendsto (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Admissible N := by
  have h1 : ∀ᶠ n : ℕ in atTop, (N n : ℝ) / n < c + 1 := hN.eventually_lt_const (by linarith)
  have h2 : ∀ᶠ n : ℕ in atTop, 2 * (c + 1) + 1 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_ge_atTop 1] with n h1 h2 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ hn'] at h1
  have : (N n : ℝ) ≤ (n.choose 2 : ℕ) := by
    rw [Nat.cast_choose_two]; nlinarith
  exact_mod_cast this

/-- The number of the edges tends to infinity with `n` when `N(n) ~ cn`, `c > 0`. -/
theorem tendsto_atTop_of_tendsto (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (N n : ℝ)) atTop atTop := by
  have h := hN.pos_mul_atTop hc (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp

variable {A B : ∀ n, SimpleGraph (Fin n) → Prop}

theorem tendsto_prob_one_iff (hN : Admissible N) :
    Tendsto (fun n => prob n (N n) (A n)) atTop (𝓝 1) ↔
      Tendsto (fun n => prob n (N n) fun G => ¬ A n G) atTop (𝓝 0) := by
  have h : (fun n => prob n (N n) fun G => ¬ A n G) =ᶠ[atTop] fun n => 1 - prob n (N n) (A n) := by
    filter_upwards [hN] with n hn using prob_not hn _
  rw [tendsto_congr' h]
  constructor
  · intro h; simpa using h.const_sub 1
  · intro h; simpa using h.const_sub 1

theorem tendsto_prob_one_mono (hA : Tendsto (fun n => prob n (N n) (A n)) atTop (𝓝 1))
    (h : ∀ᶠ n in atTop, ∀ G ∈ graphs n (N n), A n G → B n G) :
    Tendsto (fun n => prob n (N n) (B n)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds
    (h.mono fun _ h => prob_mono h) (Eventually.of_forall fun _ => prob_le_one _)

theorem tendsto_prob_zero_mono (hB : Tendsto (fun n => prob n (N n) (B n)) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ G ∈ graphs n (N n), A n G → B n G) :
    Tendsto (fun n => prob n (N n) (A n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun _ => prob_nonneg _) (h.mono fun _ h => prob_mono h)

theorem tendsto_prob_one_and (hA : Tendsto (fun n => prob n (N n) (A n)) atTop (𝓝 1))
    (hB : Tendsto (fun n => prob n (N n) (B n)) atTop (𝓝 1)) (hN : Admissible N) :
    Tendsto (fun n => prob n (N n) fun G => A n G ∧ B n G) atTop (𝓝 1) := by
  rw [tendsto_prob_one_iff hN] at *
  have h := hA.add hB
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => prob_nonneg _) fun n => ?_
  exact (prob_mono fun G _ h => by rwa [not_and_or] at h).trans (prob_or_le _ _)

theorem tendsto_prob_one_forall {ι : Type*} (s : Finset ι)
    {A : ι → ∀ n, SimpleGraph (Fin n) → Prop} (hN : Admissible N)
    (hA : ∀ i ∈ s, Tendsto (fun n => prob n (N n) (A i n)) atTop (𝓝 1)) :
    Tendsto (fun n => prob n (N n) fun G => ∀ i ∈ s, A i n G) atTop (𝓝 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN] with n hn
    simp only [notMem_empty, false_imp_iff, implies_true, prob_true hn]
  | insert i s _ ih =>
    refine tendsto_prob_one_mono (tendsto_prob_one_and (hA i (mem_insert_self i s))
      (ih fun j hj => hA j (mem_insert_of_mem hj)) hN) (Eventually.of_forall fun n G _ h j hj => ?_)
    rcases mem_insert.1 hj with rfl | hj
    · exact h.1
    · exact h.2 j hj

/-- Finite additivity, for the values of a number of objects. -/
theorem prob_lt_eq_sum {n N : ℕ} (X : SimpleGraph (Fin n) → ℕ) (m : ℕ) :
    prob n N (fun G => X G < m) = ∑ j ∈ range m, prob n N fun G => X G = j := by
  classical
  simp only [prob_eq_mean]
  rw [← mean_sum]
  refine mean_congr fun G _ => ?_
  calc _ = if X G ∈ range m then (1 : ℝ) else 0 := by simp
    _ = ∑ j ∈ range m, if X G = j then 1 else 0 := (sum_ite_eq (range m) (X G) fun _ => 1).symm
    _ = _ := sum_congr rfl fun j _ => by congr

end Limits

/-! ### The points of the components -/

section Points

variable {n : ℕ}

/-- The points of the components of a given kind with `k` points: there are `k` times as many as
such components. -/
theorem ncard_points_eq_mul (G : SimpleGraph (Fin n)) (P : G.ConnectedComponent → Prop) (k : ℕ) :
    {v : Fin n | (G.connectedComponentMk v).supp.ncard = k ∧ P (G.connectedComponentMk v)}.ncard =
      k * {C : G.ConnectedComponent | C.supp.ncard = k ∧ P C}.ncard := by
  classical
  have := Fintype.ofFinite G.ConnectedComponent
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', card_eq_sum_card_fiberwise
    (f := G.connectedComponentMk) (t := {C | C.supp.ncard = k ∧ P C}.toFinset)]
  · rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun C hC => ?_
    rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hC
    refine Eq.trans ?_ ((Set.ncard_eq_toFinset_card' C.supp).symm.trans hC.1)
    congr 1
    ext v
    simp only [mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq,
      SimpleGraph.ConnectedComponent.mem_supp_iff]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [h]; exact hC
  · intro v hv
    simpa using hv

theorem ncard_supp_pos {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent) : 1 ≤ C.supp.ncard :=
  (Set.ncard_pos (Set.toFinite _)).2 C.nonempty_supp

/-- The points of the components of a given kind with at most `A` points, by the sizes of the
components. -/
theorem ncard_points_le_eq_sum (G : SimpleGraph (Fin n)) (P : G.ConnectedComponent → Prop)
    (A : ℝ) :
    {v : Fin n | ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ A ∧
      P (G.connectedComponentMk v)}.ncard =
      ∑ k ∈ Icc 1 ⌊A⌋₊, k * {C : G.ConnectedComponent | C.supp.ncard = k ∧ P C}.ncard := by
  classical
  simp only [← ncard_points_eq_mul]
  rw [Set.ncard_eq_toFinset_card', card_eq_sum_card_fiberwise
    (f := fun v => (G.connectedComponentMk v).supp.ncard) (t := Icc 1 ⌊A⌋₊)]
  · refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext v
    simp only [mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by rw [h1]; exact (Nat.le_floor_iff' (by omega)).1 hk.2, h2⟩, h1⟩
  · intro v hv
    have hv : ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ A ∧
        P (G.connectedComponentMk v) := by simpa using hv
    have := ncard_supp_pos (G.connectedComponentMk v)
    exact mem_coe.2 (mem_Icc.2 ⟨this,
      (Nat.le_floor_iff' (Nat.one_le_iff_ne_zero.1 this)).2 hv.1⟩)

theorem connected_induce_supp {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent) :
    (G.induce C.supp).Connected := C.connected_toSimpleGraph

/-- A component is a tree when it has one edge less than points, and otherwise it has at least as
many edges as points. -/
theorem isTree_or_le_edgesOf {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent) :
    ((G.induce C.supp).IsTree ∧ edgesOf C + 1 = C.supp.ncard) ∨
      (¬ (G.induce C.supp).IsTree ∧ C.supp.ncard ≤ edgesOf C) := by
  have h1 := (connected_induce_supp C).card_vert_le_card_edgeSet_add_one
  have h2 := SimpleGraph.isTree_iff_connected_and_card (G := G.induce C.supp)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h1 h2
  change C.supp.ncard ≤ edgesOf C + 1 at h1
  by_cases h : (G.induce C.supp).IsTree
  · exact Or.inl ⟨h, (h2.1 h).2⟩
  · refine Or.inr ⟨h, ?_⟩
    have : edgesOf C + 1 ≠ C.supp.ncard := fun h3 => h (h2.2 ⟨connected_induce_supp C, h3⟩)
    omega

theorem edgesOf_le_choose {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent) :
    edgesOf C ≤ C.supp.ncard.choose 2 := by
  classical
  have h := (G.induce C.supp).card_edgeFinset_le_card_choose_two
  rwa [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at h

/-- The points of a graph: those in components of more than `A` points, and in the components of at
most `A` points, those of the trees, of the components with one cycle, and of the others. -/
theorem card_points_eq (G : SimpleGraph (Fin n)) (A : ℝ) :
    n = (largePoints A G).ncard + (∑ k ∈ Icc 1 ⌊A⌋₊, k * treeCount k G +
      ({v : Fin n | ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ A ∧
        edgesOf (G.connectedComponentMk v) = (G.connectedComponentMk v).supp.ncard}.ncard +
      {v : Fin n | ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ A ∧
        (G.connectedComponentMk v).supp.ncard < edgesOf (G.connectedComponentMk v)}.ncard)) := by
  classical
  have h1 := ncard_points_le_eq_sum G (fun C => (G.induce C.supp).IsTree) A
  change _ = ∑ k ∈ Icc 1 ⌊A⌋₊, k * treeCount k G at h1
  have hu : ∀ s t : Set (Fin n), (∀ v ∈ s, v ∉ t) → s.ncard + t.ncard = (s ∪ t).ncard :=
    fun s t h => (Set.ncard_union_eq (Set.disjoint_left.2 fun v hv => h v hv)).symm
  rw [← h1, hu, hu, hu]
  · have : ∀ s : Set (Fin n), s = Set.univ → n = s.ncard := fun s hs => by
      rw [hs, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    refine this _ (Set.eq_univ_of_forall fun v => ?_)
    simp only [largePoints, Set.mem_union, Set.mem_ofPred_eq]
    rcases lt_or_ge A ((G.connectedComponentMk v).supp.ncard : ℝ) with h | h
    · exact Or.inl h
    · right
      rcases isTree_or_le_edgesOf (G.connectedComponentMk v) with h2 | h2
      · exact Or.inl ⟨h, h2.1⟩
      · rcases h2.2.eq_or_lt with h3 | h3
        · exact Or.inr (Or.inl ⟨h, h3.symm⟩)
        · exact Or.inr (Or.inr ⟨h, h3⟩)
  · rintro v (hv : A < _) (h | h | h) <;> exact absurd h.1 (not_le.2 hv)
  · rintro v hv hv'
    rcases isTree_or_le_edgesOf (G.connectedComponentMk v) with h2 | h2
    · rcases hv' with h | h
      · have := h.2; omega
      · have := h.2; omega
    · exact h2.1 hv.2
  · rintro v hv hv'
    have := hv.2
    have := hv'.2
    omega

end Points

/-! ### The mean number of the components with given numbers of points and edges -/

/-- The number of ways to choose `k` points and a graph on them, times the bound
`(N / binom(n, 2))^l` for the probability that `l` given edges are chosen. -/
theorem mean_componentCount_le {n N : ℕ} (h : N ≤ n.choose 2) (k l : ℕ) :
    mean n N (fun G => (componentCount k l G : ℝ)) ≤
      n.choose k * Nat.card (SimpleGraph (Fin k)) * ((N : ℝ) / n.choose 2) ^ l := by
  classical
  let 𝒮 : Finset (⊤ : SimpleGraph (Fin n)).Subgraph :=
    {S | S.coe.Connected ∧ S.verts.ncard = k ∧ S.edgeSet.ncard = l}
  have h1 : ∀ G : SimpleGraph (Fin n), componentCount k l G = #{S ∈ 𝒮 | IsIsolated S G} :=
    fun G => by
      have h2 := ncard_components (fun S => S.verts.ncard = k ∧ S.edgeSet.ncard = l) G
      have h3 : {C : G.ConnectedComponent | C.supp.ncard = k ∧ edgesOf C = l} =
          {C : G.ConnectedComponent | (compSubgraph C).verts.ncard = k ∧
            (compSubgraph C).edgeSet.ncard = l} := by
        ext C
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← ncard_edgeSet_coe, compSubgraph_coe]
        rfl
      rw [componentCount, h3, h2, Set.ncard_eq_toFinset_card']
      congr 1
      ext S
      simp [𝒮]
  simp only [h1]
  rw [mean_card]
  have h4 : ∀ S ∈ 𝒮, prob n N (IsIsolated S) ≤ ((N : ℝ) / n.choose 2) ^ l := fun S hS => by
    have hS' : S.edgeSet.ncard = l := (mem_filter.1 hS).2.2.2
    have hE : S.edgeSet.toFinset ⊆ pairs n := fun e he => by
      rw [Set.mem_toFinset] at he
      exact mem_pairs.2 (S.edgeSet_subset he |> fun h => SimpleGraph.not_isDiag_of_mem_edgeSet _ h)
    refine (prob_mono fun G _ hi => ?_).trans ((prob_subset_le hE h).trans_eq ?_)
    · intro e he
      rw [Set.coe_toFinset] at he
      induction e with
      | _ u v => exact (hi _ ⟨u, S.edge_vert he, by simp⟩).2 he
    · rw [← Set.ncard_eq_toFinset_card', hS']
  refine (sum_le_card_nsmul _ _ _ h4).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h5 := ncard_subgraphs (fun _ => True) (fun _ _ => trivial) n k
  have h6 : #𝒮 ≤ n.choose k * Nat.card (SimpleGraph (Fin k)) := by
    have h7 : {H : SimpleGraph (Fin k) | True}.ncard = Nat.card (SimpleGraph (Fin k)) := by
      rw [show {H : SimpleGraph (Fin k) | True} = Set.univ from
        Set.eq_univ_of_forall fun _ => trivial, Set.ncard_univ]
    rw [← h7, ← h5, Set.ncard_eq_toFinset_card']
    exact card_le_card fun S hS => by
      simpa using (mem_filter.1 hS).2.2.1
  exact_mod_cast h6

end Erdos1960.Section9
