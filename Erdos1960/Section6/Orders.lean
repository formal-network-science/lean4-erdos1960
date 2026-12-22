module

public import Erdos1960.Model.Prob
public import Erdos1960.Section2.TreeTuples
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Sym.Card

/-! # Section 6: the components by their orders

A component of order `k` is a tree or contains at least `k` edges. The components of order greater
than `A` are at most `n / A`, and the mean number of the components of a fixed order `k` that
contain at least `k` edges is at most `C (N/n)^k`. So most of the components are trees. The
components that are not trees are at most as many as the points that do not belong to isolated
trees. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N : ℕ}

/-- The number of the components of order `k` that contain at least `k` edges. -/
noncomputable def denseCount (k : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  {C : G.ConnectedComponent | C.supp.ncard = k ∧ k ≤ edgesOf C}.ncard

open Classical in
private theorem ncard_setOf_eq_sum_ite {α : Type*} [Fintype α] (P : α → Prop) :
    {a | P a}.ncard = ∑ a, if P a then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card', ← card_filter]
  congr 1
  ext a
  simp

open Classical in
private theorem one_le_sum_ite {s : Finset ℕ} {k : ℕ} (hk : k ∈ s) (P : ℕ → Prop) (h : P k) :
    1 ≤ ∑ i ∈ s, if P i then 1 else 0 := by
  refine le_trans ?_ (single_le_sum (f := fun i => if P i then 1 else 0)
    (fun i _ => Nat.zero_le _) hk)
  simp [h]

open Classical in
private theorem sum_ite_le_one (s : Finset ℕ) (P : ℕ → Prop) (h : ∀ i j, P i → P j → i = j) :
    ∑ i ∈ s, (if P i then 1 else 0) ≤ 1 := by
  rw [← card_filter]
  refine card_le_one.2 fun i hi j hj => ?_
  exact h i j (mem_filter.1 hi).2 (mem_filter.1 hj).2

/-- A component is a tree, or it contains at least as many edges as points. -/
theorem isTree_or_ncard_supp_le_edgesOf {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent) :
    (G.induce C.supp).IsTree ∨ C.supp.ncard ≤ edgesOf C := by
  have hC : (G.induce C.supp).Connected := C.connected_toSimpleGraph
  have h1 := hC.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h1
  by_cases h2 : C.supp.ncard ≤ edgesOf C
  · exact Or.inr h2
  · refine Or.inl (SimpleGraph.isTree_iff_connected_and_card.2 ⟨hC, ?_⟩)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    unfold edgesOf at h2
    omega

/-- **(6.9)** (`eq:6.9:count`). The number of components of order greater than `A`, times `A`, is at
most `n`. -/
theorem ncard_large_mul_le (G : SimpleGraph (Fin n)) (A : ℝ) :
    ({C : G.ConnectedComponent | A < C.supp.ncard}.ncard : ℝ) * A ≤ n := by
  classical
  have := Fintype.ofFinite G.ConnectedComponent
  have h1 : (n : ℝ) = ∑ C : G.ConnectedComponent, (C.supp.ncard : ℝ) := by
    have := G.sum_connectedComponent_ncard_supp
    rw [Nat.card_fin] at this
    exact_mod_cast this.symm
  rw [ncard_setOf_eq_sum_ite, h1]
  push_cast
  rw [sum_mul]
  refine sum_le_sum fun C _ => ?_
  split_ifs with h
  · rw [one_mul]; exact h.le
  · rw [zero_mul]; positivity

private theorem one_le_ncard_supp {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent) :
    1 ≤ C.supp.ncard :=
  (Set.ncard_pos (Set.toFinite _)).2 C.nonempty_supp

/-- The isolated trees of different orders are different components. -/
theorem sum_treeCount_le_components (s : Finset ℕ) (G : SimpleGraph (Fin n)) :
    ∑ k ∈ s, treeCount k G ≤ components G := by
  classical
  have := Fintype.ofFinite G.ConnectedComponent
  have h1 : components G = ∑ _C : G.ConnectedComponent, 1 := by
    rw [components, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
  rw [h1]
  simp only [treeCount, ncard_setOf_eq_sum_ite]
  rw [sum_comm]
  refine sum_le_sum fun C _ => ?_
  exact sum_ite_le_one s (fun k => C.supp.ncard = k ∧ (G.induce C.supp).IsTree)
    fun i j hi hj => hi.1.symm.trans hj.1

/-- A component of order at most `A` is a tree or contains at least as many edges as points. -/
theorem ncard_order_le_add (A : ℕ) (G : SimpleGraph (Fin n)) :
    {C : G.ConnectedComponent | (C.supp.ncard : ℝ) ≤ A}.ncard ≤
      ∑ k ∈ Icc 1 A, treeCount k G + ∑ k ∈ Icc 1 A, denseCount k G := by
  classical
  have := Fintype.ofFinite G.ConnectedComponent
  simp only [treeCount, denseCount, ncard_setOf_eq_sum_ite]
  rw [sum_comm, sum_comm (s := Icc 1 A), ← sum_add_distrib]
  refine sum_le_sum fun C _ => ?_
  split_ifs with h
  · have h4 : C.supp.ncard ∈ Icc 1 A := mem_Icc.2 ⟨one_le_ncard_supp C, by exact_mod_cast h⟩
    rcases isTree_or_ncard_supp_le_edgesOf C with h5 | h5
    · have := one_le_sum_ite h4 (fun k => C.supp.ncard = k ∧ (G.induce C.supp).IsTree) ⟨rfl, h5⟩
      omega
    · have := one_le_sum_ite h4 (fun k => C.supp.ncard = k ∧ k ≤ edgesOf C) ⟨rfl, h5⟩
      omega
  · exact Nat.zero_le _

/-- The isolated trees of the orders between `A` and `B` are components of order greater than `A`.
-/
theorem sum_Ioc_treeCount_le (A B : ℕ) (G : SimpleGraph (Fin n)) :
    ∑ k ∈ Ioc A B, treeCount k G ≤ {C : G.ConnectedComponent | (A : ℝ) < C.supp.ncard}.ncard := by
  classical
  have := Fintype.ofFinite G.ConnectedComponent
  simp only [treeCount, ncard_setOf_eq_sum_ite]
  rw [sum_comm]
  refine sum_le_sum fun C _ => ?_
  by_cases h : (A : ℝ) < C.supp.ncard
  · rw [ite_eq_left h]
    exact sum_ite_le_one _ (fun k => C.supp.ncard = k ∧ (G.induce C.supp).IsTree)
      fun i j hi hj => hi.1.symm.trans hj.1
  · refine (sum_eq_zero fun k hk => ite_eq_right fun hC => h ?_).le.trans (Nat.zero_le _)
    rw [hC.1]
    exact_mod_cast (mem_Ioc.1 hk).1

/-- A component that is not a tree contains at least one of the points that do not belong to
isolated trees: `ζ - ∑ τ_k ≤ n - V`. -/
theorem components_add_treePoints_le (G : SimpleGraph (Fin n)) :
    components G + treePoints G ≤ n + ∑ k ∈ Icc 1 n, treeCount k G := by
  classical
  have := Fintype.ofFinite G.ConnectedComponent
  have h1 : components G = ∑ _C : G.ConnectedComponent, 1 := by
    rw [components, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones]
  have h2 : ∑ C : G.ConnectedComponent, C.supp.ncard = n := by
    have := G.sum_connectedComponent_ncard_supp
    rwa [Nat.card_fin] at this
  have h3 : ∑ C : G.ConnectedComponent, (if (G.induce C.supp).IsTree then 1 else 0) ≤
      ∑ k ∈ Icc 1 n, treeCount k G := by
    simp only [treeCount, ncard_setOf_eq_sum_ite]
    rw [sum_comm]
    refine sum_le_sum fun C _ => ?_
    split_ifs with h
    · refine one_le_sum_ite (mem_Icc.2 ⟨one_le_ncard_supp C, ?_⟩)
        (fun k => C.supp.ncard = k ∧ (G.induce C.supp).IsTree) ⟨rfl, h⟩
      exact (single_le_sum (f := fun C : G.ConnectedComponent => C.supp.ncard)
        (fun _ _ => Nat.zero_le _) (mem_univ C)).trans h2.le
    · exact Nat.zero_le _
  have h4 : treePoints G =
      ∑ C : G.ConnectedComponent, if (G.induce C.supp).IsTree then C.supp.ncard else 0 := by
    rw [← sum_filter]
    exact (sum_ncard_supp G fun C => (G.induce C.supp).IsTree).symm
  have h5 : components G + treePoints G ≤ ∑ C : G.ConnectedComponent, C.supp.ncard +
      ∑ C : G.ConnectedComponent, if (G.induce C.supp).IsTree then 1 else 0 := by
    rw [h1, h4, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun C _ => ?_
    have := one_le_ncard_supp C
    split_ifs <;> omega
  omega

/-! ### The components that contain at least as many edges as points -/

/-- The sets of `k` pairs of points among `k` points. -/
private noncomputable def denseSets (n k : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  ((powersetCard k univ).biUnion fun A : Finset (Fin n) => powersetCard k A.sym2).filter
    (· ⊆ pairs n)

private theorem card_denseSets_le (n k : ℕ) :
    #(denseSets n k) ≤ n ^ k * ((k + 1).choose 2).choose k := by
  refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
  have h1 : ∀ A ∈ powersetCard k (univ : Finset (Fin n)),
      #(powersetCard k A.sym2) ≤ ((k + 1).choose 2).choose k := by
    intro A hA
    rw [card_powersetCard, card_sym2, (mem_powersetCard.1 hA).2]
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_pow n k)

/-- The edges of a component join its points. -/
private theorem exists_denseSet {k : ℕ} {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent)
    (h1 : C.supp.ncard = k) (h2 : k ≤ edgesOf C) : ∃ E ∈ denseSets n k,
      (E : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧ ∀ e ∈ E, ∀ v ∈ e, v ∈ C.supp := by
  classical
  let F : Set (Sym2 (Fin n)) := Sym2.map Subtype.val '' (G.induce C.supp).edgeSet
  have hF : F.ncard = edgesOf C :=
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hFG : ∀ e ∈ F, e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ C.supp := by
    rintro _ ⟨e, he, rfl⟩
    induction e with
    | _ a b =>
      refine ⟨he, fun v hv => ?_⟩
      rw [Sym2.map_mk, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      exacts [a.2, b.2]
  rw [← hF, Set.ncard_eq_toFinset_card'] at h2
  obtain ⟨E, hE, hEk⟩ := exists_subset_card_eq h2
  have hE' : ∀ e ∈ E, e ∈ F := fun e he => Set.mem_toFinset.1 (hE he)
  refine ⟨E, mem_filter.2 ⟨mem_biUnion.2 ⟨C.supp.toFinset, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [mem_powersetCard, ← Set.ncard_eq_toFinset_card']
    exact ⟨subset_univ _, h1⟩
  · refine mem_powersetCard.2 ⟨fun e he => mem_sym2_iff.2 fun v hv => ?_, hEk⟩
    exact Set.mem_toFinset.2 ((hFG e (hE' e he)).2 v hv)
  · exact fun e he => edgeSet_subset_pairs G (hFG e (hE' e he)).1
  · exact fun e he => (hFG e (hE' e he)).1
  · exact fun e he => (hFG e (hE' e he)).2

open Classical in
private theorem denseCount_le {k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin n)) :
    denseCount k G ≤ #((denseSets n k).filter fun E : Finset (Sym2 (Fin n)) =>
      (E : Set (Sym2 (Fin n))) ⊆ G.edgeSet) := by
  have h1 : ∀ C : G.ConnectedComponent, C.supp.ncard = k ∧ k ≤ edgesOf C → ∃ E ∈ denseSets n k,
      (E : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧ ∀ e ∈ E, ∀ v ∈ e, v ∈ C.supp :=
    fun C hC => exists_denseSet C hC.1 hC.2
  choose! f hf using h1
  rw [denseCount, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn f (fun C hC => ?_) ?_ (Set.toFinite _)
  · exact mem_filter.2 ⟨(hf C hC).1, (hf C hC).2.1⟩
  · intro C hC D hD hCD
    have h2 : (f C).Nonempty := by
      have := (hf C hC).1
      rw [denseSets, mem_filter, mem_biUnion] at this
      obtain ⟨⟨A, -, hA⟩, -⟩ := this
      rw [← card_pos, (mem_powersetCard.1 hA).2]
      exact hk
    obtain ⟨e, he⟩ := h2
    induction e with
    | _ a b =>
      have h3 := (hf C hC).2.2 _ he a (Sym2.mem_mk_left _ _)
      have h4 := (hf D hD).2.2 _ (hCD ▸ he) a (Sym2.mem_mk_left _ _)
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at h3 h4
      exact h3.symm.trans h4

/-- The mean number of the components of order `k` that contain at least `k` edges is at most
`C (N/n)^k`, where `C` depends only on `k`. -/
theorem mean_denseCount_le {k : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (h : N ≤ n.choose 2) :
    mean n N (fun G => (denseCount k G : ℝ)) ≤
      4 ^ k * ((k + 1).choose 2).choose k * ((N : ℝ) / n) ^ k := by
  classical
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (N : ℝ) / n.choose 2 ≤ 4 * N / (n : ℝ) ^ 2 := by
    rw [Nat.cast_choose_two, div_le_div_iff₀ (by nlinarith) (by positivity)]
    have : (n : ℝ) ^ 2 ≤ 4 * (n * (n - 1) / 2) := by nlinarith
    calc (N : ℝ) * n ^ 2 ≤ N * (4 * (n * (n - 1) / 2)) :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      _ = _ := by ring
  calc mean n N (fun G => (denseCount k G : ℝ))
      ≤ mean n N (fun G =>
          (#((denseSets n k).filter fun E : Finset (Sym2 (Fin n)) =>
            (E : Set (Sym2 (Fin n))) ⊆ G.edgeSet) : ℝ)) :=
        mean_mono fun G _ => by exact_mod_cast denseCount_le hk G
    _ = ∑ E ∈ denseSets n k, prob n N (fun G => (E : Set (Sym2 (Fin n))) ⊆ G.edgeSet) :=
        mean_card _ _
    _ ≤ ∑ _E ∈ denseSets n k, (4 * N / (n : ℝ) ^ 2) ^ k := by
        refine sum_le_sum fun E hE => ?_
        rw [denseSets, mem_filter, mem_biUnion] at hE
        obtain ⟨⟨A, -, hA⟩, hE⟩ := hE
        have := prob_subset_le (N := N) hE h
        rw [(mem_powersetCard.1 hA).2] at this
        exact this.trans (pow_le_pow_left₀ (by positivity) h1 k)
    _ ≤ (n ^ k * ((k + 1).choose 2).choose k : ℕ) * (4 * N / (n : ℝ) ^ 2) ^ k := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_denseSets_le n k) (by positivity)
    _ = 4 ^ k * ((k + 1).choose 2).choose k * ((N : ℝ) / n) ^ k := by
        have : (n : ℝ) ≠ 0 := by positivity
        push_cast
        have h2 : (4 * N / (n : ℝ) ^ 2) ^ k * (n : ℝ) ^ k = 4 ^ k * ((N : ℝ) / n) ^ k := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          field_simp
        linear_combination ((((k + 1).choose 2).choose k : ℕ) : ℝ) * h2

end Erdos1960
