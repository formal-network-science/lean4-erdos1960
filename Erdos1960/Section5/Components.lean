module

public import Erdos1960.Section3.Moments

/-! # Section 5: the points of components with one cycle, by the orders of the components

`ϑ_{n,N} = ∑ k δ_k`, where `δ_k` is the number of components with `k` points and `k` edges. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N k : ℕ}

/-- The number of the points whose component has a property is `∑ k C_k`, where `C_k` is the number
of the components with `k` points and this property. -/
theorem ncard_points_eq_sum (G : SimpleGraph (Fin n)) (Q : G.ConnectedComponent → Prop) :
    {v : Fin n | Q (G.connectedComponentMk v)}.ncard =
      ∑ k ∈ Icc 1 n, k * {C : G.ConnectedComponent | C.supp.ncard = k ∧ Q C}.ncard := by
  classical
  have hfin : Finite G.ConnectedComponent := Quot.finite _
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have h1 : {v : Fin n | Q (G.connectedComponentMk v)}.ncard =
      ∑ C : G.ConnectedComponent with Q C, C.supp.ncard := by
    have h2 : {v : Fin n | Q (G.connectedComponentMk v)}.ncard =
        #{v : Fin n | Q (G.connectedComponentMk v)} := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
    rw [h2, card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
      (t := {C : G.ConnectedComponent | Q C}) fun v hv => by simpa using hv]
    refine sum_congr rfl fun C hC => ?_
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      SimpleGraph.ConnectedComponent.mem_supp_iff, and_iff_right_iff_imp]
    rintro rfl
    simpa using hC
  have h3 : ∀ C : G.ConnectedComponent, C.supp.ncard ∈ Icc 1 n := by
    intro C
    refine mem_Icc.2 ⟨(Set.ncard_pos (Set.toFinite _)).2 C.nonempty_supp, ?_⟩
    have := Set.ncard_le_ncard (Set.subset_univ C.supp) (Set.toFinite _)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  rw [h1, ← sum_fiberwise_of_maps_to (g := fun C : G.ConnectedComponent => C.supp.ncard)
    (t := Icc 1 n) fun C _ => h3 C]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl fun C hC => (mem_filter.1 hC).2, sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext C
  simp [and_comm]

/-- A graph with less than `3` points has fewer edges than points. -/
theorem componentCount_self_eq_zero (hk : k < 3) (hk1 : 1 ≤ k) (G : SimpleGraph (Fin n)) :
    componentCount k k G = 0 := by
  classical
  rw [componentCount, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  rintro C ⟨h1, h2⟩
  have h3 : (G.induce C.supp).edgeSet.ncard ≤ (Nat.card C.supp).choose 2 := by
    rw [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card']
    exact SimpleGraph.card_edgeFinset_le_card_choose_two
  rw [Nat.card_coe_set_eq, h1] at h3
  rw [edgesOf] at h2
  rw [h2] at h3
  interval_cases k <;> simp at h3

/-- There is no component with more than `n` points. -/
theorem componentCount_eq_zero_of_lt {l : ℕ} (hk : n < k) (G : SimpleGraph (Fin n)) :
    componentCount k l G = 0 := by
  rw [componentCount, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  rintro C ⟨h1, -⟩
  have := Set.ncard_le_ncard (Set.subset_univ C.supp) (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

theorem mean_componentCount_eq_zero {l : ℕ} (hk : n < k) :
    mean n N (fun G => (componentCount k l G : ℝ)) = 0 := by
  simp_rw [componentCount_eq_zero_of_lt hk]
  simp [mean]

/-- `ϑ_{n,N} = ∑ k δ_k`. -/
theorem unicyclicPoints_eq (G : SimpleGraph (Fin n)) :
    unicyclicPoints G = ∑ k ∈ Icc 3 n, k * componentCount k k G := by
  have h1 := ncard_points_eq_sum G fun C => edgesOf C = C.supp.ncard
  have h2 : ∀ k, {C : G.ConnectedComponent | C.supp.ncard = k ∧ edgesOf C = C.supp.ncard}.ncard =
      componentCount k k G := by
    intro k
    rw [componentCount]
    congr 1
    ext C
    exact ⟨fun h => ⟨h.1, h.2.trans h.1⟩, fun h => ⟨h.1, h.2.trans h.1.symm⟩⟩
  simp only [h2] at h1
  rw [unicyclicPoints, h1]
  refine (sum_subset (Icc_subset_Icc (by norm_num) le_rfl) fun k hk hk' => ?_).symm
  simp only [mem_Icc] at hk hk'
  rw [componentCount_self_eq_zero (by omega) hk.1, mul_zero]

/-- `M(ϑ_{n,N}) = ∑ k M(δ_k)`. -/
theorem mean_unicyclicPoints_eq (n N : ℕ) : mean n N (fun G => (unicyclicPoints G : ℝ)) =
    ∑ k ∈ Icc 3 n, k * mean n N fun G => (componentCount k k G : ℝ) := by
  simp_rw [← mean_const_mul]
  rw [← mean_sum]
  refine mean_congr fun G _ => ?_
  rw [unicyclicPoints_eq]
  push_cast
  rfl

/-- A tree has one edge less than points. -/
theorem edgesOf_add_one_eq {G : SimpleGraph (Fin n)} {C : G.ConnectedComponent}
    (h : (G.induce C.supp).IsTree) : edgesOf C + 1 = C.supp.ncard := by
  have h1 := (SimpleGraph.isTree_iff_connected_and_card.1 h).2
  rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h1

/-- The points of trees and the points of components with one cycle are different. -/
theorem treePoints_add_unicyclicPoints_le (G : SimpleGraph (Fin n)) :
    treePoints G + unicyclicPoints G ≤ n := by
  rw [treePoints, unicyclicPoints, ← Set.ncard_union_eq (Set.disjoint_left.2 fun v hv hv' => ?_)
    (Set.toFinite _) (Set.toFinite _)]
  · refine (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · have h1 := edgesOf_add_one_eq hv
    have h2 : edgesOf _ = _ := hv'
    omega

end Erdos1960
