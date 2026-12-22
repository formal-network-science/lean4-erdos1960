module

public import Erdos1960.Section5.Components
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Set.Card.Arithmetic

/-! # Section 5: the components with more edges than points

The mean number of the points of components with `k` points and more than `k` edges, by the number
`2^{binom(k, 2)}` of all graphs with `k` labelled points. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N k : ℕ}

/-- Two sets of `k` and of `n - k` points have together no more pairs than their union. -/
private theorem choose_two_add_le (hk : k ≤ n) :
    (n - k).choose 2 + k.choose 2 ≤ n.choose 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  have : (((m.choose 2 + k.choose 2 : ℕ)) : ℝ) ≤ (((k + m).choose 2 : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) ≤ (k : ℝ) * m := by positivity
    rw [Nat.cast_add, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast
    nlinarith
  exact_mod_cast this

/-- The probability that a subgraph is isolated is at most the probability that the graph contains
it. -/
theorem isoProb_le_edgeProb {v e : ℕ} (h : (n - v).choose 2 + e ≤ n.choose 2) :
    isoProb n N v e ≤ edgeProb n N e := by
  rw [isoProb, edgeProb]
  split_ifs
  · gcongr
    omega
  · exact le_rfl

/-- `n^k p^{k+1} 2^{binom(k, 2)} / k!`, with `p = N / binom(n, 2)`, is an upper bound of the mean
number of the components with `k` points and more than `k` edges. -/
theorem sum_mean_componentCount_le (h : N ≤ n.choose 2) (hk : k ≤ n) :
    ∑ l ∈ Icc (k + 1) (k.choose 2), mean n N (fun G => (componentCount k l G : ℝ)) ≤
      2 ^ k.choose 2 / k.factorial * ((n : ℝ) ^ k * ((N : ℝ) / n.choose 2) ^ (k + 1)) := by
  set p : ℝ := (N : ℝ) / n.choose 2 with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)
  have h1 : ∀ l ∈ Icc (k + 1) (k.choose 2), mean n N (fun G => (componentCount k l G : ℝ)) ≤
      ((k.choose 2).choose l : ℝ) * (1 / k.factorial * ((n : ℝ) ^ k * p ^ (k + 1))) := by
    intro l hl
    rw [mem_Icc] at hl
    have h2 := mean_descFactorial_componentCount (n := n) (N := N) k l 1
    simp only [Nat.descFactorial_one, pow_one, one_mul] at h2
    have h3 : ({H : SimpleGraph (Fin k) | H.Connected ∧ H.edgeSet.ncard = l}.ncard : ℝ) ≤
        (k.choose 2).choose l := by
      rw [← card_graphs, ← Set.ncard_coe_finset]
      refine Nat.cast_le.2 (Set.ncard_le_ncard (fun H hH => ?_) (Set.toFinite _))
      simpa [graphs] using hH.2
    have h4 : isoProb n N k l ≤ p ^ (k + 1) :=
      (isoProb_le_edgeProb ((Nat.add_le_add_left hl.2 _).trans (choose_two_add_le hk))).trans
        ((edgeProb_le h l).trans (pow_le_pow_of_le_one hp0 hp1 hl.1))
    have h5 : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by
      exact_mod_cast Nat.descFactorial_le_pow n k
    rw [h2]
    calc _ ≤ ((k.choose 2).choose l / k.factorial : ℝ) * (n : ℝ) ^ k * p ^ (k + 1) := by
          have := isoProb_nonneg n N k l
          gcongr
      _ = _ := by ring
  have h2 : ∑ l ∈ range (k.choose 2 + 1), ((k.choose 2).choose l : ℝ) = 2 ^ k.choose 2 := by
    exact_mod_cast Nat.sum_range_choose _
  have h3 : ∑ l ∈ Icc (k + 1) (k.choose 2), ((k.choose 2).choose l : ℝ) ≤ 2 ^ k.choose 2 := by
    rw [← h2]
    refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun _ _ _ => Nat.cast_nonneg _
    simp only [mem_Icc, mem_range] at hl ⊢
    omega
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul]
  calc _ ≤ (2 : ℝ) ^ k.choose 2 * (1 / k.factorial * ((n : ℝ) ^ k * p ^ (k + 1))) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

/-- The number of the components with `k` points and more than `k` edges. -/
theorem ncard_complex_le (G : SimpleGraph (Fin n)) (Q : G.ConnectedComponent → Prop)
    (hQ : ∀ C, Q C → C.supp.ncard < edgesOf C) :
    {C : G.ConnectedComponent | C.supp.ncard = k ∧ Q C}.ncard ≤
      ∑ l ∈ Icc (k + 1) (k.choose 2), componentCount k l G := by
  classical
  have hfin : Finite G.ConnectedComponent := Quot.finite _
  have hsub : {C : G.ConnectedComponent | C.supp.ncard = k ∧ Q C} ⊆
      ⋃ l ∈ Icc (k + 1) (k.choose 2), {C : G.ConnectedComponent | C.supp.ncard = k ∧
        edgesOf C = l} := by
    rintro C ⟨h1, h2⟩
    refine Set.mem_iUnion₂.2 ⟨edgesOf C, mem_Icc.2 ⟨h1 ▸ hQ C h2, ?_⟩, h1, rfl⟩
    have h3 : (G.induce C.supp).edgeSet.ncard ≤ (Nat.card C.supp).choose 2 := by
      rw [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card']
      exact SimpleGraph.card_edgeFinset_le_card_choose_two
    rwa [Nat.card_coe_set_eq, h1] at h3
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (set_ncard_biUnion_le _ _)

/-- The points of trees and the points of a component that is not a tree are different. -/
theorem treePoints_add_ncard_supp_le {G : SimpleGraph (Fin n)} {C : G.ConnectedComponent}
    (hC : ¬ (G.induce C.supp).IsTree) : treePoints G + C.supp.ncard ≤ n := by
  rw [treePoints, ← Set.ncard_union_eq (Set.disjoint_left.2 fun v hv hv' => ?_)
    (Set.toFinite _) (Set.toFinite _)]
  · refine (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv'
    subst hv'
    exact hC hv

/-- A component that is not a tree has at least as many edges as points. -/
theorem ncard_supp_le_edgesOf {G : SimpleGraph (Fin n)} {C : G.ConnectedComponent}
    (hC : ¬ (G.induce C.supp).IsTree) : C.supp.ncard ≤ edgesOf C := by
  have h1 : (G.induce C.supp).Connected := C.connected_toSimpleGraph
  have h2 := h1.card_vert_le_card_edgeSet_add_one
  by_contra h3
  refine hC (SimpleGraph.isTree_iff_connected_and_card.2 ⟨h1, ?_⟩)
  rw [Nat.card_coe_set_eq] at h2 ⊢
  rw [Nat.card_coe_set_eq] at h2 ⊢
  rw [edgesOf] at h3
  omega

end Erdos1960
