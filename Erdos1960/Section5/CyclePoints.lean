module

public import Erdos1960.Section3.Moments
public import Erdos1960.Section3.Regular
public import Erdos1960.Section5.Subcycles

/-! # Section 5: the points that belong to cycles

The number `H*_{n,N}` of the points that belong to some cycle is at most `∑ k γ_k`, and the
difference comes from the pairs of cycles with a common point. The mean number of the pairs of such
cycles of bounded orders tends to `0`, because two of them have together more edges than points. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset
open SimpleGraph (cycleGraph)

variable {n N k : ℕ}

/-- The cycles of an order at most `K` in the complete graph on `n` points. -/
def cyclesTo (K n : ℕ) : Set (⊤ : SimpleGraph (Fin n)).Subgraph :=
  {S | IsCycleIn S ∧ S.verts.ncard ≤ K}

/-- The cycles of an order at most `K` whose edges are edges of `G`. -/
noncomputable def cyclesToIn (K : ℕ) (G : SimpleGraph (Fin n)) :
    Finset (⊤ : SimpleGraph (Fin n)).Subgraph :=
  (Set.toFinite {S ∈ cyclesTo K n | S.edgeSet ⊆ G.edgeSet}).toFinset

theorem mem_cyclesToIn {K : ℕ} {G : SimpleGraph (Fin n)} {S : (⊤ : SimpleGraph (Fin n)).Subgraph} :
    S ∈ cyclesToIn K G ↔ (IsCycleIn S ∧ S.verts.ncard ≤ K) ∧ S.edgeSet ⊆ G.edgeSet := by
  simp [cyclesToIn, cyclesTo]

/-- The points of a subgraph. -/
noncomputable def vertsFinset (S : (⊤ : SimpleGraph (Fin n)).Subgraph) : Finset (Fin n) :=
  (Set.toFinite S.verts).toFinset

theorem mem_vertsFinset {S : (⊤ : SimpleGraph (Fin n)).Subgraph} {v : Fin n} :
    v ∈ vertsFinset S ↔ v ∈ S.verts := by simp [vertsFinset]

theorem card_vertsFinset (S : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    #(vertsFinset S) = S.verts.ncard := (Set.ncard_eq_toFinset_card _ _).symm

theorem IsCycleIn.order {V : Type*} {G : SimpleGraph V} {H : G.Subgraph} (h : IsCycleIn H) :
    3 ≤ H.verts.ncard ∧ Nonempty (cycleGraph H.verts.ncard ≃g H.coe) := by
  obtain ⟨k, hk, ⟨φ⟩⟩ := h
  have := Nat.card_congr φ.toEquiv
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at this
  rw [← this]
  exact ⟨hk, ⟨φ⟩⟩

/-- The points that belong to a cycle are the points of the cycles of all orders. -/
theorem cyclePoints_eq_card [DecidableEq (Fin n)] (G : SimpleGraph (Fin n)) :
    cyclePoints G = #((cyclesToIn n G).biUnion vertsFinset) := by
  rw [cyclePoints, ← Set.ncard_coe_finset]
  congr 1
  ext v
  rw [Set.mem_ofPred_eq, exists_isCycle_iff, mem_coe, mem_biUnion]
  constructor
  · rintro ⟨H, hH, hv⟩
    refine ⟨inComplete H, mem_cyclesToIn.2 ⟨⟨hH, ?_⟩, ?_⟩, mem_vertsFinset.2 hv⟩
    · have h1 := Set.ncard_le_ncard (Set.subset_univ (inComplete H).verts) (Set.toFinite _)
      rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    · rw [edgeSet_inComplete]; exact H.edgeSet_subset
  · rintro ⟨S, hS, hv⟩
    obtain ⟨⟨h1, -⟩, h2⟩ := mem_cyclesToIn.1 hS
    have h3 : S ∈ Set.range (inComplete : G.Subgraph → _) := by
      rw [range_inComplete]; exact h2
    obtain ⟨H, rfl⟩ := h3
    exact ⟨H, h1, mem_vertsFinset.1 hv⟩

/-- `∑ k γ_k` over the orders `k ≤ K` counts the points of the cycles of order at most `K`. -/
theorem sum_mul_cycleCount_eq (K : ℕ) (G : SimpleGraph (Fin n)) :
    ∑ k ∈ Icc 3 K, k * cycleCount k G = ∑ S ∈ cyclesToIn K G, #(vertsFinset S) := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun S => #(vertsFinset S)) (t := Icc 3 K) fun S hS => by
    obtain ⟨⟨h1, h2⟩, -⟩ := mem_cyclesToIn.1 hS
    rw [card_vertsFinset, mem_Icc]
    exact ⟨h1.order.1, h2⟩]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_congr rfl fun S hS => (mem_filter.1 hS).2, sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [cycleCount_eq, ← Set.ncard_coe_finset]
  congr 1
  ext S
  simp only [coe_filter, mem_cyclesToIn, card_vertsFinset, Set.mem_ofPred_eq]
  rw [mem_Icc] at hk
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨⟨k, hk.1, h2⟩, h1.trans_le hk.2⟩, h3⟩ |> fun h => ⟨h, h1⟩
  · rintro ⟨⟨⟨h1, -⟩, h2⟩, h3⟩
    exact ⟨⟨h3, h3 ▸ h1.order.2⟩, h2⟩

/-- `H*_{n,N} ≤ ∑ k γ_k`. -/
theorem cyclePoints_le (G : SimpleGraph (Fin n)) :
    cyclePoints G ≤ ∑ k ∈ Icc 3 n, k * cycleCount k G := by
  classical
  rw [cyclePoints_eq_card, sum_mul_cycleCount_eq]
  exact card_biUnion_le

/-- The sum of the numbers of elements of some sets of at most `K` elements, against the number of
elements of the union. -/
private theorem sum_card_le {ι α : Type*} [DecidableEq ι] [DecidableEq α] {K : ℕ}
    (V : ι → Finset α) (A : Finset ι) (hK : ∀ i ∈ A, #(V i) ≤ K) :
    ∑ i ∈ A, #(V i) ≤ #(A.biUnion V) +
      K * #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ Disjoint (V p.1) (V p.2)} := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    have h1 := ih fun j hj => hK j (mem_insert_of_mem hj)
    have hsub : ({p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ Disjoint (V p.1) (V p.2)} : Finset (ι × ι)) ⊆
        {p ∈ insert i A ×ˢ insert i A | p.1 ≠ p.2 ∧ ¬ Disjoint (V p.1) (V p.2)} := by
      intro p hp
      simp only [mem_filter, mem_product] at hp ⊢
      exact ⟨⟨mem_insert_of_mem hp.1.1, mem_insert_of_mem hp.1.2⟩, hp.2⟩
    rw [sum_insert hi, biUnion_insert]
    by_cases hd : Disjoint (V i) (A.biUnion V)
    · rw [card_union_of_disjoint hd]
      have h2 := Nat.mul_le_mul_left K (card_le_card hsub)
      omega
    · rw [disjoint_biUnion_right] at hd
      push Not at hd
      obtain ⟨j, hj, hij⟩ := hd
      have h2 : #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ Disjoint (V p.1) (V p.2)} <
          #{p ∈ insert i A ×ˢ insert i A | p.1 ≠ p.2 ∧ ¬ Disjoint (V p.1) (V p.2)} := by
        refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hi ?_⟩)
        have h3 : (i, j) ∈ ({p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ¬ Disjoint (V p.1) (V p.2)} :
            Finset (ι × ι)) := by
          rw [h]
          simp only [mem_filter, mem_product]
          exact ⟨⟨mem_insert_self _ _, mem_insert_of_mem hj⟩, fun h => hi (h ▸ hj), hij⟩
        exact (mem_product.1 (mem_filter.1 h3).1).1
      have h4 := Nat.mul_le_mul_left K (Nat.succ_le_of_lt h2)
      have h5 := hK i (mem_insert_self _ _)
      have h6 : #(A.biUnion V) ≤ #(V i ∪ A.biUnion V) := card_le_card subset_union_right
      rw [Nat.succ_eq_add_one, mul_add, mul_one] at h4
      omega

/-- The ordered pairs of different cycles of order at most `K` that have a common point. -/
noncomputable def meetingPairs (K n : ℕ) : Finset (Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph) :=
  (Set.toFinite {S | (∀ i, S i ∈ cyclesTo K n) ∧ S 0 ≠ S 1 ∧
    ¬ Disjoint (S 0).verts (S 1).verts}).toFinset

theorem mem_meetingPairs {K : ℕ} {S : Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph} :
    S ∈ meetingPairs K n ↔ (∀ i, S i ∈ cyclesTo K n) ∧ S 0 ≠ S 1 ∧
      ¬ Disjoint (S 0).verts (S 1).verts := by simp [meetingPairs]

open Classical in
/-- `∑ k γ_k` over `k ≤ K` is at most the number of the points that belong to cycles, and `K` times
the number of the pairs of cycles of these orders with a common point. -/
theorem sum_mul_cycleCount_le {K : ℕ} (hK : K ≤ n) (G : SimpleGraph (Fin n)) :
    ∑ k ∈ Icc 3 K, k * cycleCount k G ≤ cyclePoints G +
      K * #{S ∈ meetingPairs K n | ∀ i ∈ (univ : Finset (Fin 2)), (S i).edgeSet ⊆ G.edgeSet} := by
  rw [sum_mul_cycleCount_eq, cyclePoints_eq_card]
  refine (sum_card_le (K := K) vertsFinset _ fun S hS => ?_).trans
    (add_le_add (card_le_card ?_) (Nat.mul_le_mul_left _ ?_))
  · rw [card_vertsFinset]; exact (mem_cyclesToIn.1 hS).1.2
  · refine biUnion_subset_biUnion_of_subset_left _ fun S hS => ?_
    rw [mem_cyclesToIn] at hS ⊢
    exact ⟨⟨hS.1.1, hS.1.2.trans hK⟩, hS.2⟩
  · refine card_le_card_of_injOn (fun p => ![p.1, p.2]) (fun p hp => ?_) ?_
    · simp only [coe_filter, mem_product, mem_cyclesToIn, Set.mem_ofPred_eq] at hp
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hp
      refine mem_coe.2 (mem_filter.2 ⟨mem_meetingPairs.2 ⟨?_, h5, fun h => h6 ?_⟩, ?_⟩)
      · intro i
        fin_cases i
        · exact h1
        · exact h3
      · rw [Finset.disjoint_left]
        intro v hv hv'
        exact Set.disjoint_left.1 h (mem_vertsFinset.1 hv) (mem_vertsFinset.1 hv')
      · intro i _
        fin_cases i
        · exact h2
        · exact h4
    · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
      exact Prod.ext (congrFun h 0) (congrFun h 1)

/-- For `N ~ cn` the mean degree `n N / binom(n, 2)` tends to `2c`. -/
theorem tendsto_mul_edgeDensity {c : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ((N n : ℝ) / n.choose 2)) atTop (𝓝 (2 * c)) := by
  have h2 := (tendsto_two_mul_div hN).div (tendsto_const_nhds.sub
    (tendsto_natCast_div_atTop tendsto_id 1)) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  rw [sub_zero, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (n : ℝ) - 1 ≠ 0 := by linarith
  simp only [Pi.div_apply, id]
  rw [Nat.cast_choose_two, one_sub_div (by linarith)]
  field_simp

open Classical in
/-- For `N ~ cn` the mean number of the pairs of cycles of order at most `K` with a common point
tends to `0`. -/
theorem tendsto_mean_meetingPairs {c : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (K : ℕ) :
    Tendsto (fun n => mean n (N n) fun G => (#{S ∈ meetingPairs K n |
      ∀ i ∈ (univ : Finset (Fin 2)), (S i).edgeSet ⊆ G.edgeSet} : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := sum_overlapping_le 2 K 2
  have h1 := tendsto_mul_edgeDensity hN
  have hp : Tendsto (fun n => (N n : ℝ) / n.choose 2) atTop (𝓝 0) := by
    have h2 := h1.mul (tendsto_natCast_div_atTop tendsto_id 1)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [id]
    field_simp
  have hB : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * ((N n : ℝ) / n.choose 2) ^ 2 ≤ (2 * c) ^ 2 + 1 := by
    filter_upwards [(h1.pow 2).eventually_le_const (lt_add_one _)] with n hn
    rwa [mul_pow] at hn
  refine squeeze_zero' (.of_forall fun n => mean_nonneg fun _ _ => Nat.cast_nonneg _) ?_
    (tendsto_overlapping hp hB C (2 * K + 1))
  filter_upwards [admissible_of_tendsto_div hN] with n hn
  have h3 : mean n (N n) (fun G => (#{S ∈ meetingPairs K n |
      ∀ i ∈ (univ : Finset (Fin 2)), (S i).edgeSet ⊆ G.edgeSet} : ℝ)) =
        ∑ S ∈ meetingPairs K n, edgeProb n (N n) (unionEdges univ S).ncard := by
    simp_rw [← prob_forall_edgeSet_subset, prob_eq_mean, ← mean_sum]
    exact mean_congr fun G _ => by convert (sum_boole _ _).symm
  rw [h3]
  refine hC n (N n) hn _ fun S hS => ?_
  obtain ⟨h4, h5, h6⟩ := mem_meetingPairs.1 hS
  refine ⟨fun i => ?_, 0, 1, h5, h6⟩
  obtain ⟨h7, h8⟩ := h4 i
  have h9 := mem_regularSubgraphs_of_iso (connected_cycleGraph h7.order.1)
    (ncard_neighborSet_cycleGraph h7.order.1) h7.order.2 rfl
  exact ⟨h9.1, h9.2.1, h8⟩

end Erdos1960
