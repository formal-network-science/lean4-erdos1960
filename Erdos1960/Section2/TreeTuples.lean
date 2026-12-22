module

public import Erdos1960.Section2.Moments

/-! # Section 2: isolated trees of several orders

The number of the tuples of trees of given orders without common points, the numbers of points that
belong to isolated trees of an order, and the pairs of isolated trees of two orders. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N : ℕ}

/-- The mean number of isolated trees of order `k`, with a falling factorial. -/
theorem mean_treeCount_eq_descFactorial {k : ℕ} (hk : 1 ≤ k) :
    mean n N (fun G => (treeCount k G : ℝ)) =
      (k : ℝ) ^ (k - 2) / k.factorial * n.descFactorial k * isoProb n N k (k - 1) := by
  have h := mean_choose_treeCount_eq_isoProb (n := n) (N := N) hk 1
  simpa only [Nat.choose_one_right, one_mul, pow_one, Nat.factorial_one, Nat.cast_one,
    div_one] using h

/-- The components of `G` with a property, weighted by their numbers of points: the number of the
points that belong to such components. -/
theorem sum_ncard_supp (G : SimpleGraph (Fin n)) [Fintype G.ConnectedComponent]
    (P : G.ConnectedComponent → Prop) [DecidablePred P] :
    ∑ C : G.ConnectedComponent with P C, C.supp.ncard =
      {v : Fin n | P (G.connectedComponentMk v)}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card', card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
    (t := univ.filter P) (by intro v hv; simpa using hv)]
  refine sum_congr rfl fun C hC => ?_
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext v
  simp only [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff, mem_filter,
    Set.mem_ofPred_eq]
  constructor
  · rintro rfl; exact ⟨(mem_filter.1 hC).2, rfl⟩
  · exact fun h => h.2

/-- The isolated trees of order `k` have `k τ_k ≤ n` points. -/
theorem mul_treeCount_le (k : ℕ) (G : SimpleGraph (Fin n)) : k * treeCount k G ≤ n := by
  classical
  have h := sum_ncard_supp G fun C => C.supp.ncard = k ∧ (G.induce C.supp).IsTree
  rw [sum_congr rfl fun C hC => (mem_filter.1 hC).2.1, sum_const, smul_eq_mul] at h
  rw [treeCount, Set.ncard_eq_toFinset_card', mul_comm]
  calc _ = _ := by congr 2; ext C; simp
    _ = _ := h
    _ ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = n := by simp [Set.ncard_univ]

/-- `k M(τ_k) ≤ n`. -/
theorem mul_mean_treeCount_le (n N k : ℕ) :
    k * mean n N (fun G => (treeCount k G : ℝ)) ≤ n := by
  rcases lt_or_ge (n.choose 2) N with h | h
  · have : mean n N (fun G => (treeCount k G : ℝ)) = 0 := by
      rw [mean, card_graphs, Nat.choose_eq_zero_of_lt h]; simp
    rw [this]; simp
  · rw [← mean_const_mul]
    refine (mean_mono (Y := fun _ => (n : ℝ)) fun G _ => ?_).trans_eq (mean_const h _)
    exact_mod_cast mul_treeCount_le k G

theorem mean_treeCount_le_points {k : ℕ} (hk : 1 ≤ k) (n N : ℕ) :
    mean n N (fun G => (treeCount k G : ℝ)) ≤ n := by
  have h1 := mul_mean_treeCount_le n N k
  have h2 : 0 ≤ mean n N (fun G => (treeCount k G : ℝ)) := mean_nonneg fun _ _ => Nat.cast_nonneg _
  have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- There is no tree with more than `n` points. -/
theorem treeCount_eq_zero_of_lt {k : ℕ} (h : n < k) (G : SimpleGraph (Fin n)) :
    treeCount k G = 0 := by
  have := mul_treeCount_le k G
  by_contra h0
  have := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero h0)
  omega

theorem mean_treeCount_eq_zero_of_lt {k : ℕ} (h : n < k) (N : ℕ) :
    mean n N (fun G => (treeCount k G : ℝ)) = 0 := by
  simp [mean, treeCount_eq_zero_of_lt h]

/-- The number of the tuples of trees of the orders `κ i` without common points. -/
theorem card_treeTuples {r : ℕ} (κ : Fin r → ℕ) (hκ : ∀ i, 1 ≤ κ i) :
    ({S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph | (∀ i, S i ∈ trees (κ i) n) ∧
      Pairwise fun i j => Disjoint (S i).verts (S j).verts}.ncard : ℝ) =
      n.descFactorial (∑ i, κ i) * ∏ i, (κ i : ℝ) ^ (κ i - 2) / (κ i).factorial := by
  have h := ncard_disjoint_tuples (n := n) (fun _ {V} (G : SimpleGraph V) => G.IsTree)
    (fun _ {_ _ _ _} φ h => φ.isTree_iff.1 h) κ univ
  simp only [External.Cayley1889.card_trees (hκ _), card_univ, Fintype.card_fin] at h
  have h1 : {S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph |
      (∀ i, (S i).verts ⊆ (univ : Finset (Fin n)) ∧ (S i).verts.ncard = κ i ∧ (S i).coe.IsTree) ∧
        Pairwise fun i j => Disjoint (S i).verts (S j).verts} =
      {S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph | (∀ i, S i ∈ trees (κ i) n) ∧
        Pairwise fun i j => Disjoint (S i).verts (S j).verts} := by
    ext S
    simp only [trees, Set.mem_ofPred_eq, coe_univ, Set.subset_univ, true_and]
    exact and_congr_left fun _ => forall_congr' fun i => and_comm
  rw [h1] at h
  have h2 : (∏ i, ((κ i).factorial : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by positivity
  rw [prod_div_distrib, mul_div_assoc', eq_div_iff h2]
  exact_mod_cast h

/-- The pairs of isolated trees of two different orders have no common points. -/
theorem treeCount_mul_treeCount {j k : ℕ} (hjk : j ≠ k) (G : SimpleGraph (Fin n)) :
    treeCount j G * treeCount k G =
      {S : Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph | ((S 0 ∈ trees j n ∧ S 1 ∈ trees k n) ∧
        Disjoint (S 0).verts (S 1).verts) ∧ ∀ i, IsIsolated (S i) G}.ncard := by
  rw [treeCount_eq, treeCount_eq, ← Set.ncard_prod,
    ← Set.ncard_image_of_injective _ (f := fun p : (⊤ : SimpleGraph (Fin n)).Subgraph ×
      (⊤ : SimpleGraph (Fin n)).Subgraph => (![p.1, p.2] : Fin 2 → _)) (by
        rintro ⟨a, b⟩ ⟨c, d⟩ h
        exact Prod.ext (congrFun h 0) (congrFun h 1))]
  congr 1
  ext S
  simp only [Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨S₁, S₂, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    refine ⟨⟨⟨h1, h3⟩, ?_⟩, Fin.forall_fin_two.2 ⟨h2, h4⟩⟩
    by_contra h5
    have := h2.eq_of_not_disjoint h4 h1.1.connected h3.1.connected h5
    exact hjk (by rw [← h1.2, ← h3.2, this])
  · rintro ⟨⟨⟨h1, h3⟩, -⟩, h⟩
    exact ⟨S 0, S 1, ⟨⟨h1, h 0⟩, h3, h 1⟩, by funext i; fin_cases i <;> rfl⟩

end Erdos1960
