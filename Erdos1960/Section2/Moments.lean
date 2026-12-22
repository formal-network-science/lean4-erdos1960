module

public import Erdos1960.Model.Isolated
public import Erdos1960.External.Cayley1889.Trees
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-! # Section 2: the moments of the number of isolated trees

The probability that given trees are isolated subgraphs of `Γ_{n,N}`, and the binomial moments of
the number `τ_k` of isolated trees of order `k`: the formulas (2.13) to (2.18). -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset

variable {n N k r : ℕ}

/-- `τ_k = ∑ ε(S)`: the number of components that are trees of order `k` is the number of the trees
of `T_k^{(n)}` that are isolated subgraphs. -/
theorem treeCount_eq (k : ℕ) (G : SimpleGraph (Fin n)) :
    treeCount k G = {S ∈ trees k n | IsIsolated S G}.ncard := by
  have h1 : {C : G.ConnectedComponent | C.supp.ncard = k ∧ (G.induce C.supp).IsTree} =
      {C : G.ConnectedComponent | (compSubgraph C).verts.ncard = k ∧
        (compSubgraph C).coe.IsTree} := by
    ext C
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, compSubgraph_coe]
    rfl
  rw [treeCount, h1, ncard_components fun S => S.verts.ncard = k ∧ S.coe.IsTree]
  congr 1
  ext S
  simp only [trees, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨⟨h.1.2.2, h.1.2.1⟩, h.2⟩, fun h => ⟨⟨h.1.1.connected, h.1.2, h.1.1⟩, h.2⟩⟩

/-- The number of trees of order `k` on `n` points, by Cayley's formula. -/
theorem ncard_trees (hk : 1 ≤ k) : (trees k n).ncard = n.choose k * k ^ (k - 2) := by
  rw [← External.Cayley1889.card_trees hk, ← ncard_subgraphs (fun G => G.IsTree)
    (fun φ h => φ.isTree_iff.1 h) n k]
  congr 1
  ext S
  exact and_comm

/-- A tree of order `k` has `k - 1` edges. -/
theorem ncard_edgeSet_of_mem_trees {S : (⊤ : SimpleGraph (Fin n)).Subgraph} (h : S ∈ trees k n) :
    S.edgeSet.ncard = k - 1 := by
  have h1 := (SimpleGraph.isTree_iff_connected_and_card.1 h.1).2
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ncard_edgeSet_coe, h.2] at h1
  omega

/-- **(2.14)** (`eq:2.14:exact`), the exact value; (2.13) is the case `r = 1`. The probability that
`r` given trees of order `k`, pairwise without common points, are isolated subgraphs. -/
theorem equation2_14_exact (hk : 1 ≤ k) (h : N ≤ n.choose 2) (hr : r * (k - 1) ≤ N)
    (S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph) (hS : ∀ i, S i ∈ trees k n)
    (hdisj : Pairwise fun i j => Disjoint (S i).verts (S j).verts) :
    prob n N (fun G => ∀ i, IsIsolated (S i) G) =
      (((n - r * k).choose 2).choose (N - r * (k - 1)) : ℝ) / (n.choose 2).choose N := by
  have h1 := prob_forall_isIsolated (N := N) univ S fun i _ j _ hij => hdisj hij
  have h2 : ∀ i, (S i).edgeSet.ncard = k - 1 := fun i => ncard_edgeSet_of_mem_trees (hS i)
  simp only [mem_univ, true_implies, h2, fun i => (hS i).2, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at h1
  rw [h1, isoProb, ite_eq_left hr]

/-- **(2.15)** (`eq:2.15`). Two different trees with a common point are not both isolated. -/
theorem equation2_15 {S₁ S₂ : (⊤ : SimpleGraph (Fin n)).Subgraph} (h₁ : S₁ ∈ trees k n)
    (h₂ : S₂ ∈ trees k n) (hne : S₁ ≠ S₂) (h : ¬ Disjoint S₁.verts S₂.verts)
    (G : SimpleGraph (Fin n)) : ¬ (IsIsolated S₁ G ∧ IsIsolated S₂ G) := by
  exact fun hi => hne (hi.1.eq_of_not_disjoint hi.2 h₁.1.connected h₂.1.connected h)

/-- The binomial moments of `τ_k`, with the probability that `r` trees are isolated. -/
theorem mean_choose_treeCount_eq_isoProb (hk : 1 ≤ k) (r : ℕ) :
    mean n N (fun G => ((treeCount k G).choose r : ℝ)) =
      ((k : ℝ) ^ (k - 2) / k.factorial) ^ r / r.factorial * n.descFactorial (r * k) *
        isoProb n N (r * k) (r * (k - 1)) := by
  have h1 := mean_descFactorial_type (n := n) (N := N) (k := k) (l := k - 1) (fun G => G.IsTree)
    (fun φ h => φ.isTree_iff.1 h) (fun h => h.connected) (fun h => by
      classical
      have := h.card_edgeFinset
      rw [Fintype.card_fin, ← SimpleGraph.coe_edgeFinset] at *
      rw [Set.ncard_coe_finset]; omega) r
  have h2 : ∀ G : SimpleGraph (Fin n), {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
      (S.verts.ncard = k ∧ S.coe.IsTree) ∧ IsIsolated S G}.ncard = treeCount k G := fun G => by
    rw [treeCount_eq]
    congr 1
    ext S
    exact and_congr_left fun _ => and_comm
  simp_rw [h2] at h1
  rw [External.Cayley1889.card_trees hk] at h1
  have hr : (r.factorial : ℝ) ≠ 0 := by positivity
  calc mean n N (fun G => ((treeCount k G).choose r : ℝ))
      = mean n N (fun G => 1 / r.factorial * ((treeCount k G).descFactorial r : ℝ)) :=
        mean_congr fun G _ => by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; field_simp
    _ = _ := by rw [mean_const_mul, h1]; push_cast; ring

/-- The binomial moments of `τ_k`: the sum over the `r`-tuples of trees, in closed form. -/
theorem mean_choose_treeCount (hk : 1 ≤ k) (h : N ≤ n.choose 2) (hr : r * (k - 1) ≤ N) :
    mean n N (fun G => ((treeCount k G).choose r : ℝ)) =
      ((k : ℝ) ^ (k - 2) / k.factorial) ^ r / r.factorial * n.descFactorial (r * k) *
        ((((n - r * k).choose 2).choose (N - r * (k - 1)) : ℝ) / (n.choose 2).choose N) := by
  rw [mean_choose_treeCount_eq_isoProb hk, isoProb, ite_eq_left hr]

/-- When `Γ_{n,N}` has fewer than `r (k - 1)` edges, it does not have `r` isolated trees of order
`k`. -/
theorem mean_choose_treeCount_eq_zero (hr : N < r * (k - 1)) :
    mean n N (fun G => ((treeCount k G).choose r : ℝ)) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hr
  · rw [mean_choose_treeCount_eq_isoProb hk, isoProb, ite_eq_right (not_le.2 hr), mul_zero]

/-- The order of magnitude `r² (1/N + N²/n³)` of the relative errors of (2.13) to (2.18). -/
noncomputable def error (r n N : ℕ) : ℝ :=
  (r : ℝ) ^ 2 * (1 / N + (N : ℝ) ^ 2 / (n : ℝ) ^ 3)

/-- **(2.14)** (`eq:2.14`), the asymptotic formula, with a bound that depends only on `k`; (2.13) is
the case `r = 1`. -/
theorem equation2_14 (hk : 1 ≤ k) : ∃ C : ℝ, ∀ r n N : ℕ, 0 < N → N ≤ n.choose 2 →
    error r n N ≤ 1 → ∀ S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph, (∀ i, S i ∈ trees k n) →
      (Pairwise fun i j => Disjoint (S i).verts (S j).verts) →
        |prob n N (fun G => ∀ i, IsIsolated (S i) G) -
          (2 * N / (n : ℝ) ^ 2) ^ ((k - 1) * r) * Real.exp (-(2 * N * r * k / n))| ≤
          C * error r n N *
            ((2 * N / (n : ℝ) ^ 2) ^ ((k - 1) * r) * Real.exp (-(2 * N * r * k / n))) := by
  sorry

/-- **(2.16)** (`eq:2.16`). The binomial moments of the number of isolated trees of order `k`, with
a bound that depends only on `k`. -/
theorem equation2_16 (hk : 1 ≤ k) : ∃ C : ℝ, ∀ r n N : ℕ, 0 < N → N ≤ n.choose 2 →
    error r n N ≤ 1 →
      |mean n N (fun G => ((treeCount k G).choose r : ℝ)) -
        ((k : ℝ) ^ (k - 2) / k.factorial) ^ r * ((n : ℝ) ^ (k * r) / r.factorial) *
          (2 * N / (n : ℝ) ^ 2) ^ (r * (k - 1)) * Real.exp (-(2 * N * r * k / n))| ≤
        C * error r n N * (((k : ℝ) ^ (k - 2) / k.factorial) ^ r *
          ((n : ℝ) ^ (k * r) / r.factorial) *
          (2 * N / (n : ℝ) ^ 2) ^ (r * (k - 1)) * Real.exp (-(2 * N * r * k / n))) := by
  sorry

/-- **(2.18)** (`eq:2.18`). The mean number of isolated trees of order `k`. -/
theorem equation2_18 (hk : 1 ≤ k) : ∃ C : ℝ, ∀ n N : ℕ, 0 < N → N ≤ n.choose 2 →
    error 1 n N ≤ 1 →
      |mean n N (fun G => (treeCount k G : ℝ)) - treeMean k n N| ≤
        C * error 1 n N * treeMean k n N := by
  sorry

/-- A bound for the binomial moments that is uniform in their order: `M^r / r!` up to a constant to
the power `r`. -/
theorem mean_choose_treeCount_le (hk : 1 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r n N : ℕ, 0 < n →
    N ≤ n.choose 2 → mean n N (fun G => ((treeCount k G).choose r : ℝ)) ≤
      (C * treeMean k n N) ^ r / r.factorial := by
  sorry

/-- **(2.17)** (`eq:2.17`). When `N(n) / n^{(k-2)/(k-1)}` tends to `ϱ`, the binomial moments of
`τ_k` tend to `λ^r / r!`, uniformly in `r`. -/
theorem equation2_17 (hk : 3 ≤ k) {ϱ : ℝ} (hϱ : 0 < ϱ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => N n / (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) atTop (𝓝 ϱ)) :
    TendstoUniformlyOn (fun n r => mean n (N n) fun G => ((treeCount k G).choose r : ℝ))
      (fun r : ℕ => ((2 * ϱ) ^ (k - 1) * (k : ℝ) ^ (k - 2) / k.factorial) ^ r / r.factorial)
      atTop (Set.Ici 1) := by
  sorry

end Erdos1960
