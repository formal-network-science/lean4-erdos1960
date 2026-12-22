module

public import Erdos1960.Section5.Cycles
public import Erdos1960.Section8.DiagonalCount
public import Erdos1960.Section8.FirstMoment
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Section 8: the short cycles have no diagonals

For `N ≤ n/2 + O(n^{2/3})` no cycle is longer than `ω_n n^{1/3}`, with probability tending to `1`,
and the mean number of the pairs of a cycle not longer than this and of one of its diagonals tends
to `0` when `ω_n` tends slowly to infinity. -/

@[expose] public section

namespace Erdos1960.Diagonal

open Filter Topology Finset

variable {n N : ℕ}

/-- The first moment for the cycles of order at most `K` with a diagonal. -/
theorem prob_short_cycle_diagonal_le (h : N ≤ n.choose 2) (K : ℕ) :
    prob n N (fun G => ∃ (k d : ℕ) (H : G.Subgraph), 3 ≤ k ∧ k ≤ K ∧ 1 ≤ d ∧
      Nonempty (SimpleGraph.cycleGraph k ≃g H.coe) ∧ (diagonals H).ncard = d) ≤
      ∑ k ∈ Icc 3 n, if k ≤ K then (k : ℝ) * (n * ((N : ℝ) / n.choose 2)) ^ k *
        ((N : ℝ) / n.choose 2) else 0 := by
  classical
  set p := (N : ℝ) / n.choose 2 with hp
  have hp0 : 0 ≤ p := by positivity
  let A : ((_ : (⊤ : SimpleGraph (Fin n)).Subgraph) × Finset (Sym2 (Fin n))) →
      SimpleGraph (Fin n) → Prop := fun q G => q.1.verts.ncard ≤ K ∧
        ((q.1.edgeSet.toFinset ∪ q.2 : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆ G.edgeSet
  have h1 : prob n N (fun G => ∃ (k d : ℕ) (H : G.Subgraph), 3 ≤ k ∧ k ≤ K ∧ 1 ≤ d ∧
      Nonempty (SimpleGraph.cycleGraph k ≃g H.coe) ∧ (diagonals H).ncard = d) ≤
      ∑ q ∈ cyclesWithChords n 1, prob n N (A q) := by
    refine le_trans (prob_mono fun G _ hG => ?_) (prob_exists_le _ _)
    obtain ⟨k, d, H, hk, hkK, hd, hH, hdH⟩ := hG
    obtain ⟨e, he⟩ : (diagonals H).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    rw [diagonals_eq] at he
    refine ⟨⟨topSubgraph H, {e}⟩, ?_, ?_, ?_⟩
    · simp only [cyclesWithChords, mem_sigma, mem_filter, mem_univ, true_and, mem_powersetCard,
        singleton_subset_iff, card_singleton, and_true]
      exact ⟨⟨k, hk, hH⟩, he.1⟩
    · change H.verts.ncard ≤ K
      rw [(ncard_edgeSet_of_cycle hk hH).1]; exact hkK
    · simp only [coe_union, Set.coe_toFinset, coe_singleton, Set.union_subset_iff,
        Set.singleton_subset_iff, topSubgraph_edgeSet]
      exact ⟨H.edgeSet_subset, he.2⟩
  have h2 : ∀ q ∈ cyclesWithChords n 1, prob n N (A q) ≤
      (fun k => if k ≤ K then p ^ (k + 1) else 0) q.1.verts.ncard := by
    rintro ⟨S, D⟩ hq
    simp only [cyclesWithChords, mem_sigma, mem_filter, mem_univ, true_and,
      mem_powersetCard] at hq
    obtain ⟨⟨k, hk, hS⟩, hD, hDc⟩ := hq
    obtain ⟨hv, he⟩ := ncard_edgeSet_of_cycle hk hS
    simp only [hv]
    split_ifs with hkK
    · have hdisj : Disjoint S.edgeSet.toFinset D := disjoint_left.2 fun e he he' =>
        (mem_filter.1 (hD he')).2.2 (Set.mem_toFinset.1 he)
      have hcard : #(S.edgeSet.toFinset ∪ D) = k + 1 := by
        rw [card_union_of_disjoint hdisj, ← Set.ncard_eq_toFinset_card', he, hDc]
      have hsub : S.edgeSet.toFinset ∪ D ⊆ pairs n := by
        refine union_subset (fun e he => ?_) fun e he => (mem_filter.1 (hD he)).1
        rw [pairs, SimpleGraph.mem_edgeFinset]
        exact S.edgeSet_subset (Set.mem_toFinset.1 he)
      rw [← hcard]
      exact (prob_mono fun G _ hG => hG.2).trans (prob_subset_le hsub h)
    · rw [← prob_false (n := n) (N := N)]
      exact prob_mono fun G _ hG => hkK (hv ▸ hG.1)
  refine h1.trans ((sum_le_sum h2).trans ?_)
  refine (sum_cyclesWithChords (n := n) (d := 1)
    fun k => if k ≤ K then p ^ (k + 1) else 0).le.trans ?_
  refine sum_le_sum fun k hk => ?_
  have hk := (mem_Icc.1 hk).1
  split_ifs with hkK
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h3 : (n.choose k : ℝ) * (k - 1).factorial ≤ (n : ℝ) ^ k / k := by
      have h4 : n.choose k * (k - 1).factorial * k ≤ n ^ k := by
        refine le_trans (le_of_eq ?_) (Nat.descFactorial_le_pow n k)
        rw [Nat.descFactorial_eq_factorial_mul_choose, ← Nat.mul_factorial_pred (by omega : k ≠ 0)]
        ring
      rw [le_div_iff₀ hk0]
      exact_mod_cast h4
    have h5 : ((k * (k - 3) / 2).choose 1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      rw [Nat.choose_one_right]
      have : k * (k - 3) / 2 ≤ k ^ 2 := (Nat.div_le_self _ _).trans (by
        rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      exact_mod_cast this
    calc 1 / 2 * (n.choose k : ℝ) * (k - 1).factorial * (k * (k - 3) / 2).choose 1 * p ^ (k + 1)
        = 1 / 2 * ((n.choose k : ℝ) * (k - 1).factorial) * (k * (k - 3) / 2).choose 1 *
            p ^ (k + 1) := by ring
      _ ≤ 1 * ((n : ℝ) ^ k / k) * (k : ℝ) ^ 2 * p ^ (k + 1) := by gcongr; norm_num
      _ = _ := by rw [mul_pow, pow_succ p k]; field_simp
  · rw [mul_zero]

end Erdos1960.Diagonal
