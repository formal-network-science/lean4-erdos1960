module

public import Erdos1960.Model.Prob
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 8: the first moment for the graphs with `k` points and `l` edges

The mean number of copies of a graph with `k` points and `l` edges is at most
`n^k (N / binom(n, 2))^l`. It tends to `0` when `N` is of smaller order than `n^{2 - k/l}`, whether
the graph is balanced or not. -/

@[expose] public section

namespace Erdos1960.Diagonal

open Filter Topology Finset

/-- `N / binom(n, 2) ≤ 4 N / n²`. -/
theorem div_choose_two_le {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    (N : ℝ) / n.choose 2 ≤ 4 * N / (n : ℝ) ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_choose_two, div_le_div_iff₀ (by nlinarith) (by positivity)]
  have : (0 : ℝ) ≤ N := N.cast_nonneg
  nlinarith [mul_nonneg this (mul_nonneg (by linarith : (0 : ℝ) ≤ n) (sub_nonneg.2 hn'))]

/-- The first moment of the number of copies of a graph `H` with `k` points: the probability that
`Γ_{n,N}` contains `H` is at most `n^k (N / binom(n, 2))^l`, where `l` is the number of edges. -/
theorem prob_isContained_le {k n N : ℕ} (H : SimpleGraph (Fin k)) (h : N ≤ n.choose 2) :
    prob n N (fun G => H.IsContained G) ≤
      (n : ℝ) ^ k * ((N : ℝ) / n.choose 2) ^ H.edgeSet.ncard := by
  classical
  have h1 : ∀ G : SimpleGraph (Fin n), H.IsContained G ↔ ∃ f ∈ (univ : Finset (Fin k ↪ Fin n)),
      ((H.edgeFinset.map f.sym2Map : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆
        G.edgeSet := by
    intro G
    rw [SimpleGraph.isContained_iff_exists_le_comap]
    simp only [mem_univ, true_and]
    refine exists_congr fun f => ?_
    constructor
    · intro hf e he
      simp only [coe_map, Set.mem_image, SimpleGraph.coe_edgeFinset] at he
      obtain ⟨e, he, rfl⟩ := he
      induction e with
      | _ u v => exact hf he
    · intro hf u v huv
      have : s(f u, f v) ∈ G.edgeSet := hf (by
        simp only [coe_map, Set.mem_image, SimpleGraph.coe_edgeFinset]
        exact ⟨s(u, v), huv, rfl⟩)
      exact this
  rw [prob_congr fun G _ => h1 G]
  refine (prob_exists_le _ _).trans ?_
  have h2 : ∀ f ∈ (univ : Finset (Fin k ↪ Fin n)), prob n N (fun G =>
      ((H.edgeFinset.map f.sym2Map : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) ⊆ G.edgeSet) ≤
      ((N : ℝ) / n.choose 2) ^ H.edgeSet.ncard := by
    intro f _
    refine (prob_subset_le (fun e he => ?_) h).trans_eq ?_
    · obtain ⟨e, he', rfl⟩ := mem_map.1 he
      rw [mem_pairs]
      induction e with
      | _ u v =>
        have : H.Adj u v := by
          rw [SimpleGraph.mem_edgeFinset] at he'; exact he'
        simpa using this.ne
    · rw [card_map, Set.ncard_eq_toFinset_card']
      rfl
  refine (sum_le_card_nsmul _ _ _ h2).trans ?_
  rw [nsmul_eq_mul, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  gcongr
  exact_mod_cast Nat.descFactorial_le_pow n k

/-- The first moment for all graphs with `k` points and `l` edges: when `N` is of smaller order than
`n^{2 - k/l}`, the probability that `Γ_{n,N}` contains one of them tends to `0`. -/
theorem tendsto_prob_isContained_zero {k l : ℕ} (hl : 1 ≤ l) {N : ℕ → ℕ} (hN : Admissible N)
    (h : Tendsto (fun n => N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) atTop (𝓝 0)) :
    Tendsto (fun n => prob n (N n) fun G => ∃ H : SimpleGraph (Fin k),
      H.edgeSet.ncard = l ∧ H.IsContained G) atTop (𝓝 0) := by
  classical
  set B : Finset (SimpleGraph (Fin k)) := {H | H.edgeSet.ncard = l}
  have h1 : Tendsto (fun n => (#B : ℝ) * (4 * (N n / (n : ℝ) ^ (2 - (k : ℝ) / l))) ^ l) atTop
      (𝓝 0) := by
    have := ((h.const_mul 4).pow l).const_mul (#B : ℝ)
    simpa [show l ≠ 0 by omega] using this
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ h1
  filter_upwards [hN, eventually_ge_atTop 2] with n hNn hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 : prob n (N n) (fun G => ∃ H : SimpleGraph (Fin k),
      H.edgeSet.ncard = l ∧ H.IsContained G) ≤ ∑ H ∈ B, prob n (N n) fun G => H.IsContained G := by
    refine le_trans (prob_mono fun G _ hG => ?_) (prob_exists_le _ _)
    obtain ⟨H, hH, hc⟩ := hG
    exact ⟨H, by simp [B, hH], hc⟩
  refine h2.trans ((sum_le_card_nsmul _ _ _ fun H hH => ?_).trans_eq (nsmul_eq_mul _ _))
  have hH : H.edgeSet.ncard = l := by simpa [B] using hH
  refine (prob_isContained_le H hNn).trans ?_
  rw [hH]
  have h3 : (4 * (N n / (n : ℝ) ^ (2 - (k : ℝ) / l))) ^ l =
      (n : ℝ) ^ k * (4 * N n / (n : ℝ) ^ 2) ^ l := by
    have h4 : (n : ℝ) ^ (2 - (k : ℝ) / l) = (n : ℝ) ^ 2 / (n : ℝ) ^ ((k : ℝ) / l) := by
      rw [Real.rpow_sub hn0, Real.rpow_two]
    have h5 : ((n : ℝ) ^ ((k : ℝ) / l)) ^ l = (n : ℝ) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, div_mul_cancel₀ _ (by
        exact_mod_cast (by omega : l ≠ 0)), Real.rpow_natCast]
    rw [h4, ← h5, ← mul_pow]
    congr 1
    field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (div_choose_two_le hn _) _)
    (by positivity)

end Erdos1960.Diagonal
