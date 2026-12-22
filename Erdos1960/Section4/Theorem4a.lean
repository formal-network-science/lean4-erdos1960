module

public import Erdos1960.Section3.Moments
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 4: Theorem 4a

A random graph with `N = o(n)` edges is, with probability tending to `1`, a union of disjoint
trees. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

/-- **Section 4** (`s4:forest`). A graph is a union of disjoint trees if and only if it contains no
cycle: every component is a tree exactly when the graph is acyclic. -/
theorem isAcyclic_iff_components {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.IsAcyclic ↔ ∀ C : G.ConnectedComponent, (G.induce C.supp).IsTree := by
  refine ⟨fun h C => h.isTree_connectedComponent C, fun h => ?_⟩
  -- the points of a cycle belong to one component
  intro v c hc
  have hs : ∀ w ∈ c.support, w ∈ (G.connectedComponentMk v).supp := fun w hw => by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact (c.takeUntil w hw).reachable.symm
  refine (h (G.connectedComponentMk v)).isAcyclic (c.induce _ hs) ?_
  rw [← SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f := (SimpleGraph.Embedding.induce _).toHom) Subtype.val_injective,
    SimpleGraph.Walk.map_induce]
  exact hc

/-- A graph that is not a union of disjoint trees contains a cycle of some order `k ≤ n`. -/
theorem exists_cycleCount_pos {n : ℕ} {G : SimpleGraph (Fin n)} (h : ¬ G.IsAcyclic) :
    ∃ k ∈ Icc 3 n, 0 < cycleCount k G := by
  rw [SimpleGraph.isAcyclic_iff_free_cycleGraph] at h
  push Not at h
  obtain ⟨k, hk, hG⟩ := h
  obtain ⟨f⟩ := hG
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
  refine ⟨k, mem_Icc.2 ⟨hk, hkn⟩, ?_⟩
  exact (Set.ncard_pos (Set.toFinite _)).2 ⟨f.toSubgraph, ⟨f.isoToSubgraph⟩⟩

/-- **(4.1)** (`eq:4.1`), the inequality. -/
theorem equation4_1 {n N : ℕ} (h : N ≤ n.choose 2) :
    prob n N (fun G => ¬ G.IsAcyclic) ≤
      ∑ k ∈ Icc 3 n, (n.choose k : ℝ) * (k - 1).factorial * edgeProb n N k := by
  calc prob n N (fun G => ¬ G.IsAcyclic)
      ≤ prob n N (fun G => ∃ k ∈ Icc 3 n, 0 < cycleCount k G) :=
        prob_mono fun G _ hG => exists_cycleCount_pos hG
    _ ≤ ∑ k ∈ Icc 3 n, prob n N (fun G => 0 < cycleCount k G) := prob_exists_le _ _
    _ ≤ _ := sum_le_sum fun k hk => by
        refine (prob_pos_le_mean _).trans ?_
        rw [mean_cycleCount (mem_Icc.1 hk).1 h]
        have h1 : 0 ≤ edgeProb n N k := by unfold edgeProb; split_ifs <;> positivity
        have h2 : 0 ≤ (n.choose k : ℝ) * (k - 1).factorial * edgeProb n N k := by positivity
        linarith

/-- **(4.1)** (`eq:4.1:O`), the order of magnitude, for `N = o(n)`. -/
theorem equation4_1_bigO {N : ℕ → ℕ}
    (h : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ)) :
    (fun n => ∑ k ∈ Icc 3 n, (n.choose k : ℝ) * (k - 1).factorial * edgeProb n (N n) k) =O[atTop]
      fun n => (N n : ℝ) / n := by
  refine IsBigO.of_bound 16 ?_
  filter_upwards [h.bound (by norm_num : (0 : ℝ) < 1 / 8), eventually_ge_atTop 2] with n hN hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_natCast, Real.norm_natCast] at hN
  have hM : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have hNM : N n ≤ n.choose 2 := by
    have : (N n : ℝ) ≤ (n.choose 2 : ℕ) := by rw [hM]; nlinarith
    exact_mod_cast this
  set x : ℝ := 4 * (N n / n) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    have : (N n : ℝ) / n ≤ 1 / 8 := by rw [div_le_iff₀ (by linarith)]; exact hN
    linarith
  have hterm : ∀ k ∈ Icc 3 n, (n.choose k : ℝ) * (k - 1).factorial * edgeProb n (N n) k ≤
      x * (2 * (1 / 2) ^ k) := by
    intro k hk
    have hk3 := (mem_Icc.1 hk).1
    have h1 : (n.choose k : ℝ) * (k - 1).factorial ≤ (n : ℝ) ^ k := by
      have h2 : n.choose k * (k - 1).factorial ≤ n ^ k := by
        calc n.choose k * (k - 1).factorial ≤ n.choose k * k.factorial :=
              Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.sub_le k 1))
          _ = n.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
          _ ≤ n ^ k := Nat.descFactorial_le_pow n k
      exact_mod_cast h2
    have h3 : (n : ℝ) * (N n / (n.choose 2 : ℕ)) ≤ x := by
      rw [hM, hx, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by nlinarith) (by linarith)]
      have : (0 : ℝ) ≤ N n := Nat.cast_nonneg _
      nlinarith [mul_nonneg this (by nlinarith : (0 : ℝ) ≤ n * (n - 2))]
    calc (n.choose k : ℝ) * (k - 1).factorial * edgeProb n (N n) k
        ≤ (n : ℝ) ^ k * (N n / (n.choose 2 : ℕ)) ^ k :=
          mul_le_mul h1 (edgeProb_le hNM k) (by unfold edgeProb; split_ifs <;> positivity)
            (by positivity)
      _ = (n * (N n / (n.choose 2 : ℕ)) : ℝ) ^ k := (mul_pow _ _ _).symm
      _ ≤ x ^ k := pow_le_pow_left₀ (by positivity) h3 k
      _ = x * x ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      _ ≤ x * (1 / 2) ^ (k - 1) := by gcongr
      _ = x * (2 * (1 / 2) ^ k) := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [Nat.add_sub_cancel, pow_succ]; ring
  have hgeom : ∑ k ∈ Icc 3 n, (1 / 2 : ℝ) ^ k ≤ 2 := by
    exact (summable_geometric_two.sum_le_tsum _ fun _ _ => by positivity).trans_eq
      tsum_geometric_two
  have hsum : ∑ k ∈ Icc 3 n, (n.choose k : ℝ) * (k - 1).factorial * edgeProb n (N n) k ≤
      16 * (N n / n) := by
    calc _ ≤ ∑ k ∈ Icc 3 n, x * (2 * (1 / 2) ^ k) := sum_le_sum hterm
      _ = x * (2 * ∑ k ∈ Icc 3 n, (1 / 2 : ℝ) ^ k) := by rw [← mul_sum, ← mul_sum]
      _ ≤ x * (2 * 2) := by gcongr
      _ = _ := by rw [hx]; ring
  rw [Real.norm_of_nonneg (sum_nonneg fun k _ => mul_nonneg (by positivity) (by
    unfold edgeProb; split_ifs <;> positivity)), Real.norm_of_nonneg (by positivity)]
  exact hsum

/-- **Theorem 4a** (`thm:4a`). If `N = o(n)`, the graph `Γ_{n,N}` is, with probability tending to
`1`, the union of disjoint trees. -/
theorem theorem4a {N : ℕ → ℕ}
    (h : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ)) :
    Tendsto (fun n => prob n (N n) fun G => G.IsAcyclic) atTop (𝓝 1) := by
  have hadm : ∀ᶠ n in atTop, N n ≤ n.choose 2 := by
    filter_upwards [h.bound (by norm_num : (0 : ℝ) < 1 / 8), eventually_ge_atTop 2] with n hN hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_natCast, Real.norm_natCast] at hN
    have : (N n : ℝ) ≤ (n.choose 2 : ℕ) := by rw [Nat.cast_choose_two]; nlinarith
    exact_mod_cast this
  have h1 : Tendsto (fun n => ∑ k ∈ Icc 3 n, (n.choose k : ℝ) * (k - 1).factorial *
      edgeProb n (N n) k) atTop (𝓝 0) :=
    (equation4_1_bigO h).trans_tendsto h.tendsto_div_nhds_zero
  have h2 : Tendsto (fun n => prob n (N n) fun G => ¬ G.IsAcyclic) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _)
      (hadm.mono fun n hn => equation4_1 hn) h1
  have h3 : Tendsto (fun n => 1 - prob n (N n) fun G => ¬ G.IsAcyclic) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h2
  rw [sub_zero] at h3
  refine h3.congr' (hadm.mono fun n hn => ?_)
  rw [prob_not hn, sub_sub_cancel]

end Erdos1960
