module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # Balanced graphs with a given number of edges

A graph with `n` points and `m` edges is balanced when each of its subgraphs, with `s` points, has
at most `(m / n) s` edges. This is so when every edge can distribute the weight `1` between its two
end points in such a way that every point receives the weight `m / n` in all.

* `SimpleGraph.ncard_edgeSet_le_of_weights`: the number of edges of a subgraph is at most the weight
  that its points receive.
* `SimpleGraph.exists_connected_balanced`: for `n ≥ 3` and `n ≤ m ≤ binom(n, 2)` there is a
  connected balanced graph with `n` points and `m` edges.

See A. Ruciński and A. Vince, "Strongly balanced graphs and random graphs", J. Graph Theory 10
(1986), 251-264, where a stronger property is reached for all `n - 1 ≤ m ≤ binom(n, 2)`. The
construction here is a direct one, with the points on a circle. -/

@[expose] public section

namespace SimpleGraph

open Finset

section weights

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {W : V → V → ℝ} {c : ℝ}

/-- An edge `uv` gives the weight `W u v` to `u` and the weight `W v u` to `v`, at least `1` in all.
If no point receives more than `c`, a subgraph with `s` points has at most `c s` edges. -/
theorem ncard_edgeSet_le_of_weights (h0 : ∀ u v, 0 ≤ W u v)
    (h1 : ∀ u v, G.Adj u v → 1 ≤ W u v + W v u) (h2 : ∀ u, ∑ v, W u v ≤ c) (S : G.Subgraph) :
    (S.edgeSet.ncard : ℝ) ≤ c * S.verts.ncard := by
  classical
  have h3 := S.spanningCoe.sum_degrees_eq_twice_card_edges
  have h4 : S.edgeSet.ncard = #S.spanningCoe.edgeFinset := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, Subgraph.edgeSet_spanningCoe]
  have h5 : (2 * S.edgeSet.ncard : ℝ) = ∑ u, ∑ v, if S.Adj u v then 1 else 0 := by
    rw [h4]
    have : (2 * #S.spanningCoe.edgeFinset : ℝ) = ((∑ v, S.spanningCoe.degree v : ℕ) : ℝ) := by
      rw [h3]; push_cast; rfl
    rw [this, Nat.cast_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
    push_cast
    rfl
  have h6 : (2 * S.edgeSet.ncard : ℝ) ≤
      ∑ u, ∑ v, ((if S.Adj u v then W u v else 0) + if S.Adj u v then W v u else 0) := by
    rw [h5]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    split_ifs with h
    · exact h1 u v (S.adj_sub h)
    · simp
  have h7 : ∑ u, ∑ v, (if S.Adj u v then W v u else 0) =
      ∑ u, ∑ v, if S.Adj u v then W u v else 0 := by
    rw [sum_comm]
    simp only [S.adj_comm]
  have h8 : ∑ u, ∑ v, (if S.Adj u v then W u v else 0) ≤ c * S.verts.ncard := by
    have h9 : ∀ u, ∑ v, (if S.Adj u v then W u v else 0) ≤ if u ∈ S.verts then c else 0 := by
      intro u
      split_ifs with hu
      · refine (sum_le_sum fun v _ => ?_).trans (h2 u)
        split_ifs
        exacts [le_rfl, h0 u v]
      · exact (sum_eq_zero fun v _ => ite_eq_right fun h => hu (S.edge_vert h)).le
    refine (sum_le_sum fun u _ => h9 u).trans_eq ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, ← Set.ncard_coe_finset]
    congr 3
    simp
  simp only [sum_add_distrib] at h6
  rw [h7] at h6
  linarith

/-- If the weights of an edge have the sum `1`, and the points receive `c` each, then the graph has
`c n` edges. -/
theorem ncard_edgeSet_eq_of_weights [DecidableRel G.Adj]
    (h1 : ∀ u v, W u v + W v u = if G.Adj u v then 1 else 0) (h2 : ∀ u, ∑ v, W u v = c) :
    (G.edgeSet.ncard : ℝ) = c * Fintype.card V := by
  classical
  have h3 := G.sum_degrees_eq_twice_card_edges
  have h4 : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have h5 : (2 * G.edgeSet.ncard : ℝ) = ∑ u, ∑ v, (W u v + W v u) := by
    rw [h4]
    have : (2 * #G.edgeFinset : ℝ) = ((∑ v, G.degree v : ℕ) : ℝ) := by
      rw [h3]; push_cast; rfl
    rw [this, Nat.cast_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
    push_cast
    exact sum_congr rfl fun v _ => (h1 u v).symm
  simp only [sum_add_distrib] at h5
  rw [sum_comm (f := fun u v => W v u)] at h5
  simp only [h2, sum_const, card_univ, nsmul_eq_mul] at h5
  linarith

end weights

section circulant

/-- The points are on a circle, numbered `0, 1, …, n - 1`. The edges are all pairs `{i, i + j}` with
`1 ≤ j ≤ q`, and in addition the pairs `{i, i + q + 1}` for those `i` for which a multiple of `n`
lies in the interval from `i ρ + 1` to `(i + 1) ρ`. For `ρ ≤ n` there are `ρ` such points `i`,
spread evenly on the circle. -/
def evenCirculant (n q ρ : ℕ) : SimpleGraph (ZMod n) :=
  fromRel fun i k => (k - i).val ≤ q ∨ k = i + (q + 1 : ℕ) ∧ n ≤ (i * ρ).val + ρ

variable {n q ρ : ℕ} [NeZero n]

/-- There are `q` numbers `j` with `1 ≤ j ≤ q`. -/
private theorem sum_length (hq : q < n) :
    ∑ j : ZMod n, (if j ≠ 0 ∧ j.val ≤ q then (1 : ℝ) else 0) = q := by
  rw [sum_boole]
  congr 1
  trans #(Icc 1 q)
  swap; · simp
  refine card_nbij' (fun j => j.val) (fun k => (k : ZMod n)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj
    have := (ZMod.val_ne_zero j).2 hj.1
    simp only [coe_Icc, Set.mem_Icc]; omega
  · intro k hk
    simp only [coe_Icc, Set.mem_Icc] at hk
    have h1 : ((k : ZMod n)).val = k := ZMod.val_cast_of_lt (by omega)
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨fun h => ?_, by omega⟩
    rw [h, ZMod.val_zero] at h1; omega
  · intro j _
    simp
  · intro k hk
    simp only [coe_Icc, Set.mem_Icc] at hk
    exact ZMod.val_cast_of_lt (by omega)

/-- The remainders of the multiples of `ρ`. -/
private theorem val_add_one_mul (hρ : ρ ≤ n) (i : ZMod n) :
    (((i + 1) * ρ).val : ℝ) = (i * ρ).val + ρ - if n ≤ (i * ρ).val + ρ then (n : ℝ) else 0 := by
  have h1 : ((i + 1) * ρ).val = ((i * ρ).val + ρ) % n := by
    rw [add_mul, one_mul, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have h2 := ZMod.val_lt (i * (ρ : ZMod n))
  rw [h1]
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), Nat.cast_sub h]
    push_cast; ring
  · rw [Nat.mod_eq_of_lt (by omega)]
    push_cast; ring

/-- The part of the weight of the edge `{i, i + 1}` above `1 / 2` that the point `i` receives. -/
private noncomputable def flow (n ρ : ℕ) (c : ℝ) (i : ZMod n) : ℝ :=
  c * ((i + 1) * ρ).val / n - 1 / 2

/-- The weights: an edge `{i, i + j}` with `1 ≤ j ≤ q` gives `1 / 2` to each end point, up to the
correction `flow` for `j = 1`, and the edge `{i, i + q + 1}` gives `c` to its start `i`. -/
private noncomputable def weight (n q ρ : ℕ) (c : ℝ) (i k : ZMod n) : ℝ :=
  ((if k - i ≠ 0 ∧ (k - i).val ≤ q then (1 : ℝ) else 0) +
      if i - k ≠ 0 ∧ (i - k).val ≤ q then (1 : ℝ) else 0) / 2 +
    (if k = i + 1 then flow n ρ c i else 0) - (if i = k + 1 then flow n ρ c k else 0) +
    if k = i + (q + 1 : ℕ) ∧ n ≤ (i * ρ).val + ρ then c else 0

private theorem sum_weight (hq : q < n) (hρ : ρ ≤ n) (c : ℝ) (i : ZMod n) :
    ∑ k, weight n q ρ c i k = q + c * ρ / n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h1 : ∑ k : ZMod n, (if k - i ≠ 0 ∧ (k - i).val ≤ q then (1 : ℝ) else 0) = q := by
    rw [← sum_length hq]
    exact Equiv.sum_comp (Equiv.subRight i)
      fun j : ZMod n => if j ≠ 0 ∧ j.val ≤ q then (1 : ℝ) else 0
  have h2 : ∑ k : ZMod n, (if i - k ≠ 0 ∧ (i - k).val ≤ q then (1 : ℝ) else 0) = q := by
    rw [← sum_length hq]
    exact Equiv.sum_comp (Equiv.subLeft i)
      fun j : ZMod n => if j ≠ 0 ∧ j.val ≤ q then (1 : ℝ) else 0
  have h3 : ∑ k : ZMod n, (if i = k + 1 then flow n ρ c k else 0) = flow n ρ c (i - 1) := by
    simp only [← sub_eq_iff_eq_add]
    simp
  have h4 : ∑ k : ZMod n, (if k = i + (q + 1 : ℕ) ∧ n ≤ (i * ρ).val + ρ then c else 0) =
      if n ≤ (i * ρ).val + ρ then c else 0 := by
    split_ifs with h <;> simp [h]
  have h5 : ∑ k : ZMod n, ((if k - i ≠ 0 ∧ (k - i).val ≤ q then (1 : ℝ) else 0) +
      if i - k ≠ 0 ∧ (i - k).val ≤ q then (1 : ℝ) else 0) / 2 = q := by
    rw [← sum_div, sum_add_distrib, h1, h2]; ring
  simp only [weight]
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, h5, h3, h4, sum_ite_eq',
    ite_eq_left (mem_univ _)]
  rw [flow, flow, sub_add_cancel, val_add_one_mul hρ]
  split_ifs <;> field_simp <;> ring

/-- The weights of an edge have the sum `1`, and those of a pair that is not an edge the sum `0`,
when the pairs at the distance `q + 1` are all different (`c = 1`), or when each of them is counted
from both of its end points (`c = 1 / 2`). -/
private theorem weight_add_weight (hq : 2 * q < n) {c : ℝ}
    (hc : ρ = 0 ∨ 2 * (q + 1) < n ∧ c = 1 ∨
      2 * (q + 1) = n ∧ c = 1 / 2 ∧ ((q + 1 : ℕ) : ZMod n) * ρ = 0) (i k : ZMod n)
    [Decidable ((evenCirculant n q ρ).Adj i k)] :
    weight n q ρ c i k + weight n q ρ c k i =
      if (evenCirculant n q ρ).Adj i k then 1 else 0 := by
  have hR : ∀ j : ZMod n, n ≤ (j * ρ).val + ρ → ρ ≠ 0 := by
    rintro j h rfl
    rw [Nat.cast_zero, mul_zero, ZMod.val_zero] at h
    exact NeZero.ne n (by omega)
  have hsum : weight n q ρ c i k + weight n q ρ c k i =
      (if k - i ≠ 0 ∧ (k - i).val ≤ q then (1 : ℝ) else 0) +
      (if i - k ≠ 0 ∧ (i - k).val ≤ q then (1 : ℝ) else 0) +
      (if k = i + (q + 1 : ℕ) ∧ n ≤ (i * ρ).val + ρ then c else 0) +
      if i = k + (q + 1 : ℕ) ∧ n ≤ (k * ρ).val + ρ then c else 0 := by
    rw [weight, weight]; ring
  rw [hsum]
  rcases eq_or_ne i k with rfl | hik
  · -- a point is not adjacent to itself
    have h1 : ¬ (i = i + (q + 1 : ℕ) ∧ n ≤ (i * ρ).val + ρ) := by
      rintro ⟨h, h'⟩
      have h2 : ((q + 1 : ℕ) : ZMod n) = 0 := by simpa using h
      rw [ZMod.natCast_eq_zero_iff] at h2
      have h3 := Nat.le_of_dvd (by omega) h2
      have := hR i h'
      omega
    rw [ite_eq_right h1, ite_eq_right (fun h => h.1 (sub_self i)),
      ite_eq_right (SimpleGraph.irrefl _)]
    ring
  · have ht0 : k - i ≠ 0 := sub_ne_zero.2 hik.symm
    have ht0' : i - k ≠ 0 := sub_ne_zero.2 hik
    have ht : (i - k).val = n - (k - i).val := by
      have : NeZero (k - i) := ⟨ht0⟩
      rw [← neg_sub, ZMod.val_neg_of_ne_zero]
    have ht1 : 0 < (k - i).val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).2 ht0)
    have ht2 := ZMod.val_lt (k - i)
    have hlen : ∀ u v : ZMod n, 2 * (q + 1) ≤ n → v = u + (q + 1 : ℕ) → (v - u).val = q + 1 := by
      rintro u v h rfl
      rw [add_sub_cancel_left]
      exact ZMod.val_cast_of_lt (by omega)
    have hadj : (evenCirculant n q ρ).Adj i k ↔
        ((k - i).val ≤ q ∨ k = i + (q + 1 : ℕ) ∧ n ≤ (i * ρ).val + ρ) ∨
        ((i - k).val ≤ q ∨ i = k + (q + 1 : ℕ) ∧ n ≤ (k * ρ).val + ρ) := by
      rw [evenCirculant, fromRel_adj]
      exact and_iff_right hik
    simp only [hadj, ht0, ht0', ne_eq, not_false_eq_true, true_and]
    by_cases h1 : k = i + (q + 1 : ℕ) ∧ n ≤ (i * ρ).val + ρ
    · have h0 := hR i h1.2
      have h2 := hlen i k (by omega) h1.1
      rw [ite_eq_right (by omega : ¬ (k - i).val ≤ q), ite_eq_right (by omega : ¬ (i - k).val ≤ q),
        ite_eq_left h1, ite_eq_left (Or.inl (Or.inr h1))]
      rcases hc with hc | ⟨hc, rfl⟩ | ⟨hc, rfl, hc'⟩
      · exact absurd hc h0
      · rw [ite_eq_right fun h => by have := hlen k i (by omega) h.1; omega]; ring
      · have h3 : k * ρ = i * ρ := by rw [h1.1, add_mul, hc', add_zero]
        have h4 : i = k + (q + 1 : ℕ) := by
          have h5 : (((q + 1 : ℕ) + (q + 1 : ℕ) : ℕ) : ZMod n) = 0 := by
            rw [ZMod.natCast_eq_zero_iff]; exact ⟨1, by omega⟩
          rw [h1.1, add_assoc, ← Nat.cast_add, h5, add_zero]
        rw [ite_eq_left ⟨h4, by rw [h3]; exact h1.2⟩]; norm_num
    · rw [ite_eq_right h1]
      by_cases h2 : i = k + (q + 1 : ℕ) ∧ n ≤ (k * ρ).val + ρ
      · have h0 := hR k h2.2
        have h3 := hlen k i (by omega) h2.1
        rw [ite_eq_right (by omega : ¬ (k - i).val ≤ q),
          ite_eq_right (by omega : ¬ (i - k).val ≤ q), ite_eq_left h2,
          ite_eq_left (Or.inr (Or.inr h2))]
        rcases hc with hc | ⟨hc, rfl⟩ | ⟨hc, rfl, hc'⟩
        · exact absurd hc h0
        · ring
        · refine absurd ⟨?_, ?_⟩ h1
          · have h5 : (((q + 1 : ℕ) + (q + 1 : ℕ) : ℕ) : ZMod n) = 0 := by
              rw [ZMod.natCast_eq_zero_iff]; exact ⟨1, by omega⟩
            rw [h2.1, add_assoc, ← Nat.cast_add, h5, add_zero]
          · rw [h2.1, add_mul, hc', add_zero]; exact h2.2
      · rw [ite_eq_right h2]
        by_cases h3 : (k - i).val ≤ q
        · rw [ite_eq_left h3, ite_eq_right (by omega : ¬ (i - k).val ≤ q),
            ite_eq_left (Or.inl (Or.inl h3))]
          ring
        · by_cases h4 : (i - k).val ≤ q
          · rw [ite_eq_right h3, ite_eq_left h4, ite_eq_left (Or.inr (Or.inl h4))]
            ring
          · rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right (by tauto)]
            ring

private theorem weight_nonneg (hn : 3 ≤ n) (hq1 : 1 ≤ q) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (i k : ZMod n) : 0 ≤ weight n q ρ c i k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hf : ∀ j : ZMod n, -(1 / 2) ≤ flow n ρ c j ∧ flow n ρ c j ≤ 1 / 2 := by
    intro j
    have h1 : (((j + 1) * ρ).val : ℝ) ≤ n := by exact_mod_cast (ZMod.val_lt _).le
    have h2 : c * ((j + 1) * ρ).val / n ≤ 1 := by
      rw [div_le_one hn0]
      calc c * (((j + 1) * ρ).val : ℝ) ≤ 1 * n := by gcongr
        _ = n := one_mul _
    have h3 : 0 ≤ c * ((j + 1) * ρ).val / n := by positivity
    rw [flow]
    constructor <;> linarith
  have h1 : (1 : ZMod n).val = 1 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact ZMod.val_one n
  have h10 : (1 : ZMod n) ≠ 0 := fun h => by rw [h, ZMod.val_zero] at h1; omega
  have h2 : (2 : ZMod n) ≠ 0 := fun h => by
    have h3 := ZMod.val_cast_of_lt (show 2 < n by omega)
    rw [Nat.cast_ofNat, h, ZMod.val_zero] at h3
    omega
  have h3 : 0 ≤ if k = i + (q + 1 : ℕ) ∧ n ≤ (i * ρ).val + ρ then c else 0 := by
    split_ifs
    exacts [hc0, le_rfl]
  have h4 : ∀ p : Prop, [Decidable p] → (0 : ℝ) ≤ if p then 1 else 0 := fun p _ => by
    split_ifs <;> norm_num
  rw [weight]
  refine add_nonneg ?_ h3
  by_cases hk : k = i + 1
  · subst hk
    have h5 : ¬ i = i + 1 + 1 := fun h => h2 (by linear_combination -h)
    have h6 : (i + 1 - i ≠ 0 ∧ (i + 1 - i).val ≤ q) := by
      rw [add_sub_cancel_left, h1]; exact ⟨h10, hq1⟩
    rw [ite_eq_left rfl, ite_eq_right h5, ite_eq_left h6]
    linarith [(hf i).1, h4 (i - (i + 1) ≠ 0 ∧ (i - (i + 1)).val ≤ q)]
  · rw [ite_eq_right hk]
    by_cases hi : i = k + 1
    · subst hi
      have h6 : (k + 1 - k ≠ 0 ∧ (k + 1 - k).val ≤ q) := by
        rw [add_sub_cancel_left, h1]; exact ⟨h10, hq1⟩
      rw [ite_eq_left rfl, ite_eq_left h6]
      linarith [(hf k).2, h4 (k - (k + 1) ≠ 0 ∧ (k - (k + 1)).val ≤ q)]
    · rw [ite_eq_right hi]
      linarith [h4 (k - i ≠ 0 ∧ (k - i).val ≤ q), h4 (i - k ≠ 0 ∧ (i - k).val ≤ q)]

/-- The graph contains the cycle `0, 1, …, n - 1`. -/
theorem connected_evenCirculant (hn : 2 ≤ n) (hq1 : 1 ≤ q) : (evenCirculant n q ρ).Connected := by
  have : Fact (1 < n) := ⟨by omega⟩
  have h1 : ∀ i : ZMod n, (evenCirculant n q ρ).Adj i (i + 1) := fun i => by
    rw [evenCirculant, fromRel_adj, add_sub_cancel_left, ZMod.val_one n]
    exact ⟨by simp, Or.inl (Or.inl hq1)⟩
  have h2 : ∀ m : ℕ, (evenCirculant n q ρ).Reachable 0 m := by
    intro m
    induction m with
    | zero => rw [Nat.cast_zero]
    | succ m ih => rw [Nat.cast_succ]; exact ih.trans (h1 _).reachable
  refine (connected_iff_exists_forall_reachable _).2 ⟨0, fun i => ?_⟩
  rw [← ZMod.natCast_zmod_val i]
  exact h2 _

end circulant

/-- For `n ≥ 3` and `n ≤ m ≤ binom(n, 2)` there is a connected graph with `n` points and `m` edges
in which every subgraph with `s` points has at most `(m / n) s` edges.

The points are put on a circle. If `m = q n + r` with `0 ≤ r < n`, the edges are all pairs of points
at a distance of at most `q`, and `r` pairs at the distance `q + 1`, spread evenly
(`SimpleGraph.evenCirculant`). Every edge gives weights with the sum `1` to its end points: the
weights of the edges of the cycle `0, 1, …, n - 1` can be chosen so that every point receives
`q + r / n = m / n`. -/
theorem exists_connected_balanced {n m : ℕ} (hn : 3 ≤ n) (h : n ≤ m) (h' : m ≤ n.choose 2) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.edgeSet.ncard = m ∧
      ∀ S : G.Subgraph, S.edgeSet.ncard * n ≤ S.verts.ncard * m := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨q, r, hr, hm⟩ : ∃ q r, r < n ∧ m = q * n + r :=
    ⟨m / n, m % n, Nat.mod_lt _ (by omega), (Nat.div_add_mod' m n).symm⟩
  have hq1 : 1 ≤ q := by
    by_contra h0
    rw [show q = 0 by omega] at hm; omega
  have h2 : 2 * m ≤ n * (n - 1) := by
    rw [Nat.choose_two_right] at h'; omega
  have h3 : n * (2 * q) + 2 * r ≤ n * (n - 1) := by rw [hm] at h2; linarith
  have hq : 2 * q < n := by
    have : 2 * q ≤ n - 1 := Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < n)
    omega
  have hqr : 0 < r → 2 * (q + 1) ≤ n := by
    intro h0
    have : 2 * q < n - 1 := Nat.lt_of_mul_lt_mul_left (a := n) (by omega)
    omega
  -- the pairs at the distance `q + 1`, counted from one end point or from both
  obtain ⟨ρ, c, hρ, hc0, hc1, hc, hcρ⟩ : ∃ (ρ : ℕ) (c : ℝ), ρ ≤ n ∧ 0 ≤ c ∧ c ≤ 1 ∧
      (ρ = 0 ∨ 2 * (q + 1) < n ∧ c = 1 ∨
        2 * (q + 1) = n ∧ c = 1 / 2 ∧ ((q + 1 : ℕ) : ZMod n) * ρ = 0) ∧ c * ρ = r := by
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · exact ⟨0, 1, by omega, by norm_num, le_rfl, Or.inl rfl, by simp⟩
    · rcases (hqr h0).lt_or_eq with h4 | h4
      · exact ⟨r, 1, hr.le, by norm_num, le_rfl, Or.inr (Or.inl ⟨h4, rfl⟩), one_mul _⟩
      · refine ⟨2 * r, 1 / 2, ?_, by norm_num, by norm_num, Or.inr (Or.inr ⟨h4, rfl, ?_⟩), ?_⟩
        · obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
          rw [Nat.add_sub_cancel, show 2 * q = p - 1 by omega] at h3
          obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
          rw [Nat.add_sub_cancel, Nat.mul_succ] at h3
          omega
        · rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
          exact ⟨r, by rw [← h4]; ring⟩
        · push_cast; ring
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsum := sum_weight (n := n) (q := q) (by omega) hρ c
  have hW := weight_add_weight (n := n) hq hc
  have hload : ((q : ℝ) + c * ρ / n) * n = m := by
    rw [hcρ, hm]; push_cast; field_simp
  have hG : ∃ G : SimpleGraph (ZMod n), G.Connected ∧ G.edgeSet.ncard = m ∧
      ∀ S : G.Subgraph, S.edgeSet.ncard * n ≤ S.verts.ncard * m := by
    refine ⟨evenCirculant n q ρ, connected_evenCirculant (by omega) hq1, ?_, fun S => ?_⟩
    · have := ncard_edgeSet_eq_of_weights (fun i k => hW i k) hsum
      rw [ZMod.card, hload] at this
      exact_mod_cast this
    · have h4 := ncard_edgeSet_le_of_weights (weight_nonneg hn hq1 hc0 hc1)
        (fun u v huv => by rw [hW, ite_eq_left huv]) (fun u => (hsum u).le) S
      have h5 : (S.edgeSet.ncard : ℝ) * n ≤ S.verts.ncard * m := by
        calc (S.edgeSet.ncard : ℝ) * n ≤ (q + c * ρ / n) * S.verts.ncard * n := by gcongr
          _ = S.verts.ncard * ((q + c * ρ / n) * n) := by ring
          _ = _ := by rw [hload]
      exact_mod_cast h5
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  exact hG

end SimpleGraph
