module

public import Erdos1960.Model.Prob

/-! # Section 1: Theorem 1

The threshold function `n^{2 - k/l}` for the presence of a subgraph from a class of connected
balanced graphs with `k` points and `l` edges, and the estimates (1.1) to (1.5) of its proof. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

variable {k l : ℕ}

/-- `B_{k,l}`: the number of graphs on `k` given labelled points that belong to the class. -/
noncomputable def labelledCount (B : Set (SimpleGraph (Fin k))) : ℕ :=
  {H : SimpleGraph (Fin k) | ∃ H' ∈ B, Nonempty (H ≃g H')}.ncard

/-- `∑ ε(S)`: the number of subgraphs of `G` that are isomorphic to an element of the class. -/
noncomputable def copies (B : Set (SimpleGraph (Fin k))) {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  {S : G.Subgraph | ∃ H ∈ B, Nonempty (S.coe ≃g H)}.ncard

/-- The number of ordered pairs `(S₁, S₂)` of subgraphs of the complete graph on `n` points, each
isomorphic to an element of the class, that have no common edge. -/
noncomputable def disjointPairs (B : Set (SimpleGraph (Fin k))) (n : ℕ) : ℕ :=
  {S : (⊤ : SimpleGraph (Fin n)).Subgraph × (⊤ : SimpleGraph (Fin n)).Subgraph |
    (∃ H ∈ B, Nonempty (S.1.coe ≃g H)) ∧ (∃ H ∈ B, Nonempty (S.2.coe ≃g H)) ∧
      Disjoint S.1.edgeSet S.2.edgeSet}.ncard

theorem containsSome_iff_copies_pos (B : Set (SimpleGraph (Fin k))) {n : ℕ}
    (G : SimpleGraph (Fin n)) : ContainsSome B n G ↔ 0 < copies B G := by
  sorry

/-- **(1.2)** (`eq:1.2`), the exact value. The mean number of subgraphs from the class. -/
theorem mean_copies {B : Set (SimpleGraph (Fin k))} (hB : IsBalancedClass l B) {n N : ℕ}
    (hN : l ≤ N) (h : N ≤ n.choose 2) :
    mean n N (fun G => (copies B G : ℝ)) = n.choose k * labelledCount B *
      (((n.choose 2 - l).choose (N - l) : ℝ) / (n.choose 2).choose N) := by
  sorry

/-- **(1.1)** (`eq:1.1`), the inequality. -/
theorem equation1_1 {B : Set (SimpleGraph (Fin k))} (hB : IsBalancedClass l B) {n N : ℕ}
    (hN : l ≤ N) (h : N ≤ n.choose 2) :
    prob n N (ContainsSome B n) ≤ n.choose k * labelledCount B *
      (((n.choose 2 - l).choose (N - l) : ℝ) / (n.choose 2).choose N) := by
  sorry

/-- **(1.1)** (`eq:1.1:O`), the order of magnitude. -/
theorem equation1_1_bigO {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B) :
    ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
      prob n N (ContainsSome B n) ≤ C * ((N : ℝ) ^ l * (n : ℝ) ^ k / (n : ℝ) ^ (2 * l)) := by
  sorry

/-- **(1.2)** (`eq:1.2:asymptotic`). The mean number of subgraphs from the class is asymptotically
`(B_{k,l} / k!) (2N)^l / n^{2l - k}`, when `N` tends to infinity. -/
theorem equation1_2 {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B)
    {N : ℕ → ℕ} (hN : Admissible N) (hlim : Tendsto N atTop atTop) :
    (fun n => mean n (N n) fun G => (copies B G : ℝ)) ~[atTop] fun n =>
      (labelledCount B : ℝ) / k.factorial *
        ((2 * N n : ℝ) ^ l * (n : ℝ) ^ k / (n : ℝ) ^ (2 * l)) := by
  sorry

/-- **(1.3)** (`eq:1.3:edges`). The second moment of the number of subgraphs from the class, for
`k - 1` edges or more: the main term counts the pairs without a common edge. The main term that the
paper prints counts the pairs without a common point, which is too small for trees when `N` is
large (`equation1_3` has it for `l ≥ k`). -/
theorem equation1_3_edges {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B) :
    ∃ C : ℝ, ∀ n N : ℕ, 0 < n → 2 * l ≤ N → N ≤ n.choose 2 →
      |mean n N (fun G => (copies B G : ℝ) ^ 2) - (mean n N (fun G => (copies B G : ℝ)) +
        disjointPairs B n *
          (((n.choose 2 - 2 * l).choose (N - 2 * l) : ℝ) / (n.choose 2).choose N))| ≤
        C * (((N : ℝ) ^ l * (n : ℝ) ^ k / (n : ℝ) ^ (2 * l)) ^ 2 *
          ∑ r ∈ Icc 1 l, ((n : ℝ) ^ (2 - (k : ℝ) / l) / N) ^ r) := by
  sorry

/-- **(1.3)** (`eq:1.3`). The second moment of the number of subgraphs from the class, when they
have at least as many edges as points, with the main term of the paper, which counts the pairs
without a common point. -/
theorem equation1_3 {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hl : k ≤ l)
    (hB : IsBalancedClass l B) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → 2 * l ≤ N → N ≤ n.choose 2 →
      |mean n N (fun G => (copies B G : ℝ) ^ 2) - (mean n N (fun G => (copies B G : ℝ)) +
        n.descFactorial (2 * k) * (labelledCount B : ℝ) ^ 2 / (k.factorial : ℝ) ^ 2 *
          (((n.choose 2 - 2 * l).choose (N - 2 * l) : ℝ) / (n.choose 2).choose N))| ≤
        C * (((N : ℝ) ^ l * (n : ℝ) ^ k / (n : ℝ) ^ (2 * l)) ^ 2 *
          ∑ r ∈ Icc 1 l, ((n : ℝ) ^ (2 - (k : ℝ) / l) / N) ^ r) := by
  sorry

/-- **Section 1** (`eq:1.3:main`). The main term of (1.3) is at most the square of the mean. -/
theorem disjointPairs_term_le {B : Set (SimpleGraph (Fin k))} (hB : IsBalancedClass l B) {n N : ℕ}
    (hN : 2 * l ≤ N) (h : N ≤ n.choose 2) :
    disjointPairs B n * (((n.choose 2 - 2 * l).choose (N - 2 * l) : ℝ) / (n.choose 2).choose N) ≤
      mean n N (fun G => (copies B G : ℝ)) ^ 2 := by
  sorry

/-- **(1.4)** (`eq:1.4`). The variance is `O(M² / ω)`, where `ω = N / n^{2 - k/l}`. -/
theorem equation1_4 {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B)
    {N : ℕ → ℕ} (hN : Admissible N)
    (hlim : Tendsto (fun n => N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) atTop atTop) :
    (fun n => variance n (N n) fun G => (copies B G : ℝ)) =O[atTop] fun n =>
      (mean n (N n) fun G => (copies B G : ℝ)) ^ 2 / (N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) := by
  sorry

/-- **(1.5)** (`eq:1.5`). The number of subgraphs from the class is at most half its mean with
probability `O(1 / ω)`. -/
theorem equation1_5 {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B)
    {N : ℕ → ℕ} (hN : Admissible N)
    (hlim : Tendsto (fun n => N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) atTop atTop) :
    (fun n => prob n (N n) fun G =>
      (copies B G : ℝ) ≤ 1 / 2 * mean n (N n) fun G => (copies B G : ℝ)) =O[atTop] fun n =>
      1 / (N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) := by
  sorry

/-- **Section 1** (`eq:1.5:order`). With probability tending to `1`, the number of subgraphs from
the class is of the order of magnitude `ω^l`. -/
theorem copies_order {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B)
    {N : ℕ → ℕ} (hN : Admissible N)
    (hlim : Tendsto (fun n => N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) atTop atTop) :
    ∃ a b : ℝ, 0 < a ∧ Tendsto (fun n => prob n (N n) fun G =>
      a * (N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) ^ l ≤ copies B G ∧
        copies B G ≤ b * (N n / (n : ℝ) ^ (2 - (k : ℝ) / l)) ^ l) atTop (𝓝 1) := by
  sorry

/-- **Theorem 1** (`thm:1`), the limits (1). Let `k ≥ 2`, and let `𝓑_{k,l}` be a nonempty class of
connected balanced graphs with `k` points and `l` edges. The threshold function of the property that
the random graph contains a subgraph isomorphic with some element of `𝓑_{k,l}` is `n^{2 - k/l}`. -/
theorem theorem1 {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B) :
    HasThreshold (ContainsSome B) fun n => (n : ℝ) ^ (2 - (k : ℝ) / l) := by
  sorry

/-- **Theorem 1** (`thm:1:threshold`). For `k ≥ 3` the function `n^{2 - k/l}` tends monotonically to
infinity, so that it is a threshold function in the sense of the introduction. For `k = 2` it is the
constant `1`. -/
theorem theorem1_isThreshold {B : Set (SimpleGraph (Fin k))} (hk : 3 ≤ k)
    (hB : IsBalancedClass l B) :
    IsThreshold (ContainsSome B) fun n => (n : ℝ) ^ (2 - (k : ℝ) / l) := by
  sorry

end Erdos1960
