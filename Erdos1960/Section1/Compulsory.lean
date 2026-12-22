module

public import Erdos1960.Section1.Theorem1
public import Erdos1960.External.KovariSosTuran1954.Bound
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! # Section 1: compulsory thresholds

The number of edges that a graph with `n` points needs in order to have necessarily a subgraph of a
given type, compared with the thresholds of Theorem 1 and its corollaries. -/

@[expose] public section

namespace Erdos1960

open Filter Topology

/-- Every graph with `n` points and at least `m` edges has the property `P`. -/
def Forces (n : ℕ) (P : SimpleGraph (Fin n) → Prop) (m : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), m ≤ G.edgeSet.ncard → P G

/-- The compulsory threshold of `P`: the least number of edges that forces `P` on `n` points. -/
noncomputable def compulsory (P : ∀ n, SimpleGraph (Fin n) → Prop) (n : ℕ) : ℕ :=
  sInf {m | Forces n (P n) m}

/-- Every property is forced by more edges than there are pairs of points. -/
theorem forces_compulsory (P : ∀ n, SimpleGraph (Fin n) → Prop) (n : ℕ) :
    Forces n (P n) (compulsory P n) := by
  sorry

/-- The presence of a tree of order `k`. -/
def ContainsTree (k n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ T : SimpleGraph (Fin k), T.IsTree ∧ T.IsContained G

/-- **Section 1** (`s1:comp-tree`). The compulsory threshold of a tree of order `k`, on
`n = q (k - 1) + r` points with `r < k - 1`, is `q binom(k-1, 2) + binom(r, 2) + 1`. -/
theorem compulsory_containsTree {k q r : ℕ} (hk : 2 ≤ k) (hr : r < k - 1) :
    compulsory (ContainsTree k) (q * (k - 1) + r) = q * (k - 1).choose 2 + r.choose 2 + 1 := by
  sorry

/-- **Section 1** (`s1:comp-tree:bound`). The number `⌊n (k - 2) / 2⌋ + 1` of edges forces a tree
of order `k`. -/
theorem compulsory_containsTree_le {k n : ℕ} (hk : 2 ≤ k) :
    compulsory (ContainsTree k) n ≤ n * (k - 2) / 2 + 1 := by
  sorry

/-- **Section 1** (`s1:comp-tree:equality`). The compulsory threshold of a tree of order `k` is
`⌊n (k - 2) / 2⌋ + 1` when `k - 1` divides `n`. -/
theorem compulsory_containsTree_of_dvd {k n : ℕ} (hk : 2 ≤ k) (h : k - 1 ∣ n) :
    compulsory (ContainsTree k) n = n * (k - 2) / 2 + 1 := by
  sorry

/-- **Section 1** (`s1:comp-tree:counterexample`). On `4` points, `4` edges force a tree of order
`4`, while `⌊4 · 2 / 2⌋ + 1 = 5`. -/
theorem compulsory_containsTree_four : compulsory (ContainsTree 4) 4 = 4 := by
  sorry

/-- **Section 1** (`s1:comp-cycle`). The compulsory threshold of the presence of at least one cycle
is `n`. -/
theorem compulsory_cycle {n : ℕ} (hn : 1 ≤ n) :
    compulsory (fun _ G => ¬ G.IsAcyclic) n = n := by
  sorry

/-- **Section 1** (`s1:turan`), Turán's theorem [11]. The largest number of edges of a graph with
`n` points without a complete subgraph of order `k`. -/
theorem extremalNumber_complete {k n : ℕ} (hk : 2 ≤ k) :
    (SimpleGraph.extremalNumber n (⊤ : SimpleGraph (Fin k)) : ℝ) =
      (k - 2 : ℝ) / (2 * (k - 1)) * (n ^ 2 - (n % (k - 1) : ℕ) ^ 2) + (n % (k - 1)).choose 2 := by
  sorry

/-- **Section 1** (`s1:turan:compulsory`). The compulsory threshold of a complete subgraph of order
`k` is one more than Turán's number. -/
theorem compulsory_complete {k n : ℕ} (hk : 2 ≤ k) :
    compulsory (fun _ G => (⊤ : SimpleGraph (Fin k)).IsContained G) n =
      SimpleGraph.extremalNumber n (⊤ : SimpleGraph (Fin k)) + 1 := by
  sorry

/-- **Section 1** (`s1:kst`). The compulsory threshold of a saturated even subgraph of type `(a, a)`
is of an order of magnitude not greater than `n^{2 - 1/a}`. -/
theorem compulsory_even_le {a : ℕ} (ha : 1 ≤ a) : ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    (compulsory (fun _ G => (completeBipartiteGraph (Fin a) (Fin a)).IsContained G) n : ℝ) ≤
      C * (n : ℝ) ^ (2 - 1 / (a : ℝ)) := by
  sorry

/-- **Section 1** (`s1:greater`). For every class of Theorem 1 with `k ≥ 3` the compulsory threshold
is of greater order of magnitude than the threshold of the random graph. -/
theorem compulsory_greater {k l : ℕ} {B : Set (SimpleGraph (Fin k))} (hk : 3 ≤ k)
    (hB : IsBalancedClass l B) :
    Tendsto (fun n : ℕ => (compulsory (ContainsSome B) n : ℝ) / (n : ℝ) ^ (2 - (k : ℝ) / l))
      atTop atTop := by
  sorry

/-- **Section 1** (`s1:greater:tree`). For trees of order `k ≥ 3` the compulsory threshold is of
greater order of magnitude than the threshold of Corollary 1. -/
theorem compulsory_greater_tree {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ => (compulsory (ContainsTree k) n : ℝ) /
      (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) atTop atTop := by
  sorry

/-- **Section 1** (`s1:greater:complete`). For complete subgraphs of order `k ≥ 3` the compulsory
threshold is of greater order of magnitude than the threshold of Corollary 4. -/
theorem compulsory_greater_complete {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ =>
      (compulsory (fun _ G => (⊤ : SimpleGraph (Fin k)).IsContained G) n : ℝ) /
        (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ)))) atTop atTop := by
  sorry

/-- **Section 1** (`s1:greater:even`). For saturated even subgraphs of type `(a, a)`, `a ≥ 2`, the
compulsory threshold is of greater order of magnitude than the threshold of Corollary 5. -/
theorem compulsory_greater_even {a : ℕ} (ha : 2 ≤ a) :
    Tendsto (fun n : ℕ =>
      (compulsory (fun _ G => (completeBipartiteGraph (Fin a) (Fin a)).IsContained G) n : ℝ) /
        (n : ℝ) ^ (2 - (a + a : ℝ) / (a * a))) atTop atTop := by
  sorry

/-- **Section 1** (`s1:greater:cycle`). For the presence of at least one cycle, which is not a class
of Theorem 1, the two thresholds have the same order of magnitude: the compulsory threshold is `n`,
and a random graph with `N ~ c n` edges, for every `c > 0`, contains a cycle with a probability that
does not tend to `0`. -/
theorem compulsory_cycle_same_order {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    0 < liminf (fun n => prob n (N n) fun G => ¬ G.IsAcyclic) atTop := by
  sorry

end Erdos1960
