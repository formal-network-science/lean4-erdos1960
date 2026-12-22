module

public import Erdos1960.External.Dirac.TopologicalK4
public import Erdos1960.Section1.Corollaries
public import Erdos1960.Section8.Theorem8b
public import Erdos1960.Section9.Theorem9b
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! # Section 10: remarks

The complementary graph, the independent points and the chromatic number of `Γ_{n,N}`, and the
appearance of a topological complete graph of order `4`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

variable {c : ℝ} {N : ℕ → ℕ}

/-- **Section 10** (`s10:compl`). `Γ_{n, binom(n,2) - N}` is the complementary graph of
`Γ_{n,N}`. -/
theorem prob_compl {n N : ℕ} (h : N ≤ n.choose 2) (A : SimpleGraph (Fin n) → Prop) :
    prob n (n.choose 2 - N) A = prob n N fun G => A Gᶜ := by
  sorry

/-- **Section 10** (`s10:missing-giant`). If `N(n) < binom(n, 2) - cn` with `c > 1/2`, the
complementary graph of `Γ_{n,N(n)}` contains a connected graph of order at least `~ G(c) n`. -/
theorem missing_giant (hc : 1 / 2 < c) (h : ∀ᶠ n in atTop, (N n : ℝ) + c * n ≤ n.choose 2) {η : ℝ}
    (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => giant c - η < (greatestComponent Gᶜ : ℝ) / n) atTop
      (𝓝 1) := by
  sorry

/-- **Section 10** (`s10:missing-giant:size`). If `N(n) = binom(n, 2) - cn + o(n)` with `c > 1/2`,
the greatest connected graph contained in the complementary graph of `Γ_{n,N(n)}` is of order
`~ G(c) n`. -/
theorem missing_giant_size (hc : 1 / 2 < c)
    (h : Tendsto (fun n => ((n.choose 2 : ℝ) - N n) / n) atTop (𝓝 c)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => |(greatestComponent Gᶜ : ℝ) / n - giant c| < η) atTop
      (𝓝 1) := by
  sorry

/-- **Section 10** (`s10:no-missing-giant`). If `N(n) = binom(n, 2) - cn + o(n)` with `0 < c < 1/2`,
this missing "giant" disappears. -/
theorem no_missing_giant (hc : 0 < c) (hc' : c < 1 / 2)
    (h : Tendsto (fun n => ((n.choose 2 : ℝ) - N n) / n) atTop (𝓝 c)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => (greatestComponent Gᶜ : ℝ) / n < η) atTop (𝓝 1) := by
  sorry

/-- **Section 10** (`s10:indep:clique`). A set of points is independent in a graph exactly when it
forms a complete subgraph of the complementary graph. -/
theorem isNIndepSet_iff_isContained_compl {n k : ℕ} (G : SimpleGraph (Fin n)) :
    (∃ s, G.IsNIndepSet k s) ↔ (⊤ : SimpleGraph (Fin k)).IsContained Gᶜ := by
  sorry

/-- **Section 10** (`s10:indep:none`). There are almost surely no `k` independent points in
`Γ_{n,N(n)}` if `N(n) = binom(n, 2) - o(n^{2(1 - 1/(k-1))})`. -/
theorem tendsto_prob_indep_zero {k : ℕ} (hk : 2 ≤ k) (hN : Admissible N)
    (h : (fun n => (n.choose 2 : ℝ) - N n) =o[atTop] fun n : ℕ =>
      (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ)))) :
    Tendsto (fun n => prob n (N n) fun G => ∃ s, G.IsNIndepSet k s) atTop (𝓝 0) := by
  sorry

/-- **Section 10** (`s10:indep:some`). There are almost surely `k` independent points in
`Γ_{n,N(n)}` if `N(n) = binom(n, 2) - ω_n n^{2(1 - 1/(k-1))}`, where `ω_n` tends arbitrarily slowly
to infinity. -/
theorem tendsto_prob_indep_one {k : ℕ} (hk : 2 ≤ k)
    (h : Tendsto (fun n => ((n.choose 2 : ℝ) - N n) / (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ)))) atTop
      atTop) :
    Tendsto (fun n => prob n (N n) fun G => ∃ s, G.IsNIndepSet k s) atTop (𝓝 1) := by
  sorry

/-- **Section 10** (`s10:chrom:forest`). If `N = o(n)`, `N ≥ 1`, almost surely the chromatic number
of `Γ_{n,N}` is `2`. -/
theorem tendsto_prob_chromaticNumber_two (h1 : ∀ᶠ n in atTop, 1 ≤ N n)
    (h : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ)) :
    Tendsto (fun n => prob n (N n) fun G => G.chromaticNumber = 2) atTop (𝓝 1) := by
  sorry

/-- **Section 10** (`s10:chrom:unicyclic`). The chromatic number of a connected graph having an
equal number of points and edges is `2` or `3` according to whether the only cycle contained in it
is of even or odd order. -/
theorem chromaticNumber_unicyclic {k j : ℕ} {G : SimpleGraph (Fin k)} (hG : G.Connected)
    (he : G.edgeSet.ncard = k) (hj : 3 ≤ j) (hc : (SimpleGraph.cycleGraph j).IsContained G) :
    G.chromaticNumber = if Even j then 2 else 3 := by
  sorry

/-- **Section 10** (`s10:chrom:subcritical`). For `N(n) ~ cn` with `0 < c < 1/2` almost surely the
chromatic number of `Γ_{n,N}` is at most `3`. -/
theorem tendsto_prob_chromaticNumber_le_three (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => G.chromaticNumber ≤ 3) atTop (𝓝 1) := by
  sorry

/-- **Section 10** (`s10:chrom:odd`). `Γ_{n,N(n)}` contains for `N(n) ~ n/2` almost surely a cycle
of odd order. -/
theorem tendsto_prob_odd_cycle (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => prob n (N n) fun G => ∃ k, 3 ≤ k ∧ Odd k ∧ 0 < cycleCount k G) atTop
      (𝓝 1) := by
  sorry

/-- **Section 10** (`s10:chrom:critical`). For `N(n) ~ n/2` almost surely the chromatic number of
`Γ_{n,N}` is at least `3`. -/
theorem tendsto_prob_three_le_chromaticNumber
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => prob n (N n) fun G => 3 ≤ G.chromaticNumber) atTop (𝓝 1) := by
  sorry

/-- **Section 10** (`s10:chrom:classes`). If the points of a graph can be coloured by `h` colours,
there are at least `n / h` independent points. -/
theorem exists_indepSet_of_colorable {n h : ℕ} {G : SimpleGraph (Fin n)} (hh : 0 < h)
    (hG : G.Colorable h) : ∃ s : Finset (Fin n), G.IsIndepSet s ∧ (n : ℝ) / h ≤ s.card := by
  sorry

/-- **Section 10** (`s10:chrom:dense`). For `N(n) = binom(n, 2) - o(n^{2(1 - 1/k)})`, `k ≥ 2`,
almost surely the chromatic number of `Γ_{n,N}` is greater than `n / k`. -/
theorem tendsto_prob_chromaticNumber_dense {k : ℕ} (hk : 2 ≤ k) (hN : Admissible N)
    (h : (fun n => (n.choose 2 : ℝ) - N n) =o[atTop] fun n : ℕ =>
      (n : ℝ) ^ (2 * (1 - 1 / (k : ℝ)))) :
    Tendsto (fun n => prob n (N n) fun G => ∀ h : ℕ, G.Colorable h → (n : ℝ) / k < h) atTop
      (𝓝 1) := by
  sorry

/-- **Section 10** (`s10:topk4`). The threshold for the appearance of a topological complete graph
of order `4` is `n/2`: if `N(n) ~ cn`, the probability of its presence tends to `0` for `c < 1/2`,
and to `1` for `c > 1/2`. -/
theorem topological_four_threshold (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (c < 1 / 2 → Tendsto (fun n => prob n (N n) fun G => G.ContainsTopologicalComplete 4) atTop
        (𝓝 0)) ∧
      (1 / 2 < c → Tendsto (fun n => prob n (N n) fun G => G.ContainsTopologicalComplete 4) atTop
        (𝓝 1)) := by
  sorry

end Erdos1960
