module

public import Erdos1960.Section5.Theorem5a
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Section 5: Theorems 5c, 5d and 5e

The mean number of the points that belong to cycles, and of those that belong to components with
exactly one cycle. When `N ~ cn` with `c < 1/2`, all components are, with probability tending to
`1`, trees or components with exactly one cycle. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

variable {c : ℝ} {N : ℕ → ℕ}

/-- **Theorem 5c** (`thm:5c`). If `N(n) ~ cn` with `0 < c < 1/2`, then the mean number of points
which belong to some cycle tends to `4c³ / (1 - 2c)`. -/
theorem theorem5c (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => mean n (N n) fun G => (cyclePoints G : ℝ)) atTop
      (𝓝 (4 * c ^ 3 / (1 - 2 * c))) := by
  sorry

/-- A connected graph has as many edges as points if and only if it contains exactly one cycle. -/
theorem connected_edges_eq_iff {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    G.edgeSet.ncard = Nat.card V ↔ allCycles G = 1 := by
  sorry

/-- The components with as many edges as points are those that contain exactly one cycle. -/
theorem edgesOf_eq_iff {n : ℕ} {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent) :
    edgesOf C = C.supp.ncard ↔ allCycles (G.induce C.supp) = 1 := by
  sorry

/-- **Theorem 5d** (`thm:5d`), (5.9). If `N(n) ~ cn` with `c > 0`, `c ≠ 1/2`, then the mean number
of those points which belong to components containing exactly one cycle tends to
`(1/2) ∑_{k ≥ 3} (2c e^{-2c})^k (1 + k/1! + k²/2! + … + k^{k-3} / (k-3)!)`. -/
theorem theorem5d (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => mean n (N n) fun G => (unicyclicPoints G : ℝ)) atTop
      (𝓝 (unicyclicSeries c)) := by
  sorry

/-- The series in (5.9) converges for `c ≠ 1/2`. -/
theorem summable_unicyclicSeries (hc : 0 < c) (hc' : c ≠ 1 / 2) :
    Summable fun k : ℕ => (2 * c * Real.exp (-(2 * c))) ^ (k + 3) *
      ∑ j ∈ range (k + 1), ((k + 3 : ℕ) : ℝ) ^ j / j.factorial := by
  sorry

/-- **Theorem 5d** (`thm:5d:critical`), (5.10). For `N = n/2 + o(n^{2/3})` the mean number of those
points which belong to components containing exactly one cycle is asymptotically
`(6^{1/3} Γ(1/3) / 12) n^{2/3}`. The paper prints `Γ(1/3) / 12`, without the factor `6^{1/3}`, and
assumes only `N ~ n/2`. -/
theorem theorem5d_critical
    (hN : (fun n => (N n : ℝ) - n / 2) =o[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) :
    (fun n => mean n (N n) fun G => (unicyclicPoints G : ℝ)) ~[atTop] fun n : ℕ =>
      (6 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3) / 12 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  sorry

/-- **Section 5** (`s5:remark`). The series in (5.9) is asymptotically `1 / (2 (1 - 2c)²)` when `c`
tends to `1/2`. -/
theorem unicyclicSeries_isEquivalent :
    unicyclicSeries ~[𝓝[≠] (1 / 2)] fun c => 1 / (2 * (1 - 2 * c) ^ 2) := by
  sorry

/-- `ψ_{n,N}`: the number of points of `G` that belong to components with more edges than points and
with less than `s` points. -/
noncomputable def complexPoints {V : Type*} (s : ℝ) (G : SimpleGraph V) : ℕ :=
  {v : V | (G.connectedComponentMk v).supp.ncard < edgesOf (G.connectedComponentMk v) ∧
    ((G.connectedComponentMk v).supp.ncard : ℝ) < s}.ncard

/-- **Theorem 5e** (`thm:5e:mean`), the estimate of its proof. If `N(n) ~ cn` with `0 < c < 1/2`,
the mean number of points that belong to components with more edges than points and with less than
`√(log n)` points is `O(n^{(log 2)/2 - 1})`. -/
theorem mean_complexPoints_isBigO (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (fun n => mean n (N n) fun G => (complexPoints √(Real.log n) G : ℝ)) =O[atTop] fun n : ℕ =>
      (n : ℝ) ^ (Real.log 2 / 2 - 1) := by
  sorry

/-- **Theorem 5e** (`thm:5e:large`), a step of its proof, by Theorem 4c. If `N(n) ~ cn` with
`0 < c < 1/2`, the probability that a component with more than `√(log n)` points is not a tree tends
to `0`. -/
theorem tendsto_prob_large_not_isTree (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => ∃ C : G.ConnectedComponent,
      √(Real.log n) < C.supp.ncard ∧ ¬ (G.induce C.supp).IsTree) atTop (𝓝 0) := by
  sorry

/-- **Theorem 5e** (`thm:5e`). For `N(n) ~ cn` with `0 < c < 1/2` all components of `Γ_{n,N(n)}`
are, with probability tending to `1`, either trees or components containing exactly one cycle. -/
theorem theorem5e (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => ∀ C : G.ConnectedComponent,
      (G.induce C.supp).IsTree ∨ edgesOf C = C.supp.ncard) atTop (𝓝 1) := by
  sorry

end Erdos1960
