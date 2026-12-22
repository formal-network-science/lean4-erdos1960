module

public import Erdos1960.External.Renyi1959Connected.Unicyclic
public import Erdos1960.Model.Prob

/-! # Section 3: the mean numbers of cycles and of components with one cycle

The formulas (3.8), (3.9) and (3.11) for the mean number of cycles, of isolated cycles and of
components with as many edges as points, and the asymptotic formulas (3.13) and (3.14). -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset
open External.Renyi1959Connected (theta)

variable {k n N : ℕ}

/-- `γ*_k`: the number of isolated cycles of order `k` in `G`, the components that are cycles with
`k` points. -/
noncomputable def isolatedCycleCount {V : Type*} (k : ℕ) (G : SimpleGraph V) : ℕ :=
  {C : G.ConnectedComponent | C.supp.ncard = k ∧
    Nonempty (SimpleGraph.cycleGraph k ≃g G.induce C.supp)}.ncard

/-- The probability that `k` given points are the points of a component with `k` given edges. -/
noncomputable def isolatedProb (n N k : ℕ) : ℝ :=
  if k ≤ N then (((n - k).choose 2).choose (N - k) : ℝ) / (n.choose 2).choose N else 0

/-- **Section 3** (`s3:cycles`). From `k` given points one can form `(k-1)! / 2` cycles of order
`k`. -/
theorem card_cycles (hk : 3 ≤ k) :
    {H : SimpleGraph (Fin k) | Nonempty (SimpleGraph.cycleGraph k ≃g H)}.ncard =
      (k - 1).factorial / 2 := by
  sorry

/-- **(3.8)** (`eq:3.8:exact`), the exact value. -/
theorem mean_cycleCount (hk : 3 ≤ k) (h : N ≤ n.choose 2) :
    mean n N (fun G => (cycleCount k G : ℝ)) =
      1 / 2 * n.choose k * (k - 1).factorial * edgeProb n N k := by
  sorry

/-- **(3.8)** (`eq:3.8`), the asymptotic value, for a fixed `k` and `N = O(n)`. -/
theorem equation3_8 (hk : 3 ≤ k) {N : ℕ → ℕ} (hN : Admissible N) (hinf : Tendsto N atTop atTop)
    (hO : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)) :
    (fun n => mean n (N n) fun G => (cycleCount k G : ℝ)) ~[atTop] fun n =>
      (2 * N n / n : ℝ) ^ k / (2 * k) := by
  sorry

/-- **(3.9)** (`eq:3.9:exact`), the exact value. -/
theorem mean_isolatedCycleCount (hk : 3 ≤ k) (h : N ≤ n.choose 2) :
    mean n N (fun G => (isolatedCycleCount k G : ℝ)) =
      1 / 2 * n.choose k * (k - 1).factorial * isolatedProb n N k := by
  sorry

/-- **(3.9)** (`eq:3.9`), the asymptotic value, for a fixed `k` and `N = O(n)`. -/
theorem equation3_9 (hk : 3 ≤ k) {N : ℕ → ℕ} (hN : Admissible N) (hinf : Tendsto N atTop atTop)
    (hO : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)) :
    (fun n => mean n (N n) fun G => (isolatedCycleCount k G : ℝ)) ~[atTop] fun n =>
      (2 * N n / n * Real.exp (-(2 * N n / n)) : ℝ) ^ k / (2 * k) := by
  sorry

/-- **(3.11)** (`eq:3.11:exact`), the exact value of the mean number of components with `k` points
and `k` edges. -/
theorem mean_componentCount (hk : 3 ≤ k) (h : N ≤ n.choose 2) :
    mean n N (fun G => (componentCount k k G : ℝ)) =
      n.choose k * theta k * isolatedProb n N k := by
  sorry

/-- **(3.11)** (`eq:3.11`), the asymptotic value, for a fixed `k` and `N = O(n)`. -/
theorem equation3_11 (hk : 3 ≤ k) {N : ℕ → ℕ} (hN : Admissible N) (hinf : Tendsto N atTop atTop)
    (hO : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)) :
    (fun n => mean n (N n) fun G => (componentCount k k G : ℝ)) ~[atTop] fun n =>
      (2 * N n / n * Real.exp (-(2 * N n / n)) : ℝ) ^ k / (2 * k) *
        ∑ j ∈ range (k - 2), (k : ℝ) ^ j / j.factorial := by
  sorry

/-- **(3.7)** (`eq:3.7`). The limit of the mean number of components with `k` points and `k` edges,
when `N ~ cn`. -/
noncomputable def unicyclicParameter (k : ℕ) (c : ℝ) : ℝ :=
  (2 * c * Real.exp (-(2 * c))) ^ k / (2 * k) * ∑ j ∈ range (k - 2), (k : ℝ) ^ j / j.factorial

/-- **(3.13)** (`eq:3.13`). For large values of `k`, the limit of `M(δ_k)` when `N ~ cn` is
asymptotically `(2c e^{1 - 2c})^k / 4k`. -/
theorem equation3_13 {c : ℝ} (hc : 0 < c) :
    (fun k => unicyclicParameter k c) ~[atTop] fun k : ℕ =>
      (2 * c * Real.exp (1 - 2 * c)) ^ k / (4 * k) := by
  sorry

/-- **(3.14)** (`eq:3.14`). For `N ~ n/2` and large values of `k`, `k = o(n^{3/4})`,
`M(δ_k) ~ e^{-k³/6n²} / 4k`. With `ε = 2N/n - 1`, it is assumed that `ε² k` and `ε k² / n` tend to
`0`. -/
theorem equation3_14 {N k : ℕ → ℕ} (hN : Admissible N) (hinf : Tendsto k atTop atTop)
    (hk : (fun n => (k n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ))
    (h₁ : Tendsto (fun n => (2 * N n / n - 1 : ℝ) ^ 2 * k n) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => (2 * N n / n - 1 : ℝ) * (k n : ℝ) ^ 2 / n) atTop (𝓝 0)) :
    (fun n => mean n (N n) fun G => (componentCount (k n) (k n) G : ℝ)) ~[atTop] fun n =>
      Real.exp (-(k n : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2)) / (4 * k n) := by
  sorry

end Erdos1960
