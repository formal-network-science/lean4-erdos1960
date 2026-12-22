module

public import Erdos1960.Introduction.Thresholds
public import Erdos1960.Section2.Lemma1
public import Erdos1960.Section2.Moments

/-! # Section 2: Theorem 2c, and the connectedness of the random graph

At the second threshold of the trees of order `k`, their number is again asymptotically Poisson. For
`k = 1` this gives the limit distribution (6) of the paper [7] for the connectedness of the random
graph. -/

@[expose] public section

namespace Erdos1960

open Filter Topology

variable {k : ℕ}

/-- **(2.31)** (`eq:2.31`). `N(n) = n log n / 2k + ((k-1)/2k) n log log n + yn + o(n)`. -/
def Condition2_31 (k : ℕ) (y : ℝ) (N : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ => (N n - 1 / (2 * k) * n * Real.log n -
    (k - 1 : ℝ) / (2 * k) * n * Real.log (Real.log n)) / n) atTop (𝓝 y)

/-- **Theorem 2c** (`thm:2c`). Under the condition (2.31), the distribution of the number `τ_k` of
isolated trees of order `k` in `Γ_{n,N(n)}` tends to the Poisson distribution with mean value
`λ = e^{-2ky} / (k · k!)`. -/
theorem theorem2c (hk : 1 ≤ k) {y : ℝ} {N : ℕ → ℕ} (hN : Condition2_31 k y N) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => treeCount k G = j) atTop
      (𝓝 ((Real.exp (-2 * k * y) / (k * k.factorial)) ^ j *
        Real.exp (-(Real.exp (-2 * k * y) / (k * k.factorial))) / j.factorial)) := by
  sorry

/-- **Theorem 2c** (`thm:2c:mean`), the first step of its proof: the mean value of `τ_k` tends to
`λ`. -/
theorem tendsto_mean_treeCount_2c (hk : 1 ≤ k) {y : ℝ} {N : ℕ → ℕ} (hN : Condition2_31 k y N) :
    Tendsto (fun n => mean n (N n) fun G => (treeCount k G : ℝ)) atTop
      (𝓝 (Real.exp (-2 * k * y) / (k * k.factorial))) := by
  sorry

/-- **(6)** (`eq:6`), the theorem of [7]. If `N(n) = (1/2) n log n + yn + o(n)`, the probability that
the random graph is connected tends to `e^{-e^{-2y}}`. -/
theorem equation6 {y : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ => (N n - 1 / 2 * n * Real.log n) / n) atTop (𝓝 y)) :
    Tendsto (fun n => prob n (N n) SimpleGraph.Connected) atTop
      (𝓝 (Real.exp (-Real.exp (-2 * y)))) := by
  sorry

/-- **Introduction** (`eq:6:sharp`), the theorem of [7]. The pair `(1/2) n log n`, `n` is a pair of
sharp threshold functions of the property that the graph is connected, and the sharp-threshold
distribution function is `e^{-e^{-2y}}`. -/
theorem isRegularSharpThreshold_connected :
    IsRegularSharpThreshold (fun n (G : SimpleGraph (Fin n)) => G.Connected)
      (fun n => 1 / 2 * n * Real.log n) (fun n => n) fun y => Real.exp (-Real.exp (-2 * y)) := by
  sorry

end Erdos1960
