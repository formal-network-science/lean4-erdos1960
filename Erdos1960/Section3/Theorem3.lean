module

public import Erdos1960.Introduction.Thresholds
public import Erdos1960.Section1.Theorem1
public import Erdos1960.Section2.Lemma1
public import Erdos1960.Section3.Moments

/-! # Section 3: Theorems 3a, 3b and 3c

When `N ~ cn`, the number of cycles of order `k`, the number of isolated cycles of order `k` and the
number of components with `k` points and `k` edges have Poisson distributions in the limit. -/

@[expose] public section

namespace Erdos1960

open Filter Topology

variable {k : ℕ} {c : ℝ} {N : ℕ → ℕ}

/-- **Theorem 3a** (`thm:3a`). If `N(n) ~ cn` with `c > 0`, and `γ_k` denotes the number of cycles
of order `k` contained in `Γ_{n,N}`, then the distribution of `γ_k` tends to the Poisson
distribution with mean value `λ = (2c)^k / 2k`. -/
theorem theorem3a (hk : 3 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => cycleCount k G = j) atTop
      (𝓝 (((2 * c) ^ k / (2 * k)) ^ j * Real.exp (-((2 * c) ^ k / (2 * k))) / j.factorial)) := by
  sorry

/-- **Theorem 3a** (`thm:3a:distribution`). The threshold distribution corresponding to the
threshold function `A(n) = n` for the property that the graph contains a cycle of order `k` is
`1 - e^{-(2c)^k / 2k}`. -/
theorem isRegularThreshold_cycle (hk : 3 ≤ k) :
    IsRegularThreshold (fun n G => (SimpleGraph.cycleGraph k).IsContained G) (fun n => n)
      (fun c => 1 - Real.exp (-((2 * c) ^ k / (2 * k)))) := by
  sorry

/-- **Theorem 3b** (`thm:3b`). If `N(n) ~ cn` with `c > 0`, and `γ*_k` denotes the number of
isolated cycles of order `k` contained in `Γ_{n,N}`, then the distribution of `γ*_k` tends to the
Poisson distribution with mean value `μ = (2c e^{-2c})^k / 2k`. -/
theorem theorem3b (hk : 3 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => isolatedCycleCount k G = j) atTop
      (𝓝 (((2 * c * Real.exp (-(2 * c))) ^ k / (2 * k)) ^ j *
        Real.exp (-((2 * c * Real.exp (-(2 * c))) ^ k / (2 * k))) / j.factorial)) := by
  sorry

/-- **Section 3** (`s3:remark:max`). The limit `1 - e^{-μ}` of the probability of an isolated cycle
of order `k` reaches its maximum `1 - e^{-1/(2k e^k)}` for `c = 1/2`, and then decreases. -/
theorem isolatedCycle_limit_max (hk : 3 ≤ k) :
    (∀ c : ℝ, 0 ≤ c → 1 - Real.exp (-((2 * c * Real.exp (-(2 * c))) ^ k / (2 * k))) ≤
        1 - Real.exp (-(1 / (2 * k * Real.exp k)))) ∧
      1 - Real.exp (-((2 * (1 / 2) * Real.exp (-(2 * (1 / 2 : ℝ)))) ^ k / (2 * k))) =
        1 - Real.exp (-(1 / (2 * k * Real.exp k))) ∧
      StrictAntiOn (fun c : ℝ => 1 - Real.exp (-((2 * c * Real.exp (-(2 * c))) ^ k / (2 * k))))
        (Set.Ici (1 / 2)) := by
  sorry

/-- **Section 3** (`s3:remark`). The probability that `Γ_{n,N}` contains an isolated cycle of order
`k` never approaches `1`: for large `n` it is, for every `N`, at most
`1 - e^{-1/(2k e^k)} + ε`. -/
theorem prob_isolatedCycle_lt (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ N ≤ n.choose 2, prob n N (fun G => 0 < isolatedCycleCount k G) <
      1 - Real.exp (-(1 / (2 * k * Real.exp k))) + ε := by
  sorry

/-- **Section 3** (`s3:remark:threshold`). For isolated cycles of order `k` there is no threshold in
the ordinary sense. -/
theorem not_isThreshold_isolatedCycle (hk : 3 ≤ k) :
    ¬ ∃ A : ℕ → ℝ, IsThreshold (fun _ G => 0 < isolatedCycleCount k G) A := by
  sorry

/-- **Theorem 3c** (`thm:3c`). If `N(n) ~ cn` with `c > 0`, and `δ_k` denotes the number of
components of `Γ_{n,N}` that consist of `k ≥ 3` points and `k` edges, then the distribution of `δ_k`
tends to the Poisson distribution with mean value
`ω = ((2c e^{-2c})^k / 2k) (1 + k + k²/2! + … + k^{k-3} / (k-3)!)`. -/
theorem theorem3c (hk : 3 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => componentCount k k G = j) atTop
      (𝓝 (unicyclicParameter k c ^ j * Real.exp (-unicyclicParameter k c) / j.factorial)) := by
  sorry

/-- **Section 3** (`s3:similar`). Similar results hold for other types of subgraphs, for example the
complete subgraphs of order `k`: if `N(n) ~ c n^{2(1 - 1/(k-1))}` with `c > 0`, the distribution of
their number tends to the Poisson distribution with mean value `(2c)^{binom(k, 2)} / k!`. -/
theorem tendsto_prob_completeCount (hk : 3 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => N n / (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ)))) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => copies {(⊤ : SimpleGraph (Fin k))} G = j) atTop
      (𝓝 (((2 * c) ^ k.choose 2 / k.factorial) ^ j *
        Real.exp (-((2 * c) ^ k.choose 2 / k.factorial)) / j.factorial)) := by
  sorry

end Erdos1960
