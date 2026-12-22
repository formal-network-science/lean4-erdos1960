module

public import Erdos1960.Section2.Lemma1
public import Erdos1960.Section5.Theorem5a

/-! # Section 5: Theorem 5b, and the number of cycles at `N ~ n/2`

The limit of the probability that `Γ_{n,N}` contains a cycle, and the law of large numbers for the
number of all cycles when `N = n/2 + O(n^{2/3})`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

variable {c : ℝ} {N : ℕ → ℕ}

/-- **Theorem 5b** (`thm:5b`). Let `K` denote the property that a graph contains at least one cycle.
If `N(n) ~ cn` with `0 < c ≤ 1/2`, then the probability of `K` tends to `1 - √(1-2c) e^{c+c²}`. -/
theorem theorem5b (hc : 0 < c) (hc' : c ≤ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => ¬ G.IsAcyclic) atTop
      (𝓝 (1 - √(1 - 2 * c) * Real.exp (c + c ^ 2))) := by
  sorry

/-- **Theorem 5b** (`thm:5b:almost-sure`). For `c = 1/2` it is almost sure that `Γ_{n,N(n)}` contains
at least one cycle. -/
theorem theorem5b_critical (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => prob n (N n) fun G => ¬ G.IsAcyclic) atTop (𝓝 1) := by
  sorry

/-- **Theorem 5b** (`thm:5b:less`). For `c < 1/2` the limit of the probability of a cycle is less
than `1`. -/
theorem theorem5b_limit_lt (hc : 0 < c) (hc' : c < 1 / 2) :
    1 - √(1 - 2 * c) * Real.exp (c + c ^ 2) < 1 := by
  sorry

/-- For `N ≤ n/2 + O(n^{2/3})` no cycle is longer than `ω_n n^{1/3}`, with probability tending to
`1`, if `ω_n` tends arbitrarily slowly to infinity. -/
theorem tendsto_prob_longCycle {a : ℝ}
    (hN : ∀ᶠ n in atTop, (N n : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G =>
      ∃ k : ℕ, 3 ≤ k ∧ ω n * (n : ℝ) ^ (1 / 3 : ℝ) < k ∧ 0 < cycleCount k G) atTop (𝓝 0) := by
  sorry

/-- **(5.5)** (`eq:5.5`). For `N = n/2 + O(n^{2/3})` the number of all cycles, divided by `log n`,
tends to `1/6` in probability. -/
theorem equation5_5
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => prob n (N n) fun G => |(allCycles G : ℝ) / Real.log n - 1 / 6| < ε) atTop
      (𝓝 1) := by
  sorry

end Erdos1960
