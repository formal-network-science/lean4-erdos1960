module

public import Erdos1960.Section2.Moments

/-! # Section 2: the functions `m_k`

The mean number of isolated trees of order `k` is asymptotically `n m_k(2N / n)`. The function `m_k`
increases up to `(k-1)/k` and then decreases, so that the mean number of trees of order `k` is
largest for `N ~ (n/2)(1 - 1/k)`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

variable {k : ℕ}

/-- **Section 2** (`s2:mk:increasing`). `m_k` increases for `t < (k-1)/k`. -/
theorem m_strictMonoOn (hk : 1 ≤ k) : StrictMonoOn (m k) (Set.Icc 0 ((k - 1 : ℝ) / k)) := by
  sorry

/-- **Section 2** (`s2:mk:decreasing`). `m_k` decreases for `t > (k-1)/k`. -/
theorem m_strictAntiOn (hk : 1 ≤ k) : StrictAntiOn (m k) (Set.Ici ((k - 1 : ℝ) / k)) := by
  sorry

/-- **Section 2** (`s2:mk:order`). `m_k(t) ≥ m_{k+1}(t)` for every `t > 0`. -/
theorem m_succ_le (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) : m (k + 1) t ≤ m k t := by
  sorry

/-- **Section 2** (`s2:max`). For a given `n` the mean number of isolated trees of order `k` reaches
its maximum for `N ~ (n/2)(1 - 1/k)`, and the maximum is asymptotically
`n (1 - 1/k)^{k-1} e^{-(k-1)} k^{k-2} / k!`. -/
theorem tendsto_of_isMax (hk : 1 ≤ k) {N : ℕ → ℕ} (hN : ∀ n, N n ≤ n.choose 2)
    (hmax : ∀ n, ∀ N' ≤ n.choose 2, mean n N' (fun G => (treeCount k G : ℝ)) ≤
      mean n (N n) fun G => (treeCount k G : ℝ)) :
    Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 ((1 - 1 / k) / 2)) ∧
      (fun n => mean n (N n) fun G => (treeCount k G : ℝ)) ~[atTop] fun n : ℕ =>
        n * ((1 - 1 / k) ^ (k - 1) * Real.exp (-(k - 1 : ℝ)) *
          (k : ℝ) ^ (k - 2) / k.factorial) := by
  sorry

/-- **Section 2** (`s2:max:large`). For large values of `k` the maximum is asymptotically
`n / (√(2π) k^{5/2})`. -/
theorem max_coefficient_isEquivalent :
    (fun k : ℕ => (1 - 1 / k : ℝ) ^ (k - 1) * Real.exp (-(k - 1 : ℝ)) * (k : ℝ) ^ (k - 2) /
      k.factorial) ~[atTop] fun k : ℕ => 1 / (√(2 * Real.pi) * (k : ℝ) ^ (5 / 2 : ℝ)) := by
  sorry

end Erdos1960
