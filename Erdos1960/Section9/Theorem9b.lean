module

public import Erdos1960.Section7.Theorem7c
public import Erdos1960.Section9.Theorem9a

/-! # Section 9: Theorem 9b

The size of the greatest component of `Γ_{n,N}`: of order `log n` for `N ~ cn` with `c < 1/2`, of
order `n^{2/3}` for `N = n/2 + O(n^{2/3})`, and asymptotically `G(c) n` for `c > 1/2`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

variable {c : ℝ} {N : ℕ → ℕ}

/-- **Theorem 9b** (`thm:9b`). Let `ϱ_{n,N}` denote the size of the greatest component of `Γ_{n,N}`.
If `N(n) ~ cn` with `c > 1/2`, then for any `η > 0` the quotient `ϱ_{n,N(n)} / n` differs from
`G(c) = 1 - x(c) / 2c` by less than `η`, with probability tending to `1`. -/
theorem theorem9b (hc : 1 / 2 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {η : ℝ}
    (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => |(greatestComponent G : ℝ) / n - giant c| < η) atTop
      (𝓝 1) := by
  sorry

/-- **Section 9** (`s9:giant`). `0 < G(c) < 1` for `c > 1/2`, and `G(c)` tends to `1` when `c` tends
to infinity. -/
theorem giant_pos_lt_one : (∀ c : ℝ, 1 / 2 < c → 0 < giant c ∧ giant c < 1) ∧
    Tendsto giant atTop (𝓝 1) := by
  sorry

/-- **Section 9** (`s9:almost-all`). If `N(n) ~ cn` with `c > 1/2`, all but `o(n)` points of
`Γ_{n,N(n)}` belong either to a component which is a tree, of size at most
`(1/α_n) (log n - (5/2) log log n) + ω_n`, or to a single component, whose size divided by `n`
differs from `G(c)` by less than `η`. -/
theorem almost_all_points (hc : 1 / 2 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => ∃ C₀ : G.ConnectedComponent,
      |(C₀.supp.ncard : ℝ) / n - giant c| < η ∧
      ({v : Fin n | G.connectedComponentMk v ≠ C₀ ∧
        ¬ ((G.induce (G.connectedComponentMk v).supp).IsTree ∧
          ((G.connectedComponentMk v).supp.ncard : ℝ) ≤
            treeSize (alpha (N n / n)) n + ω n)}.ncard : ℝ) < η * n) atTop (𝓝 1) := by
  sorry

/-- **Section 9** (`s9:number-of-trees`). If `N(n) ~ cn` with `c > 0`, there are approximately
`(n / 2c) (k^{k-2} / k!) (2c e^{-2c})^k` isolated trees of order `k`. -/
theorem treeCount_law_of_large_numbers (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => |(treeCount k G : ℝ) / n -
      1 / (2 * c) * ((k : ℝ) ^ (k - 2) / k.factorial * (2 * c * Real.exp (-2 * c)) ^ k)| < η) atTop
      (𝓝 1) := by
  sorry

/-- **Section 9** (`s9:summary:subcritical`). For `N(n) ~ cn` with `0 < c < 1/2`, the largest
component is of order `log n`: its size divided by `log n` tends to `1/α` in probability. -/
theorem greatestComponent_subcritical (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G =>
      |(greatestComponent G : ℝ) / Real.log n - 1 / alpha c| < η) atTop (𝓝 1) := by
  sorry

/-- **Section 9** (`s9:summary:critical`). For `N(n) = n/2 + O(n^{2/3})` the largest component is of
order `n^{2/3}`. The paper assumes only `N ~ n/2`. -/
theorem greatestComponent_critical
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => (n : ℝ) ^ (2 / 3 : ℝ) / ω n ≤ greatestComponent G ∧
      (greatestComponent G : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) * ω n) atTop (𝓝 1) := by
  sorry

/-- **(9.18)** (`eq:9.18`). The probability that the greatest component does not exceed
`(1 - α) n`. -/
theorem equation9_18 {n N : ℕ} (hn : 0 < n) (h : N ≤ n.choose 2) {α : ℝ} (hα : 0 < α)
    (hα' : α < 1) :
    (prob n N fun G => (greatestComponent G : ℝ) ≤ (1 - α) * n) ≤ 2 ^ n * (1 - α / 2) ^ N ∧
      (2 : ℝ) ^ n * (1 - α / 2) ^ N ≤ 2 ^ n * Real.exp (-(N * α / 2)) := by
  sorry

/-- **(9.19), (9.20)** (`eq:9.19`). If `N(n) ~ cn` with `αc > log 4`, the greatest component has at
least `(1 - α) n` points, with probability tending to `1`. -/
theorem equation9_19 {α : ℝ} (hα : 0 < α) (hα' : α < 1) (hc : Real.log 4 < α * c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => (greatestComponent G : ℝ) ≤ (1 - α) * n) atTop (𝓝 0) ∧
      Tendsto (fun n => prob n (N n) fun G => (1 - α) * n ≤ (greatestComponent G : ℝ)) atTop
        (𝓝 1) := by
  sorry

end Erdos1960
