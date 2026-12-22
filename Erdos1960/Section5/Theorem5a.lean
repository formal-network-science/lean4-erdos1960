module

public import Erdos1960.Section3.Moments
public import Erdos1960.Section4.Theorem4d

/-! # Section 5: the number of all cycles

The mean number `M(H_{n,N})` of all cycles of `Γ_{n,N}` has a finite limit when `N ~ cn` with
`c < 1/2`, and grows like `(log n) / 4` for `N = n/2 + O(√n)`. In probability the number of cycles is
`(log n) / 6`: no cycle is much longer than `n^{1/3}`, and the longer ones make a contribution to the
mean that comes from rare events. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

variable {c : ℝ} {N : ℕ → ℕ}

/-- `H_{n,N}`: the number of all cycles contained in `G`. -/
noncomputable def allCycles {V : Type*} (G : SimpleGraph V) : ℕ :=
  {H : G.Subgraph | ∃ k, 3 ≤ k ∧ Nonempty (SimpleGraph.cycleGraph k ≃g H.coe)}.ncard

/-- **Section 5** (`s5:sum`). `H_{n,N} = ∑ γ_k`. -/
theorem allCycles_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    allCycles G = ∑ k ∈ Icc 3 n, cycleCount k G := by
  sorry

/-- **(5.3)** (`eq:5.3`). `M(γ_k) = ((2N/n)^k / 2k) (1 + O(k²/n))`, for `N / n` above a positive
number. -/
theorem equation5_3 {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, ∀ n N k : ℕ, 3 ≤ k → k ≤ n →
    N ≤ n.choose 2 → a ≤ (N : ℝ) / n →
      |mean n N (fun G => (cycleCount k G : ℝ)) - (2 * N / n : ℝ) ^ k / (2 * k)| ≤
        C * ((k : ℝ) ^ 2 / n) * ((2 * N / n : ℝ) ^ k / (2 * k)) := by
  sorry

/-- **Theorem 5a** (`thm:5a`), (5.1). If `N(n) ~ cn` with `0 < c < 1/2`, then the mean number of all
cycles contained in `Γ_{n,N}` tends to `(1/2) log (1 / (1 - 2c)) - c - c²`. -/
theorem theorem5a (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => mean n (N n) fun G => (allCycles G : ℝ)) atTop
      (𝓝 (1 / 2 * Real.log (1 / (1 - 2 * c)) - c - c ^ 2)) := by
  sorry

/-- **Section 5** (`thm:5a:unbounded`). The mean number of all cycles does not remain bounded if
`N(n) ~ n/2`. -/
theorem tendsto_mean_allCycles_atTop (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => mean n (N n) fun G => (allCycles G : ℝ)) atTop atTop := by
  sorry

/-- **(5.4)** (`eq:5.4`). `M(γ_k) ~ e^{-3k²/2n} / 2k` for `k = o(n^{2/3})`, when `(2N/n - 1) k` tends
to `0`. -/
theorem equation5_4 {k : ℕ → ℕ} (hN : Admissible N) (h3 : ∀ᶠ n in atTop, 3 ≤ k n)
    (hk : (fun n => (k n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ))
    (h : Tendsto (fun n => (2 * N n / n - 1 : ℝ) * k n) atTop (𝓝 0))
    (h0 : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    (fun n => mean n (N n) fun G => (cycleCount (k n) G : ℝ)) ~[atTop] fun n =>
      1 / (2 * k n) * Real.exp (-(3 * (k n : ℝ) ^ 2 / (2 * n))) := by
  sorry

/-- **Section 5** (`eq:5.4:sum`). `∑ e^{-3k²/2n} / 2k ~ (log n) / 4`. -/
theorem sum_exp_isEquivalent :
    (fun n : ℕ => ∑ k ∈ Icc 3 n, 1 / (2 * k : ℝ) * Real.exp (-(3 * (k : ℝ) ^ 2 / (2 * n)))) ~[atTop]
      fun n : ℕ => 1 / 4 * Real.log n := by
  sorry

/-- **Theorem 5a** (`thm:5a:critical`), (5.2). For `N = n/2 + O(√n)` the mean number of all cycles
is asymptotically `(log n) / 4`. -/
theorem theorem5a_critical (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => √n) :
    (fun n => mean n (N n) fun G => (allCycles G : ℝ)) ~[atTop] fun n : ℕ =>
      1 / 4 * Real.log n := by
  sorry

/-- **Section 5** (`s5:4.18`). (4.18) is not true for `N ~ n/2`: the mean number of points that do
not belong to isolated trees tends to infinity. -/
theorem tendsto_sub_mean_treePoints (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n : ℕ => (n : ℝ) - mean n (N n) fun G => (treePoints G : ℝ)) atTop atTop := by
  sorry

end Erdos1960
