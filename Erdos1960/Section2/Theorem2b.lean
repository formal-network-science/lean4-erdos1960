module

public import Erdos1960.External.Jordan1939.Stirling
public import Erdos1960.Section2.Maximum
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Section 2: Theorem 2b

Between its two thresholds, the number of isolated trees of order `k` is asymptotically normal. Its
variance is asymptotically `s_k(2N/n)² M_{n,N}`. The factor `s_k²` tends to `1` when `N / n` tends
to infinity, and for `k ≥ 3` when `N / n` tends to `0`: there the theorem holds with the
normalization `√M_{n,N}` of the paper. When `N` is of the order of magnitude `n` the factor differs
from `1` in general, and the normalization is the true standard deviation. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics MeasureTheory

variable {k : ℕ}

theorem varianceRatio_pos (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) : 0 < varianceRatio k t := by
  sorry

/-- **Section 2** (`s2:equiv`). The conditions (2.19) and (2.20) are equivalent to the single
condition that `M_{n,N(n)}` tends to infinity. -/
theorem conditions_iff (hk : 2 ≤ k) (N : ℕ → ℕ) :
    Condition2_19 k N ∧ Condition2_20 k N ↔
      Tendsto (fun n => treeMean k n (N n)) atTop atTop := by
  sorry

/-- **Section 2** (`s2:equiv:one`). For `k = 1` the condition (2.20) alone is equivalent to the
condition that `M_{n,N(n)}` tends to infinity. -/
theorem condition_iff_one (N : ℕ → ℕ) :
    Condition2_20 1 N ↔ Tendsto (fun n => treeMean 1 n (N n)) atTop atTop := by
  sorry

/-- **Section 2** (`s2:equiv:mean`). `M(τ_k) ~ M_{n,N}`, when `N(n)` tends to infinity and is of
smaller order than `n^{3/2}`, as it is whenever `M_{n,N(n)}` tends to infinity. -/
theorem mean_treeCount_isEquivalent (hk : 1 ≤ k) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (h : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :
    (fun n => mean n (N n) fun G => (treeCount k G : ℝ)) ~[atTop] fun n => treeMean k n (N n) := by
  sorry

/-- **(2.26)** (`eq:2.26`). The moments of the number of isolated trees of order `k`, with a bound
that depends only on `k`. -/
theorem equation2_26 (hk : 1 ≤ k) : ∃ C : ℝ, ∀ r n N : ℕ, 1 ≤ r → 0 < N → N ≤ n.choose 2 →
    error r n N ≤ 1 →
      |mean n N (fun G => (treeCount k G : ℝ) ^ r) -
        ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) * treeMean k n N ^ j| ≤
        C * error r n N *
          ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) * treeMean k n N ^ j := by
  sorry

/-- **Section 2** (`s2:poisson-normal`). The Poisson distribution approaches the normal distribution
when its mean value `λ` tends to infinity. -/
theorem tendsto_poisson_normal (x : ℝ) :
    Tendsto (fun a : ℝ => ∑' k : ℕ, if ((k : ℝ) - a) / √a < x then
      a ^ k * Real.exp (-a) / k.factorial else 0) atTop (𝓝 (Phi x)) := by
  sorry

/-- **(2.30)** (`eq:2.30`). The moments of the Poisson distribution, appropriately normalized, tend
to those of the normal distribution. -/
theorem equation2_30 (r : ℕ) :
    Tendsto (fun a : ℝ => 1 / a ^ ((r : ℝ) / 2) *
      ∑' k : ℕ, a ^ k * Real.exp (-a) / k.factorial * ((k : ℝ) - a) ^ r) atTop
      (𝓝 (1 / √(2 * Real.pi) * ∫ x : ℝ, x ^ r * Real.exp (-x ^ 2 / 2))) := by
  sorry

/-- **Section 2** (`thm:2b:variance`). The variance of the number of isolated trees of order `k`
when `N ~ cn`. -/
theorem tendsto_variance_treeCount (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => variance n (N n) (fun G => (treeCount k G : ℝ)) / n) atTop
      (𝓝 (m k (2 * c) * varianceRatio k (2 * c))) := by
  sorry

/-- **(2.29)** (`eq:2.29`). The moments of the normalized number of isolated trees of order `k` tend
to those of the normal distribution. The paper prints the normalization `√M_{n,N}` and the moments
of the Poisson distribution with a relative error `O(r² N / n²)`, which is false when `N` is of the
order of magnitude `n`. -/
theorem equation2_29 (hk : 1 ≤ k) {N : ℕ → ℕ}
    (h19 : (3 ≤ k ∧ Condition2_19 k N) ∨
      (k ≤ 2 ∧ Tendsto (fun n : ℕ => (N n : ℝ) / √n) atTop atTop))
    (h20 : Condition2_20 k N) (r : ℕ) :
    Tendsto (fun n => mean n (N n) fun G => (((treeCount k G : ℝ) - treeMean k n (N n)) /
      √(varianceRatio k (2 * N n / n) * treeMean k n (N n))) ^ r) atTop
      (𝓝 (1 / √(2 * Real.pi) * ∫ x : ℝ, x ^ r * Real.exp (-x ^ 2 / 2))) := by
  sorry

/-- **Theorem 2b** (`thm:2b`). If (2.19) and (2.20) hold, then the number `τ_k` of isolated trees of
order `k` in `Γ_{n,N(n)}` is asymptotically normal, with the mean value `M_{n,N}` of (2.22) and the
variance `s_k(2N/n)² M_{n,N}`. The paper normalizes by `√M_{n,N}`, without the factor `s_k`. For
`k = 1` and `k = 2` the condition (2.19) is replaced by `N(n) / √n → ∞`: at `N(n) ~ c√n` the limit
is not normal. -/
theorem theorem2b (hk : 1 ≤ k) {N : ℕ → ℕ}
    (h19 : (3 ≤ k ∧ Condition2_19 k N) ∨
      (k ≤ 2 ∧ Tendsto (fun n : ℕ => (N n : ℝ) / √n) atTop atTop))
    (h20 : Condition2_20 k N) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G => ((treeCount k G : ℝ) - treeMean k n (N n)) /
      √(varianceRatio k (2 * N n / n) * treeMean k n (N n)) < x) atTop (𝓝 (Phi x)) := by
  sorry

/-- **Theorem 2b** (`thm:2b:sparse`), with the normalization of the paper, when `N(n) / n` tends to
`0` and `k ≥ 3`. -/
theorem theorem2b_sparse (hk : 3 ≤ k) {N : ℕ → ℕ} (h19 : Condition2_19 k N)
    (h0 : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G =>
      ((treeCount k G : ℝ) - treeMean k n (N n)) / √(treeMean k n (N n)) < x) atTop
      (𝓝 (Phi x)) := by
  sorry

/-- **Theorem 2b** (`thm:2b:dense`), with the normalization of the paper, when `N(n) / n` tends to
infinity. -/
theorem theorem2b_dense (hk : 1 ≤ k) {N : ℕ → ℕ} (h20 : Condition2_20 k N)
    (hinf : Tendsto (fun n => (N n : ℝ) / n) atTop atTop) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G =>
      ((treeCount k G : ℝ) - treeMean k n (N n)) / √(treeMean k n (N n)) < x) atTop
      (𝓝 (Phi x)) := by
  sorry

/-- **Theorem 2b** (`thm:2b:linear`), with the normalization of the paper, when `N(n) ~ cn`: the
limit is a normal distribution whose variance is `s_k(2c)²`. -/
theorem theorem2b_linear (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G =>
      ((treeCount k G : ℝ) - treeMean k n (N n)) / √(treeMean k n (N n)) < x) atTop
      (𝓝 (Phi (x / √(varianceRatio k (2 * c))))) := by
  sorry

end Erdos1960
