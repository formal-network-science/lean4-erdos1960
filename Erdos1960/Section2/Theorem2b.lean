module

public import Erdos1960.External.Jordan1939.Stirling
public import Erdos1960.Section2.Maximum
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Section 2: Theorem 2b

Between its two thresholds, the number of isolated trees of order `k` is asymptotically normal. Its
variance is asymptotically `s_k(2N/n)² M_{n,N}`. The factor `s_k²` tends to `1` when `N / n` tends to
infinity, and for `k ≥ 3` when `N / n` tends to `0`: there the theorem holds with the normalization
`√M_{n,N}` of the paper. When `N` is of the order of magnitude `n` the factor differs from `1` in
general, and the normalization is the true standard deviation. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics MeasureTheory

variable {k : ℕ}

/-- **(2.23)** (`eq:2.23`). The normal distribution function. -/
noncomputable def Phi (x : ℝ) : ℝ :=
  1 / √(2 * Real.pi) * ∫ u in Set.Iic x, Real.exp (-u ^ 2 / 2)

/-- `s_k(t)²`, the limit of the quotient of the variance and of the mean of the number of isolated
trees of order `k`, for `t = 2N / n`. -/
noncomputable def varianceRatio (k : ℕ) (t : ℝ) : ℝ :=
  1 - m k t * ((k : ℝ) ^ 2 * t ^ 2 - (3 * (k : ℝ) ^ 2 - 4 * k) * t + 2 * ((k : ℝ) - 1) ^ 2) / t

/-- **(2.19)** (`eq:2.19`). -/
def Condition2_19 (k : ℕ) (N : ℕ → ℕ) : Prop :=
  Tendsto (fun n => N n / (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) atTop atTop

/-- **(2.20)** (`eq:2.20`). -/
def Condition2_20 (k : ℕ) (N : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ => (N n - 1 / (2 * k) * n * Real.log n -
    (k - 1 : ℝ) / (2 * k) * n * Real.log (Real.log n)) / n) atTop atBot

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

/-- **Section 2** (`s2:equiv:mean`). `M(τ_k) ~ M_{n,N}` when `M_{n,N(n)}` tends to infinity with
`N(n)`. -/
theorem mean_treeCount_isEquivalent (hk : 1 ≤ k) {N : ℕ → ℕ} (hN : Admissible N)
    (hN' : Tendsto N atTop atTop) (h : Tendsto (fun n => treeMean k n (N n)) atTop atTop) :
    (fun n => mean n (N n) fun G => (treeCount k G : ℝ)) ~[atTop] fun n => treeMean k n (N n) := by
  sorry

/-- **(2.26)** (`eq:2.26`). The moments of the number of isolated trees of order `k`, with a bound
that depends on `k` and on the order `r`. -/
theorem equation2_26 (hk : 1 ≤ k) {r : ℕ} (hr : 1 ≤ r) : ∃ C : ℝ, ∀ n N : ℕ, 0 < N →
    N ≤ n.choose 2 → error 1 n N ≤ 1 →
      |mean n N (fun G => (treeCount k G : ℝ) ^ r) -
        ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) * treeMean k n N ^ j| ≤
        C * error 1 n N *
          ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) * treeMean k n N ^ j := by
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

/-- **Theorem 2b** (`thm:2b`). If (2.19) and (2.20) hold, then the number `τ_k` of isolated trees of
order `k` in `Γ_{n,N(n)}` is asymptotically normal, with the mean value `M_{n,N}` of (2.22) and the
variance `s_k(2N/n)² M_{n,N}`. For `k = 1` and `k = 2` the condition (2.19) is replaced by the
condition that `N(n) / n` stays above a positive number. -/
theorem theorem2b (hk : 1 ≤ k) {N : ℕ → ℕ}
    (h19 : (3 ≤ k ∧ Condition2_19 k N) ∨ ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a ≤ (N n : ℝ) / n)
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
