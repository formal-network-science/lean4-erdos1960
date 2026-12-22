module

public import Erdos1960.External.Renyi1959Trees.Series
public import Erdos1960.Section2.Bounds
public import Erdos1960.Section4.Theorem4b
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries

/-! # Section 6: the mean number of all isolated trees

When `N ~ cn`, the mean number of the isolated trees of all orders, divided by `n`, tends to
`(1/2c) ∑ k^{k-2} (2c e^{-2c})^k / k!`. The sum of this series is `x(c) - x(c)²/2`, by (6.6). -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset

variable {c : ℝ} {N : ℕ → ℕ}

/-- The series of (6.6) and (6.11), as a function of `t`: `∑ k^{k-2} (t e^{-t})^k / k!`. -/
noncomputable def treeSeries (t : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (k + 1 - 2) / (k + 1).factorial * (t * Real.exp (-t)) ^ (k + 1)

/-- `t e^{-t} ≤ 1/e`. -/
theorem mul_exp_neg_le_exp_neg_one (t : ℝ) : t * Real.exp (-t) ≤ Real.exp (-1) := by
  have h1 : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  calc t * Real.exp (-t) ≤ Real.exp (t - 1) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring

/-- The series of (6.6) converges at `1/e`. -/
theorem summable_treeSeries_bound : Summable fun k : ℕ =>
    ((k + 1 : ℕ) : ℝ) ^ (k + 1 - 2) / (k + 1).factorial * Real.exp (-1) ^ (k + 1) := by
  have := (External.Renyi1959Trees.hasSum_treeSeries zero_le_one le_rfl).summable
  simpa only [one_mul] using this

/-- The sum of the series of (6.6) is continuous for `t ≥ 0`. -/
theorem tendsto_treeSeries {t : ℝ} {s : ℕ → ℝ} (h0 : ∀ᶠ n in atTop, 0 ≤ s n)
    (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => treeSeries (s n)) atTop (𝓝 (treeSeries t)) := by
  refine tendsto_tsum_of_dominated_convergence summable_treeSeries_bound (fun k => ?_) ?_
  · have h1 : Tendsto (fun n => s n * Real.exp (-s n)) atTop (𝓝 (t * Real.exp (-t))) :=
      hs.mul ((Real.continuous_exp.tendsto _).comp hs.neg)
    exact (h1.pow (k + 1)).const_mul _
  · filter_upwards [h0] with n h0 k
    have h1 : 0 ≤ s n * Real.exp (-s n) := mul_nonneg h0 (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg h1 _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 (mul_exp_neg_le_exp_neg_one _) _)
      (by positivity)

/-- **(6.6)** with (6.4): the sum of the series at `t = 2c` is `x(c) - x(c)²/2`. -/
theorem treeSeries_two_mul (hc : 0 < c) : treeSeries (2 * c) = x c - x c ^ 2 / 2 := by
  rcases le_or_gt c (1 / 2) with h | h
  · rw [x_eq_two_mul hc.le h]
    exact (External.Renyi1959Trees.hasSum_treeSeries (by linarith) (by linarith)).tsum_eq
  · obtain ⟨⟨h1, h2, h3⟩, -⟩ := x_eq_root hc h.ne'
    rw [← (External.Renyi1959Trees.hasSum_treeSeries h1.le h2.le).tsum_eq, h3, treeSeries, neg_mul]

/-- The sum of the series of (6.6) is positive for `t > 0`. -/
theorem treeSeries_pos {t : ℝ} (ht : 0 < t) : 0 < treeSeries t := by
  have h1 : 0 < t * Real.exp (-t) := mul_pos ht (Real.exp_pos _)
  have h2 : Summable fun k : ℕ =>
      ((k + 1 : ℕ) : ℝ) ^ (k + 1 - 2) / (k + 1).factorial * (t * Real.exp (-t)) ^ (k + 1) :=
    summable_treeSeries_bound.of_nonneg_of_le (fun k => by positivity) fun k =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1.le (mul_exp_neg_le_exp_neg_one _) _)
        (by positivity)
  exact h2.tsum_pos (fun k => by positivity) 0 (by positivity)

/-- A sum over the orders `1, …, n`, as a sum over `0, …, n - 1`. -/
theorem sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Icc 1 n, f k = ∑ k ∈ range n, f (k + 1) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl fun k _ => by rw [add_comm]

/-- **(6.11)** (`eq:6.11:limit`), the limit behind it. When `N ~ cn`, the mean number of the
isolated trees of all orders, divided by `n`, tends to `(1/2c) ∑ k^{k-2} (2c e^{-2c})^k / k!`: every
term of the sum tends to a limit by (2.18), and the terms are bounded by those of a convergent
series. -/
theorem tendsto_sum_mean_treeCount (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (hadm : ∀ᶠ n in atTop, N n ≤ n.choose 2) :
    Tendsto (fun n => (∑ k ∈ Icc 1 n, mean n (N n) fun G => (treeCount k G : ℝ)) / n) atTop
      (𝓝 (1 / (2 * c) * treeSeries (2 * c))) := by
  obtain ⟨C, hC, hbound⟩ := mean_treeCount_le
  have hsum : Summable fun k : ℕ => C * (1 / ((k + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (by norm_num))).mul_left C
  have h1 : Tendsto (fun n => ∑' k : ℕ, if k + 1 ≤ n then
      1 / (n : ℝ) * mean n (N n) (fun G => (treeCount (k + 1) G : ℝ)) else 0) atTop
        (𝓝 (∑' k : ℕ, 1 / (2 * c) * (((k + 1 : ℕ) : ℝ) ^ (k + 1 - 2) / (k + 1).factorial *
          (2 * c * Real.exp (-2 * c)) ^ (k + 1)))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun k => ?_) ?_
    · refine (equation4_10 (k := k + 1) (by omega) hc hN).congr' ?_
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      rw [ite_eq_left hn]
    · filter_upwards [hadm, eventually_gt_atTop 0] with n h hn k
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      split_ifs with hk
      · have h2 : 0 ≤ mean n (N n) (fun G => (treeCount (k + 1) G : ℝ)) :=
          mean_nonneg fun G _ => Nat.cast_nonneg _
        rw [Real.norm_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left (hbound n (N n) (k + 1) (by omega) h)
          (by positivity)).trans (le_of_eq ?_)
        field_simp
      · rw [norm_zero]
        positivity
  rw [tsum_mul_left] at h1
  have h2 : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (k + 1 - 2) / (k + 1).factorial *
      (2 * c * Real.exp (-2 * c)) ^ (k + 1)) = treeSeries (2 * c) := by
    rw [treeSeries, neg_mul]
  rw [h2] at h1
  refine h1.congr fun n => ?_
  rw [tsum_eq_sum (s := range n) fun k hk =>
    ite_eq_right fun h : k + 1 ≤ n => hk (mem_range.2 h), sum_div,
    sum_Icc_one_eq_sum_range]
  refine sum_congr rfl fun k hk => ?_
  rw [ite_eq_left (show k + 1 ≤ n from mem_range.1 hk), one_div, inv_mul_eq_div]

end Erdos1960
