module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Section 8: sums as integrals

The limit of a sum `∑ F_n(k)` over `k`, when `k` is of the order of magnitude of a number `s_n` that
tends to infinity, as an integral over `y = k / s_n`. -/

@[expose] public section

namespace Erdos1960.Diagonal

open Filter Topology Finset MeasureTheory

/-- A finite sum `∑ F k` over `1 ≤ k ≤ n` is the integral over `t > 0` of `F ⌈t⌉`. -/
theorem sum_eq_integral_ceil {F : ℕ → ℝ} {n : ℕ} (hF : ∀ k, n < k → F k = 0) :
    ∑ k ∈ Icc 1 n, F k = ∫ t in Set.Ioi (0 : ℝ), F ⌈t⌉₊ := by
  have h1 : ∫ t in Set.Ioi (0 : ℝ), F ⌈t⌉₊ = ∫ t in Set.Ioc (0 : ℝ) n, F ⌈t⌉₊ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun t ht => ht.1) fun t ht => hF _ ?_
    rw [Set.mem_sdiff, Set.mem_Ioc, not_and, not_le] at ht
    exact Nat.lt_ceil.2 (ht.2 ht.1)
  have h2 : ∀ i : ℕ, Set.EqOn (fun _ => F (i + 1)) (fun t : ℝ => F ⌈t⌉₊)
      (Set.Ioc (i : ℝ) (i + 1 : ℕ)) := by
    intro i t ht
    have : ⌈t⌉₊ = i + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]
      simpa using ht
    simp only [this]
  have h3 : ∀ i : ℕ, IntervalIntegrable (fun t : ℝ => F ⌈t⌉₊) volume (i : ℝ) (i + 1 : ℕ) := by
    intro i
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)]
    exact (integrableOn_const (by simp)).congr_fun (h2 i) measurableSet_Ioc
  have h4 := intervalIntegral.sum_integral_adjacent_intervals (n := n)
    (a := fun i : ℕ => (i : ℝ)) (f := fun t : ℝ => F ⌈t⌉₊) (μ := volume) fun i _ => h3 i
  rw [Nat.cast_zero, intervalIntegral.integral_of_le (Nat.cast_nonneg n)] at h4
  have h5 : ∑ k ∈ Icc 1 n, F k = ∑ i ∈ range n, F (i + 1) := by
    refine (sum_nbij' (fun i => i + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ fun _ _ => rfl).symm <;>
      intro i hi <;> simp only [mem_range, mem_Icc] at hi ⊢ <;> omega
  rw [h1, ← h4, h5]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_of_le (by push_cast; linarith),
    ← setIntegral_congr_fun measurableSet_Ioc (h2 i)]
  simp

/-- The limit of a sum over `k` as an integral over `y = k / s_n`, where `s_n` tends to infinity:
the terms, multiplied by `s_n`, have a limit for every `y`, and an integrable bound. -/
theorem tendsto_sum_of_scaling {F : ℕ → ℕ → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ} {B : ℝ}
    (hs : Tendsto s atTop atTop) (h0 : ∀ n k, n < k → F n k = 0)
    (hB : ∀ᶠ n in atTop, ∀ k, 1 ≤ k → |s n * F n k| ≤ B * Real.exp (-(k / s n)))
    (hf : ∀ y, 0 < y → Tendsto (fun n => s n * F n ⌈y * s n⌉₊) atTop (𝓝 (f y))) :
    Tendsto (fun n => ∑ k ∈ Icc 1 n, F n k) atTop (𝓝 (∫ y in Set.Ioi (0 : ℝ), f y)) := by
  have h1 : ∀ᶠ n in atTop, ∫ y in Set.Ioi (0 : ℝ), s n * F n ⌈y * s n⌉₊ =
      ∑ k ∈ Icc 1 n, F n k := by
    filter_upwards [hs.eventually_gt_atTop 0] with n hn
    rw [sum_eq_integral_ceil (h0 n), integral_const_mul,
      integral_comp_mul_right_Ioi (fun t => F n ⌈t⌉₊) 0 hn, zero_mul, smul_eq_mul,
      mul_inv_cancel_left₀ hn.ne']
  refine Tendsto.congr' h1 (tendsto_integral_filter_of_dominated_convergence
    (fun y => B * Real.exp (-y)) ?_ ?_ ?_ ?_)
  · refine Eventually.of_forall fun n => Measurable.aestronglyMeasurable ?_
    exact ((measurable_from_nat (f := fun k => s n * F n k)).comp
      (Nat.measurable_ceil.comp (measurable_id.mul_const (s n))))
  · filter_upwards [hs.eventually_gt_atTop 0, hB] with n hn hBn
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
    have hy : 0 < y := hy
    have h2 : 0 < y * s n := mul_pos hy hn
    have h3 := hBn ⌈y * s n⌉₊ (Nat.one_le_ceil_iff.2 h2)
    have hB0 : 0 ≤ B := by
      by_contra hB0
      have := (abs_nonneg _).trans h3
      nlinarith [Real.exp_pos (-(⌈y * s n⌉₊ / s n : ℝ)), not_le.1 hB0]
    rw [Real.norm_eq_abs]
    refine h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hB0)
    rw [le_div_iff₀ hn]
    exact Nat.le_ceil _
  · exact (integrableOn_exp_neg_Ioi 0).const_mul B
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => hf y hy)

/-- A polynomial factor and `e^{Ay}` against `e^{-y²/2}`. -/
theorem exists_pow_mul_exp_le (m : ℕ) (A : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ y : ℝ, 0 ≤ y →
    y ^ m * Real.exp (A * y - y ^ 2 / 2) ≤ B * Real.exp (-y) := by
  refine ⟨m.factorial * Real.exp ((A + 2) ^ 2 / 2), by positivity, fun y hy => ?_⟩
  have h1 : y ^ m ≤ m.factorial * Real.exp y := by
    have := Real.pow_div_factorial_le_exp y hy m
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  calc y ^ m * Real.exp (A * y - y ^ 2 / 2)
      ≤ m.factorial * Real.exp y * Real.exp (A * y - y ^ 2 / 2) := by gcongr
    _ = m.factorial * Real.exp (y + (A * y - y ^ 2 / 2)) := by rw [Real.exp_add]; ring
    _ ≤ m.factorial * Real.exp ((A + 2) ^ 2 / 2 + -y) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith [sq_nonneg (y - (A + 2))]
    _ = _ := by rw [Real.exp_add]; ring

/-- `(1 + δ_n)^{k_n} → e^L` when `k_n δ_n → L` and `δ_n → 0`. -/
theorem tendsto_one_add_pow_exp {δ : ℕ → ℝ} {k : ℕ → ℕ} {L : ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : Tendsto (fun n => k n * δ n) atTop (𝓝 L)) :
    Tendsto (fun n => (1 + δ n) ^ k n) atTop (𝓝 (Real.exp L)) := by
  have h1 : Tendsto (fun n => k n * Real.log (1 + δ n)) atTop (𝓝 L) := by
    have h2 : Tendsto (fun n => k n * Real.log (1 + δ n) - k n * δ n) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n => 2 * (|k n * δ n| * |δ n|)) atTop (𝓝 0) := by
        simpa using ((h.abs.mul hδ.abs).const_mul 2)
      refine squeeze_zero_norm' ?_ h3
      have h4 : ∀ᶠ n in atTop, |δ n| < 1 / 2 := by
        have := hδ.abs
        rw [abs_zero] at this
        exact this.eventually_lt_const (by norm_num)
      filter_upwards [h4] with n hn
      have h5 := Real.abs_log_sub_add_sum_range_le (x := -δ n) (by rw [abs_neg]; linarith) 1
      simp only [sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, sub_neg_eq_add,
        abs_neg] at h5
      have h6 : |δ n| ^ (1 + 1) / (1 - |δ n|) ≤ 2 * (|δ n| * |δ n|) := by
        rw [div_le_iff₀ (by linarith), show 1 + 1 = 2 from rfl, sq]
        nlinarith [mul_nonneg (mul_nonneg (abs_nonneg (δ n)) (abs_nonneg (δ n)))
          (by linarith : 0 ≤ 1 - 2 * |δ n|)]
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul, Nat.abs_cast]
      have h7 : |Real.log (1 + δ n) - δ n| ≤ 2 * (|δ n| * |δ n|) := by
        rw [show Real.log (1 + δ n) - δ n = -δ n + Real.log (1 + δ n) by ring]
        exact h5.trans h6
      calc (k n : ℝ) * |Real.log (1 + δ n) - δ n| ≤ k n * (2 * (|δ n| * |δ n|)) := by gcongr
        _ = _ := by ring
    simpa using h2.add h
  refine ((Real.continuous_exp.tendsto L).comp h1).congr' ?_
  filter_upwards [hδ.eventually_const_lt (by norm_num : (-1 : ℝ) < 0)] with n hn
  simp only [Function.comp]
  rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith) _)]

end Erdos1960.Diagonal
