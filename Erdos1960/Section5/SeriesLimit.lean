module

public import Erdos1960.Section3.Moments
public import Mathlib.Analysis.Complex.AbelLimit

/-! # Section 5: the series in (5.9) near `c = 1/2`

The series is a power series in `z = 2c e^{1-2c}`, and its coefficients tend to `1/4`. By the
theorem of Abel it is asymptotically `1 / (4 (1 - z))` when `z` tends to `1`, and
`1 - z ~ (1 - 2c)² / 2`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset
open External.Renyi1959Connected (theta)

/-- If the numbers `b_k` tend to `l`, then `(1 - x) ∑ b_k x^k` tends to `l` when `x < 1` tends to
`1`. -/
theorem tendsto_one_sub_mul_tsum {b : ℕ → ℝ} {l : ℝ} (hb : Tendsto b atTop (𝓝 l)) :
    Tendsto (fun x : ℝ => (1 - x) * ∑' k, b k * x ^ k) (𝓝[<] 1) (𝓝 l) := by
  set f : ℕ → ℝ := fun n => b n - if n = 0 then 0 else b (n - 1) with hf
  have hsum : ∀ n, ∑ i ∈ range (n + 1), f i = b n := by
    intro n
    induction n with
    | zero => simp [hf]
    | succ n ih => rw [sum_range_succ, ih]; simp [hf]
  have h1 : Tendsto (fun n => ∑ i ∈ range n, f i) atTop (𝓝 l) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [hsum] using hb
  refine (Real.tendsto_tsum_powerSeries_nhdsWithin_lt h1).congr' ?_
  obtain ⟨B, hB⟩ : ∃ B, ∀ k, |b k| ≤ B := by
    obtain ⟨B, hB⟩ := hb.abs.bddAbove_range
    exact ⟨B, fun k => hB ⟨k, rfl⟩⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
    with x hx1 hx0
  have hx1 : x < 1 := hx1
  have hs : Summable fun k => b k * x ^ k := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hx0.le hx1).mul_left B)
      fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0.le k)]
    exact mul_le_mul_of_nonneg_right (hB k) (pow_nonneg hx0.le k)
  have hs' : Summable fun k => (if k = 0 then 0 else b (k - 1)) * x ^ k := by
    rw [← summable_nat_add_iff 1]
    refine (hs.mul_left x).congr fun k => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring
  have h2 : ∑' k, (if k = 0 then 0 else b (k - 1)) * x ^ k = x * ∑' k, b k * x ^ k := by
    rw [hs'.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [↓reduceIte, zero_mul, zero_add]
    refine tsum_congr fun k => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring
  calc ∑' k, f k * x ^ k
      = ∑' k, (b k * x ^ k - (if k = 0 then 0 else b (k - 1)) * x ^ k) :=
        tsum_congr fun k => by simp only [hf]; ring
    _ = ∑' k, b k * x ^ k - x * ∑' k, b k * x ^ k := by rw [hs.tsum_sub hs', h2]
    _ = _ := by ring

/-- `e^{-k} (1 + k/1! + … + k^{k-3} / (k-3)!)` tends to `1/2`, by the asymptotic formula for
`Θ_k`. -/
theorem tendsto_exp_mul_sum :
    Tendsto (fun k : ℕ => Real.exp (-((k + 3 : ℕ) : ℝ)) *
      ∑ j ∈ range (k + 1), ((k + 3 : ℕ) : ℝ) ^ j / j.factorial) atTop (𝓝 (1 / 2)) := by
  have h1 : (fun k : ℕ => 2 * (k : ℝ) * ((theta k : ℝ) / k.factorial * Real.exp (-k))) ~[atTop]
      fun _ => (1 / 2 : ℝ) := by
    refine ((IsEquivalent.refl (u := fun k : ℕ => 2 * (k : ℝ))).mul
      theta_div_factorial_isEquivalent).trans (EventuallyEq.isEquivalent ?_)
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [Pi.mul_apply]
    field_simp
    norm_num
  have h2 := (h1.symm.tendsto_nhds tendsto_const_nhds).comp (tendsto_add_atTop_nat 3)
  refine h2.congr fun k => ?_
  have hk0 : ((k + 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k + 3 ≠ 0)
  simp only [Function.comp_apply]
  rw [← sum_div_eq_theta (by omega), show k + 3 - 2 = k + 1 by omega]
  field_simp

/-- `1 - 2c e^{1-2c} ~ (1 - 2c)² / 2` when `c` tends to `1/2`. -/
theorem tendsto_one_sub_div_sq :
    Tendsto (fun c : ℝ => (1 - 2 * c * Real.exp (1 - 2 * c)) / (1 - 2 * c) ^ 2)
      (𝓝[≠] (1 / 2)) (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun c : ℝ => 1 - 2 * c) (𝓝[≠] (1 / 2)) (𝓝 0) := by
    have : Tendsto (fun c : ℝ => 1 - 2 * c) (𝓝 (1 / 2)) (𝓝 (1 - 2 * (1 / 2))) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).tendsto _
    rw [mul_one_div_cancel two_ne_zero, sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- the quotient `(e^{-u} - 1 + u) / u²` for `u = 1 - 2c`
  have h2 : ∀ᶠ c in 𝓝[≠] (1 / 2 : ℝ), |(Real.exp (-(1 - 2 * c)) - 1 + (1 - 2 * c)) /
      (1 - 2 * c) ^ 2 - 1 / 2| ≤ |1 - 2 * c| := by
    filter_upwards [self_mem_nhdsWithin, h1.abs.eventually_le_const (by norm_num : |(0 : ℝ)| < 1)]
      with c hc hc1
    have hu : 1 - 2 * c ≠ 0 := fun h => hc (by
      rw [Set.mem_singleton_iff]; linarith)
    have h3 := Real.exp_bound (x := -(1 - 2 * c)) (by rwa [abs_neg]) (n := 3) (by norm_num)
    simp only [sum_range_succ, range_zero, sum_empty, abs_neg] at h3
    norm_num at h3
    have hu2 : 0 < (1 - 2 * c) ^ 2 := by positivity
    rw [show (Real.exp (-(1 - 2 * c)) - 1 + (1 - 2 * c)) / (1 - 2 * c) ^ 2 - 1 / 2 =
      (Real.exp (-(1 - 2 * c)) - 1 + (1 - 2 * c) - (1 - 2 * c) ^ 2 / 2) / (1 - 2 * c) ^ 2 by
        field_simp, abs_div, abs_of_pos hu2, div_le_iff₀ hu2, ← sq_abs (1 - 2 * c), ← pow_succ']
    have h4 : 0 ≤ |1 - 2 * c| ^ 3 := by positivity
    calc _ = |Real.exp (2 * c - 1) - (1 + (2 * c - 1) + (2 * c - 1) ^ 2 / 2)| := by
          rw [sq_abs]
          congr 1
          rw [neg_sub]
          ring
      _ ≤ |1 - 2 * c| ^ 3 * (2 / 9) := by
          rwa [show 1 + (2 * c - 1) = 2 * c by ring]
      _ ≤ _ := by linarith
  have h3 : Tendsto (fun c : ℝ => (Real.exp (-(1 - 2 * c)) - 1 + (1 - 2 * c)) / (1 - 2 * c) ^ 2)
      (𝓝[≠] (1 / 2)) (𝓝 (1 / 2)) := by
    have h5 := h1.abs
    rw [abs_zero] at h5
    have h4 : Tendsto (fun c : ℝ => (Real.exp (-(1 - 2 * c)) - 1 + (1 - 2 * c)) /
        (1 - 2 * c) ^ 2 - 1 / 2) (𝓝[≠] (1 / 2)) (𝓝 0) := squeeze_zero_norm' h2 h5
    have h6 := h4.add_const (1 / 2)
    simp only [sub_add_cancel, zero_add] at h6
    exact h6
  have h4 := h3.mul ((Real.continuous_exp.tendsto 0).comp h1)
  rw [Real.exp_zero, mul_one] at h4
  refine h4.congr fun c => ?_
  simp only [Function.comp_apply]
  rw [div_mul_eq_mul_div]
  congr 1
  have : Real.exp (-(1 - 2 * c)) * Real.exp (1 - 2 * c) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination this

end Erdos1960
