module

public import Erdos1960.Section3.Limits
public import Erdos1960.Section8.RiemannSum
public import Mathlib.MeasureTheory.Integral.Gamma

/-! # Section 5: the sums over `k` for `N ~ n/2`

A sum over `k` of terms of the form `(1/4) e^{-k³/6n²}` is a Riemann sum with the step `n^{-2/3}`,
and its value is `(6^{1/3} Γ(1/3) / 12) n^{2/3}`, asymptotically. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset MeasureTheory

theorem tendsto_rpow_two_thirds : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

theorem rpow_two_thirds_pow_three (n : ℕ) : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (n : ℝ) ^ 2 := by
  rw [← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)), ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_natCast (n : ℝ) 2]
  norm_num

theorem tendsto_rpow_two_thirds_div :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) / n) atTop (𝓝 0) := by
  have h1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Function.comp_apply, eq_div_iff hn0.ne', ← Real.rpow_add_one hn0.ne']
  norm_num

/-- The integer next above `y n^{2/3}`, divided by `n^{2/3}`, tends to `y`. -/
theorem tendsto_ceil_div {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ => (⌈y * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop
      (𝓝 y) :=
  (tendsto_nat_ceil_mul_div_atTop hy).comp tendsto_rpow_two_thirds

private theorem exp_cube_le {ϱ y : ℝ} (hϱ : 0 < ϱ) (hy : 0 ≤ y) :
    Real.exp (-(ϱ * y ^ 3)) ≤ Real.exp (1 + 1 / ϱ) * Real.exp (-y) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h0 : 0 < 1 / ϱ := by positivity
  rcases le_total y (1 + 1 / ϱ) with h | h
  · have : 0 ≤ ϱ * y ^ 3 := by positivity
    linarith
  · have h1 : ϱ * (1 + 1 / ϱ) = ϱ + 1 := by field_simp
    have h2 : 1 ≤ ϱ * y := by nlinarith
    have h3 : 1 ≤ y := by linarith
    have h4 : 1 ≤ ϱ * y * y := by nlinarith
    have h5 : y ≤ ϱ * y * y * y := by nlinarith
    have h6 : ϱ * y ^ 3 = ϱ * y * y * y := by ring
    linarith

/-- `(1/4) ∫ e^{-y³/6} dy = 6^{1/3} Γ(1/3) / 12`. -/
theorem integral_exp_cube : ∫ y in Set.Ioi (0 : ℝ), 1 / 4 * Real.exp (-(y ^ 3 / 6)) =
    (6 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3) / 12 := by
  have h1 := integral_exp_neg_mul_rpow (p := 3) (b := 1 / 6) (by norm_num) (by norm_num)
  have h2 : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(y ^ 3 / 6)) =
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(1 / 6) * y ^ (3 : ℝ)) := by
    refine integral_congr_ae (.of_forall fun y => ?_)
    have : y ^ (3 : ℝ) = y ^ 3 := by exact_mod_cast Real.rpow_natCast y 3
    dsimp only
    rw [this]
    ring_nf
  rw [integral_const_mul, h2, h1, Real.Gamma_add_one (by norm_num), one_div (6 : ℝ),
    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  norm_num
  ring

/-- The sum over `3 ≤ k ≤ n` of terms that behave like `(1/4) e^{-k³/6n²}` for `k` of the order of
magnitude of `n^{2/3}`, and that have a bound of this form. -/
theorem sum_isEquivalent_of_critical {g : ℕ → ℕ → ℝ} {C ϱ : ℝ} (hC : 0 < C) (hϱ : 0 < ϱ)
    (hbd : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 3 ≤ k → k ≤ n →
      |g n k| ≤ C * Real.exp (-(ϱ * (k : ℝ) ^ 3 / (n : ℝ) ^ 2)))
    (hlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => g n ⌈y * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊) atTop
      (𝓝 (1 / 4 * Real.exp (-(y ^ 3 / 6))))) :
    (fun n : ℕ => ∑ k ∈ Icc 3 n, g n k) ~[atTop] fun n : ℕ =>
      (6 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3) / 12 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  set s : ℕ → ℝ := fun n => (n : ℝ) ^ (2 / 3 : ℝ) with hs
  have hs0 : ∀ᶠ n in atTop, 0 < s n := tendsto_rpow_two_thirds.eventually_gt_atTop 0
  set F : ℕ → ℕ → ℝ := fun n k => if 3 ≤ k ∧ k ≤ n then g n k / s n else 0 with hF
  have hsF : ∀ {n k}, 0 < s n → 3 ≤ k → k ≤ n → s n * F n k = g n k := fun {n k} h1 h2 h3 => by
    simp only [hF, h2, h3, and_self, ↓reduceIte]
    field_simp
  have h1 : Tendsto (fun n => ∑ k ∈ Icc 1 n, F n k) atTop
      (𝓝 (∫ y in Set.Ioi (0 : ℝ), 1 / 4 * Real.exp (-(y ^ 3 / 6)))) := by
    refine Diagonal.tendsto_sum_of_scaling (s := s) (B := C * Real.exp (1 + 1 / ϱ))
      tendsto_rpow_two_thirds (fun n k hk => ?_) ?_ fun y hy => ?_
    · simp only [hF]
      rw [ite_eq_right (by omega)]
    · filter_upwards [hbd, hs0] with n h2 h3 k hk
      have h4 : 0 ≤ C * Real.exp (1 + 1 / ϱ) * Real.exp (-(k / s n)) := by positivity
      by_cases h5 : 3 ≤ k ∧ k ≤ n
      · rw [hsF h3 h5.1 h5.2, mul_assoc]
        refine (h2 k h5.1 h5.2).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
        refine le_trans (le_of_eq ?_) (exp_cube_le hϱ (by positivity))
        rw [div_pow, hs]
        dsimp only
        rw [rpow_two_thirds_pow_three, mul_div_assoc]
      · simp only [hF]
        rw [ite_eq_right h5]
        simpa using h4
    · refine (hlim y hy).congr' ?_
      have h2 : Tendsto (fun n => y * s n) atTop atTop :=
        tendsto_rpow_two_thirds.const_mul_atTop hy
      have h3 := (tendsto_rpow_two_thirds_div.const_mul y)
      rw [mul_zero] at h3
      filter_upwards [hs0, h2.eventually_ge_atTop 3, h3.eventually_le_const one_pos,
        eventually_gt_atTop 0] with n h4 h5 h6 h7
      have hn0 : (0 : ℝ) < n := by exact_mod_cast h7
      rw [← mul_div_assoc, div_le_one hn0] at h6
      refine (hsF h4 ?_ (Nat.ceil_le.2 h6)).symm
      exact_mod_cast h5.trans (Nat.le_ceil _)
  rw [integral_exp_cube] at h1
  have h2 : ∀ n, ∑ k ∈ Icc 1 n, F n k = (∑ k ∈ Icc 3 n, g n k) / s n := fun n => by
    rw [sum_div]
    refine (sum_subset (Icc_subset_Icc (by norm_num) le_rfl) fun k hk hk' => ?_).symm.trans
      (sum_congr rfl fun k hk => ?_)
    · simp only [hF]
      rw [ite_eq_right fun h => hk' (mem_Icc.2 h)]
    · simp only [hF]
      rw [ite_eq_left (mem_Icc.1 hk)]
  simp_rw [h2] at h1
  have h3 := ((isEquivalent_const_iff_tendsto (by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)
    positivity)).2 h1).mul (IsEquivalent.refl (u := s))
  refine IsEquivalent.trans (EventuallyEq.isEquivalent ?_) h3
  filter_upwards [hs0] with n h4
  simp only [Pi.mul_apply]
  field_simp

/-- **Section 5** (`eq:5.10:sum`), a step of the proof of (5.10).
`(1/4) ∑ e^{-k³/6n²} ~ (6^{1/3} Γ(1/3) / 12) n^{2/3}`. The paper prints `e^{-k³/n²}`, for which the
factor `6^{1/3}` is absent. -/
theorem sum_exp_cube_isEquivalent :
    (fun n : ℕ => 1 / 4 * ∑ k ∈ Icc 3 n, Real.exp (-(k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2))) ~[atTop]
      fun n : ℕ => (6 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3) / 12 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  simp_rw [mul_sum]
  refine sum_isEquivalent_of_critical (C := 1 / 4) (ϱ := 1 / 6) (by norm_num) (by norm_num)
    (.of_forall fun n k _ _ => ?_) fun y hy => ?_
  · rw [abs_of_nonneg (by positivity)]
    refine le_of_eq ?_
    congr 2
    ring
  · have h1 := ((tendsto_ceil_div hy.le).pow 3).div_const 6
    refine (((Real.continuous_exp.tendsto _).comp h1.neg).const_mul (1 / 4)).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [div_pow, rpow_two_thirds_pow_three]
    congr 2
    ring

end Erdos1960
