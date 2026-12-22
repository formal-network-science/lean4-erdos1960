module

public import Erdos1960.Section3.Limits

/-! # Section 3: the computation of (3.14)

The exponent of the mean number of components with `k` points and `k` edges near `N = n/2`, up to
the terms of the third order in `ε = 2N/n - 1` and `b = k/n`. The terms of the first order cancel,
and `-ε²/2 + εb/2` and `-b²/6` are left. -/

@[expose] public section

namespace Erdos1960

open Finset
open Real (logFalling)

/-- The terms of the third order in the exponent of `M(δ_k)`. -/
private noncomputable def thirdOrder (ε b : ℝ) : ℝ :=
  -b * ε ^ 2 / (1 + ε) + 2 / 3 * b ^ 2 * ε * (2 + ε) / (1 + ε) ^ 2 - ε * b ^ 2 / 3 +
    2 / 3 * b ^ 3

private theorem exponent_identity {n ε b : ℝ} (hn : n ≠ 0) (ht : 1 + ε ≠ 0) (r1 r2 r3 r4 : ℝ) :
    n * b + n * b * (r4 + ε - ε ^ 2 / 2) +
      (r1 - (n * b) ^ 2 / (2 * n) - (n * b) ^ 3 / (6 * n ^ 2)) +
      (r2 - (n * b) ^ 2 / (2 * (n * (1 + ε) / 2)) - (n * b) ^ 3 / (6 * (n * (1 + ε) / 2) ^ 2)) +
      2 * (n * (1 + ε) / 2 - n * b) * (r3 - (b + b ^ 2 / 2 + b ^ 3 / 3)) +
      (n * b) ^ 3 / (6 * n ^ 2) + ε * (ε - b) * (n * b) / 2 =
      n * b * thirdOrder ε b + n * b * r4 + r1 + r2 + n * (1 + ε - 2 * b) * r3 := by
  have h1 : (n * b) ^ 2 / (2 * n) = n * b * (b / 2) := by field_simp
  have h2 : (n * b) ^ 3 / (6 * n ^ 2) = n * b * (b ^ 2 / 6) := by field_simp
  have h3 : (n * b) ^ 2 / (2 * (n * (1 + ε) / 2)) = n * b * (b / (1 + ε)) := by field_simp
  have h4 : (n * b) ^ 3 / (6 * (n * (1 + ε) / 2) ^ 2) =
      n * b * (2 / 3 * b ^ 2 / (1 + ε) ^ 2) := by field_simp; ring
  rw [h1, h2, h3, h4, thirdOrder]
  have h5 : -b * ε ^ 2 / (1 + ε) = b - b * ε - b / (1 + ε) := by field_simp; ring
  have h6 : 2 / 3 * b ^ 2 * ε * (2 + ε) / (1 + ε) ^ 2 =
      2 / 3 * b ^ 2 - 2 / 3 * b ^ 2 / (1 + ε) ^ 2 := by field_simp; ring
  rw [h5, h6]
  ring

private theorem abs_thirdOrder_le {ε b : ℝ} (hb0 : 0 ≤ b) (hε1 : |ε| ≤ 1 / 2) :
    |thirdOrder ε b| ≤ 9 * |ε| ^ 3 + 10 * b ^ 3 := by
  obtain ⟨he1, he2⟩ := abs_le.1 hε1
  have ht : (1 / 2 : ℝ) ≤ 1 + ε := by linarith
  have ht0 : (0 : ℝ) < 1 + ε := by linarith
  have ha := abs_nonneg ε
  have c1 : |-b * ε ^ 2 / (1 + ε)| ≤ 2 * (b * |ε| ^ 2) := by
    rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0, abs_mul, abs_neg, abs_of_nonneg hb0, abs_pow]
    nlinarith [mul_nonneg hb0 (pow_nonneg ha 2)]
  have c2 : |2 / 3 * b ^ 2 * ε * (2 + ε) / (1 + ε) ^ 2| ≤ 20 / 3 * (b ^ 2 * |ε|) := by
    rw [abs_div, abs_of_pos (pow_pos ht0 2), div_le_iff₀ (pow_pos ht0 2), abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 / 3 * b ^ 2), abs_of_pos (by linarith : 0 < 2 + ε)]
    have h5 : 0 ≤ b ^ 2 * |ε| := by positivity
    have h6 : (1 / 4 : ℝ) ≤ (1 + ε) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h6 h5]
  have c3 : |ε * b ^ 2 / 3| ≤ 1 / 3 * (b ^ 2 * |ε|) := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ b ^ 2),
      abs_of_pos (three_pos : (0 : ℝ) < 3)]
    linarith
  have c4 : |2 / 3 * b ^ 3| ≤ b ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [pow_nonneg hb0 3]
  have c5 : b * |ε| ^ 2 ≤ |ε| ^ 3 + b ^ 3 := by
    rcases le_total b |ε| with h | h
    · nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg ha 2), pow_nonneg hb0 3]
    · nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h 2) hb0, pow_nonneg ha 3]
  have c6 : b ^ 2 * |ε| ≤ |ε| ^ 3 + b ^ 3 := by
    rcases le_total b |ε| with h | h
    · nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0 h 2) ha, pow_nonneg hb0 3]
    · nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg hb0 2), pow_nonneg ha 3]
  rw [thirdOrder]
  calc |-b * ε ^ 2 / (1 + ε) + 2 / 3 * b ^ 2 * ε * (2 + ε) / (1 + ε) ^ 2 - ε * b ^ 2 / 3 +
        2 / 3 * b ^ 3| ≤ |-b * ε ^ 2 / (1 + ε)| + |2 / 3 * b ^ 2 * ε * (2 + ε) / (1 + ε) ^ 2| +
        |ε * b ^ 2 / 3| + |2 / 3 * b ^ 3| :=
        (abs_add_le _ _).trans (add_le_add_left ((abs_sub _ _).trans
          (add_le_add_left (abs_add_le _ _) _)) _)
    _ ≤ _ := by linarith

/-- The exponent of `M(δ_k)`, with `ε = 2N/n - 1` and `b = k/n`, up to terms of the third order. -/
theorem abs_exponent_le {n N k : ℕ} (hn : 0 < n) {ε b : ℝ} (hε : (2 * N : ℝ) = n * (1 + ε))
    (hb : (k : ℝ) = n * b) (hε1 : |ε| ≤ 1 / 2) (hb1 : b ≤ 1 / 8) :
    |k + k * Real.log (2 * N / n) + logFalling n k + logFalling N k +
      2 * (N - k) * Real.log (1 - k / n) + (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2) +
        ε * (ε - b) * k / 2| ≤ 100 * (k * |ε| ^ 3 + k * b ^ 3 + b) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hb0 : 0 ≤ b := by
    rcases lt_or_ge b 0 with h | h
    · nlinarith
    · exact h
  obtain ⟨he1, he2⟩ := abs_le.1 hε1
  have ht : (1 / 2 : ℝ) ≤ 1 + ε := by linarith
  have ht0 : (0 : ℝ) < 1 + ε := by linarith
  have hN : (N : ℝ) = n * (1 + ε) / 2 := by linarith
  have hN0 : (0 : ℝ) < N := by rw [hN]; positivity
  -- the four errors
  have h1 := Real.abs_logFalling_add_add_le hn0 (b := k) (by rw [hb]; nlinarith)
  have h2 := Real.abs_logFalling_add_add_le hN0 (b := k) (by rw [hb, hN]; nlinarith)
  have h3 := Real.abs_log_sub_add_sum_range_le (x := b) (by rw [abs_of_nonneg hb0]; linarith) 3
  have h4 := Real.abs_log_sub_add_sum_range_le (x := -ε) (by rw [abs_neg]; linarith) 2
  simp only [sum_range_succ, range_zero, sum_empty, abs_of_nonneg hb0, abs_neg, sub_neg_eq_add]
    at h3 h4
  norm_num at h3 h4
  have e1 : (2 * N / n : ℝ) = 1 + ε := by rw [hε]; field_simp
  have e2 : (k : ℝ) / n = b := by rw [hb]; field_simp
  have e3 : (k : ℝ) / N ≤ 4 * b := by
    rw [div_le_iff₀ hN0, hb, hN]
    nlinarith [mul_nonneg hn0.le hb0]
  have e4 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
  set r1 := logFalling n k + (k : ℝ) ^ 2 / (2 * n) + (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2) with hr1
  set r2 := logFalling N k + (k : ℝ) ^ 2 / (2 * N) + (k : ℝ) ^ 3 / (6 * (N : ℝ) ^ 2) with hr2
  set r3 := b + b ^ 2 / 2 + b ^ 3 / 3 + Real.log (1 - b) with hr3
  set r4 := -ε + ε ^ 2 / 2 + Real.log (1 + ε) with hr4
  have b1 : |r1| ≤ 2 * b + k * b ^ 3 := by
    refine h1.trans_eq ?_
    rw [e2, hb]; field_simp
  have b2 : |r2| ≤ 8 * b + 64 * (k * b ^ 3) := by
    refine h2.trans ?_
    have : (k : ℝ) ^ 4 / (N : ℝ) ^ 3 = k * ((k : ℝ) / N) ^ 3 := by field_simp
    rw [this]
    have h5 : ((k : ℝ) / N) ^ 3 ≤ (4 * b) ^ 3 := pow_le_pow_left₀ e4 e3 3
    have h6 := mul_le_mul_of_nonneg_left h5 hk0
    nlinarith
  have b3 : |r3| ≤ 2 * b ^ 4 := by
    refine h3.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hb0 4]
  have b4 : |r4| ≤ 2 * |ε| ^ 3 := by
    refine h4.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg ε) 3]
  have key : k + k * Real.log (2 * N / n) + logFalling n k + logFalling N k +
      2 * (N - k) * Real.log (1 - k / n) + (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2) +
        ε * (ε - b) * k / 2 =
      k * thirdOrder ε b + k * r4 + r1 + r2 + n * (1 + ε - 2 * b) * r3 := by
    have l1 : logFalling n k = r1 - (k : ℝ) ^ 2 / (2 * n) - (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2) := by
      rw [hr1]; ring
    have l2 : logFalling N k = r2 - (k : ℝ) ^ 2 / (2 * N) - (k : ℝ) ^ 3 / (6 * (N : ℝ) ^ 2) := by
      rw [hr2]; ring
    have l3 : Real.log (1 - b) = r3 - (b + b ^ 2 / 2 + b ^ 3 / 3) := by rw [hr3]; ring
    have l4 : Real.log (1 + ε) = r4 + ε - ε ^ 2 / 2 := by rw [hr4]; ring
    have h := exponent_identity (b := b) hn0.ne' ht0.ne' r1 r2 r3 r4
    rw [← hb, ← hN] at h
    rw [e1, e2, l1, l2, l3, l4]
    exact h
  have hBb := abs_thirdOrder_le hb0 hε1
  clear_value r1 r2 r3 r4
  have h5 : |n * (1 + ε - 2 * b) * r3| ≤ 4 * (k * b ^ 3) := by
    have h50 : 0 ≤ n * (1 + ε - 2 * b) := mul_nonneg hn0.le (by linarith only [he1, hb1])
    have h51 : n * (1 + ε - 2 * b) ≤ n * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [he2, hb0]) hn0.le
    rw [abs_mul, abs_of_nonneg h50]
    calc n * (1 + ε - 2 * b) * |r3| ≤ n * 2 * (2 * b ^ 4) :=
          mul_le_mul h51 b3 (abs_nonneg _) (by positivity)
      _ = 4 * (k * b ^ 3) := by rw [hb]; ring
  have h6 : |(k : ℝ) * thirdOrder ε b| ≤ k * (9 * |ε| ^ 3 + 10 * b ^ 3) := by
    rw [abs_mul, abs_of_nonneg hk0]; exact mul_le_mul_of_nonneg_left hBb hk0
  have h7 : |(k : ℝ) * r4| ≤ k * (2 * |ε| ^ 3) := by
    rw [abs_mul, abs_of_nonneg hk0]; exact mul_le_mul_of_nonneg_left b4 hk0
  rw [key]
  have h8 : (0 : ℝ) ≤ k * |ε| ^ 3 := by positivity
  have h9 : (0 : ℝ) ≤ k * b ^ 3 := by positivity
  calc |k * thirdOrder ε b + k * r4 + r1 + r2 + n * (1 + ε - 2 * b) * r3|
      ≤ |k * thirdOrder ε b| + |k * r4| + |r1| + |r2| + |n * (1 + ε - 2 * b) * r3| :=
        (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left
          ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)) _)
    _ ≤ _ := by linarith only [h5, h6, h7, b1, b2, h8, h9, hb0]

end Erdos1960
