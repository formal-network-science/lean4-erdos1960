module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Factorial.Cast

/-! # The logarithm of a falling factorial

`a (a - 1) ⋯ (a - b + 1) = a ^ b exp (∑_{i < b} log (1 - i / a))`, with bounds of the sum up to the
terms of the second and of the third order. -/

@[expose] public section

open Finset

/-- The sum `∑_{i < b} log (1 - i / a)`, the logarithm of the quotient of the falling factorial
`a (a - 1) ⋯ (a - b + 1)` and of `a ^ b`. -/
noncomputable def Real.logFalling (a : ℝ) (b : ℕ) : ℝ :=
  ∑ i ∈ range b, Real.log (1 - i / a)

namespace Real

@[simp] theorem logFalling_zero (a : ℝ) : logFalling a 0 = 0 := by simp [logFalling]

/-- The difference of two logarithms is at most the difference of the numbers divided by a lower
bound of both. -/
theorem abs_log_sub_log_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c := by
  have key : ∀ {x y : ℝ}, c ≤ x → c ≤ y → Real.log x - Real.log y ≤ |x - y| / c := by
    intro x y hx hy
    have hx0 := hc.trans_le hx
    have hy0 := hc.trans_le hy
    rw [← Real.log_div hx0.ne' hy0.ne']
    calc Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (x - y) / y := by field_simp
      _ ≤ |x - y| / y := by gcongr; exact le_abs_self _
      _ ≤ |x - y| / c := by gcongr
  refine abs_le.2 ⟨?_, key ha hb⟩
  have := key hb ha
  rw [abs_sub_comm] at this
  linarith

/-- `|log (1 - x)| ≤ 2 x` for `0 ≤ x ≤ 1 / 2`. -/
theorem abs_log_one_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    |Real.log (1 - x)| ≤ 2 * x := by
  have := abs_log_sub_log_le (a := 1 - x) (b := 1) (c := 1 / 2) (by norm_num)
    (by linarith) (by norm_num)
  rw [Real.log_one, sub_zero, show 1 - x - 1 = -x by ring, abs_neg, abs_of_nonneg h0] at this
  linarith

theorem cast_descFactorial_eq_exp {a b : ℕ} (h : b ≤ a) :
    (a.descFactorial b : ℝ) = (a : ℝ) ^ b * Real.exp (logFalling a b) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain rfl : b = 0 := by omega
    simp
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [logFalling, Real.exp_sum, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    ← card_range b, ← prod_const, card_range, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hi : i < a := (mem_range.1 hi).trans_le h
  have h1 : (0 : ℝ) < 1 - i / a := by
    rw [sub_pos, div_lt_one ha']; exact_mod_cast hi
  rw [Real.exp_log h1, Nat.cast_sub hi.le]
  field_simp

/-- `log (1 - x) ≤ -x - x² / 2` for `0 ≤ x < 1`. -/
theorem log_one_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, h1⟩)
  have h2 := h.summable.sum_le_tsum (range 2) fun i _ => by positivity
  rw [h.tsum_eq] at h2
  norm_num [sum_range_succ] at h2
  linarith

/-- `-x - x² / 2 - x³ ≤ log (1 - x)` for `0 ≤ x ≤ 1 / 2`. -/
theorem le_log_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    -x - x ^ 2 / 2 - x ^ 3 ≤ Real.log (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (abs_lt.2 ⟨by linarith, by linarith⟩ : |x| < 1) 4
  norm_num [sum_range_succ] at h
  rw [abs_of_nonneg h0] at h
  have h3 : x ^ 5 / (1 - x) ≤ 2 * x ^ 5 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg h0 5]
  have h4 : x ^ 4 ≤ x ^ 3 / 2 := by nlinarith [pow_nonneg h0 3]
  have h5 : x ^ 5 ≤ x ^ 3 / 4 := by nlinarith [pow_nonneg h0 4]
  have := (abs_le.1 h).1
  linarith [pow_nonneg h0 3]

/-- The sums of the first, second and third powers of `i / a`, for `i < b`. -/
private theorem sum_range_div_pow (a : ℝ) (b : ℕ) :
    ∑ i ∈ range b, (i / a : ℝ) = b * (b - 1) / 2 / a ∧
      ∑ i ∈ range b, (i / a : ℝ) ^ 2 = b * (b - 1) * (2 * b - 1) / 6 / a ^ 2 ∧
      ∑ i ∈ range b, (i / a : ℝ) ^ 3 = (b * (b - 1) / 2) ^ 2 / a ^ 3 := by
  induction b with
  | zero => simp
  | succ b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [sum_range_succ, sum_range_succ, sum_range_succ, h1, h2, h3]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> ring

private theorem div_mem_of_mem_range {a : ℝ} (ha : 0 < a) {b : ℕ} (hb : (b : ℝ) ≤ a / 2) {i : ℕ}
    (hi : i ∈ range b) : (0 : ℝ) ≤ i / a ∧ (i / a : ℝ) ≤ 1 / 2 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ ha]
  have : (i : ℝ) ≤ b := by exact_mod_cast (mem_range.1 hi).le
  linarith

/-- The sum of the logarithms, up to the terms of the second order. -/
theorem abs_logFalling_add_le {a : ℝ} (ha : 0 < a) {b : ℕ} (hb : (b : ℝ) ≤ a / 2) :
    |logFalling a b + (b : ℝ) ^ 2 / (2 * a)| ≤ b / a + (b : ℝ) ^ 3 / a ^ 2 := by
  obtain ⟨h1, h2, -⟩ := sum_range_div_pow a b
  have hup : logFalling a b ≤ ∑ i ∈ range b, -(i / a : ℝ) := sum_le_sum fun i hi => by
    have := div_mem_of_mem_range ha hb hi
    have := Real.log_one_sub_le this.1 (by linarith)
    nlinarith
  have hlo : ∑ i ∈ range b, (-(i / a : ℝ) - (i / a : ℝ) ^ 2) ≤ logFalling a b :=
    sum_le_sum fun i hi => by
      have h := div_mem_of_mem_range ha hb hi
      have := Real.le_log_one_sub h.1 h.2
      nlinarith [mul_nonneg (sq_nonneg (i / a : ℝ)) (sub_nonneg.2 h.2)]
  rw [sum_neg_distrib, h1] at hup
  rw [sum_sub_distrib, sum_neg_distrib, h1, h2] at hlo
  have hb0 : (0 : ℝ) ≤ b := b.cast_nonneg
  have e1 : (b : ℝ) * (b - 1) / 2 / a = b ^ 2 / (2 * a) - b / a / 2 := by field_simp
  have e2 : (b : ℝ) * (b - 1) * (2 * b - 1) / 6 / a ^ 2 ≤ b ^ 3 / a ^ 2 := by
    gcongr
    rcases Nat.eq_zero_or_pos b with rfl | hb1
    · simp
    · have : (1 : ℝ) ≤ b := by exact_mod_cast hb1
      nlinarith [pow_nonneg hb0 3, pow_nonneg hb0 2]
  have h3 : 0 ≤ (b : ℝ) / a := by positivity
  have h4 : 0 ≤ (b : ℝ) ^ 3 / a ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- The sum of the logarithms, up to the terms of the third order. -/
theorem abs_logFalling_add_add_le {a : ℝ} (ha : 0 < a) {b : ℕ} (hb : (b : ℝ) ≤ a / 2) :
    |logFalling a b + (b : ℝ) ^ 2 / (2 * a) + (b : ℝ) ^ 3 / (6 * a ^ 2)| ≤
      2 * (b / a) + (b : ℝ) ^ 4 / a ^ 3 := by
  obtain ⟨h1, h2, h3⟩ := sum_range_div_pow a b
  have hup : logFalling a b ≤ ∑ i ∈ range b, (-(i / a : ℝ) - (i / a : ℝ) ^ 2 / 2) :=
    sum_le_sum fun i hi => by
      have := div_mem_of_mem_range ha hb hi
      exact Real.log_one_sub_le this.1 (by linarith)
  have hlo : ∑ i ∈ range b, (-(i / a : ℝ) - (i / a : ℝ) ^ 2 / 2 - (i / a : ℝ) ^ 3) ≤
      logFalling a b :=
    sum_le_sum fun i hi => by
      have h := div_mem_of_mem_range ha hb hi
      exact Real.le_log_one_sub h.1 h.2
  rw [sum_sub_distrib, sum_neg_distrib, h1, ← Finset.sum_div, h2] at hup
  rw [sum_sub_distrib, sum_sub_distrib, sum_neg_distrib, h1, ← Finset.sum_div, h2, h3] at hlo
  have hb0 : (0 : ℝ) ≤ b := b.cast_nonneg
  set x : ℝ := b / a with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by rw [hx, div_le_iff₀ ha]; linarith
  have e1 : (b : ℝ) * (b - 1) / 2 / a = b ^ 2 / (2 * a) - x / 2 := by rw [hx]; field_simp
  have e2 : (b : ℝ) * (b - 1) * (2 * b - 1) / 6 / a ^ 2 / 2 =
      b ^ 3 / (6 * a ^ 2) - x ^ 2 / 4 + b / a ^ 2 / 12 := by rw [hx]; field_simp; ring
  have e3 : ((b : ℝ) * (b - 1) / 2) ^ 2 / a ^ 3 ≤ b ^ 4 / a ^ 3 := by
    gcongr
    rcases Nat.eq_zero_or_pos b with rfl | hb1
    · simp
    · have : (1 : ℝ) ≤ b := by exact_mod_cast hb1
      have h5 : (b : ℝ) * (b - 1) / 2 ≤ b ^ 2 := by nlinarith
      calc ((b : ℝ) * (b - 1) / 2) ^ 2 ≤ ((b : ℝ) ^ 2) ^ 2 := by gcongr
        _ = (b : ℝ) ^ 4 := by ring
  have h4 : 0 ≤ (b : ℝ) ^ 4 / a ^ 3 := by positivity
  have h5 : 0 ≤ (b : ℝ) / a ^ 2 / 12 := by positivity
  have h6 : (b : ℝ) / a ^ 2 ≤ x ^ 2 := by
    rw [hx, div_pow]
    gcongr
    rcases Nat.eq_zero_or_pos b with rfl | hb1
    · simp
    · have : (1 : ℝ) ≤ b := by exact_mod_cast hb1
      nlinarith
  rw [e1, e2] at hup hlo
  rw [abs_le]
  constructor <;> nlinarith

end Real
