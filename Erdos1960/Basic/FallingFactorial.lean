module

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
  sorry

/-- `-x - x² / 2 - x³ ≤ log (1 - x)` for `0 ≤ x ≤ 1 / 2`. -/
theorem le_log_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    -x - x ^ 2 / 2 - x ^ 3 ≤ Real.log (1 - x) := by
  sorry

/-- The sum of the logarithms, up to the terms of the second order. -/
theorem abs_logFalling_add_le {a : ℝ} (ha : 0 < a) {b : ℕ} (hb : (b : ℝ) ≤ a / 2) :
    |logFalling a b + (b : ℝ) ^ 2 / (2 * a)| ≤ b / a + (b : ℝ) ^ 3 / a ^ 2 := by
  sorry

/-- The sum of the logarithms, up to the terms of the third order. -/
theorem abs_logFalling_add_add_le {a : ℝ} (ha : 0 < a) {b : ℕ} (hb : (b : ℝ) ≤ a / 2) :
    |logFalling a b + (b : ℝ) ^ 2 / (2 * a) + (b : ℝ) ^ 3 / (6 * a ^ 2)| ≤
      2 * (b / a) + (b : ℝ) ^ 4 / a ^ 3 := by
  sorry

end Real
