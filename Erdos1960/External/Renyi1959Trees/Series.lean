module

public import Erdos1960.Basic.TreeFunction

/-! # A series of A. Rényi

A. Rényi, *Some remarks on the theory of trees*, Publ. Math. Inst. Hung. Acad. Sci. 4 (1959) 73-85
(the paper's [14]): the sum of the series `∑ k^{k-2} y^k / k!`. -/

@[expose] public section

namespace External.Renyi1959Trees

/-- **(6.6)** (`eq:6.6`), [14]. `∑ k^{k-2} y^k / k! = x - x²/2`, where `y = x e^{-x}` and
`0 ≤ x ≤ 1`. For small `x` the left side is expanded in powers of `x`: the coefficient of `x^n` is
`∑ (-1)^{n-k} C(n, k) k^{n-2} / n!`, which vanishes for `n ≥ 3` as the difference of order `n` of a
polynomial of degree `n - 2`. The identity extends to the interval by analytic continuation and
continuity. -/
theorem hasSum_treeSeries {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (k + 1 - 2) / (k + 1).factorial *
      (x * Real.exp (-x)) ^ (k + 1)) (x - x ^ 2 / 2) := by
  let a : ℕ → ℝ := fun k => if k = 0 then 0 else (k : ℝ) ^ (k - 2) / k.factorial
  have h := Real.hasSum_mul_mul_exp_neg_pow (a := a)
    (P := Polynomial.X - Polynomial.C (1 / 2) * Polynomial.X ^ 2) ?_ ?_ ?_ hx hx1
  · rw [← hasSum_nat_add_iff' 1] at h
    convert h using 1
    · funext k
      simp [a]
    · simp [a]; ring
  · intro k
    by_cases hk : k = 0
    · simp [a, hk]
    · simp only [a, hk, ite_false]; positivity
  · intro k
    by_cases hk : k = 0
    · simp [a, hk]
    · refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg k) k)
      simp only [a, hk, ite_false]
      gcongr
      · exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
      · omega
  · intro n
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rcases n with - | - | - | m
    · simp [a]
    · simp [a, Finset.sum_range_succ]
    · simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.factorial]
    · have h0 := Real.sum_neg_one_pow_mul_choose_mul_pow (show m + 3 - 2 < m + 3 by omega)
      rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, sub_zero,
        ← mul_zero (((m + 3).factorial : ℝ)⁻¹), ← h0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases hk0 : k = 0
      · simp [a, hk0]
      · simp only [a, hk0, ite_false]
        exact Real.pow_div_factorial_mul_neg_pow (by simp only [Finset.mem_range] at hk; omega)
          (by omega) (by omega)

end External.Renyi1959Trees
