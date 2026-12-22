module

public import Erdos1960.Section3.Moments
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Section 5: the mean number of cycles of every order

The formulas for `M(γ_k)` that hold for all orders `k`, with the bounds that the sums over `k`
need. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset
open Real (logFalling)

variable {n N k : ℕ}

/-- `M(γ_k) = n (n - 1) ⋯ (n - k + 1) / 2k` times the probability that `Γ_{n,N}` contains `k` given
edges. -/
theorem mean_cycleCount_eq (hk : 3 ≤ k) (h : N ≤ n.choose 2) :
    mean n N (fun G => (cycleCount k G : ℝ)) = n.descFactorial k / (2 * k) * edgeProb n N k := by
  rw [mean_cycleCount hk h, half_choose_mul_factorial (by omega)]

theorem edgeProb_nonneg (n N m : ℕ) : 0 ≤ edgeProb n N m := by
  unfold edgeProb; split_ifs <;> positivity

/-- `M(γ_k) ≤ (n / (n - 1)) (2N/n)^k / 2k`. -/
theorem mean_cycleCount_le (hk : 3 ≤ k) (hn : 2 ≤ n) (h : N ≤ n.choose 2) :
    mean n N (fun G => (cycleCount k G : ℝ)) ≤
      n / ((n : ℝ) - 1) * ((2 * N / n : ℝ) ^ k / (2 * k)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [mean_cycleCount_eq hk h]
  calc (n.descFactorial k : ℝ) / (2 * k) * edgeProb n N k
      ≤ n * ((n : ℝ) - 1) ^ (k - 1) / (2 * k) * ((N : ℝ) / n.choose 2) ^ k := by
        have := edgeProb_nonneg n N k
        gcongr
        · exact descFactorial_le_mul_pow (by omega) (by omega)
        · exact edgeProb_le h k
    _ = _ := by
        have h1 : ((n : ℝ) - 1) ^ k * ((N : ℝ) / n.choose 2) ^ k = (2 * N / n : ℝ) ^ k := by
          rw [← mul_pow, Nat.cast_choose_two]
          congr 1
          field_simp
        have h2 : ((n : ℝ) - 1) ^ k = ((n : ℝ) - 1) ^ (k - 1) * (n - 1) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [← h1, h2]
        field_simp

/-- `M(γ_k) ≤ (2N/n)^k / k`. -/
theorem mean_cycleCount_le_two (hk : 3 ≤ k) (hn : 2 ≤ n) (h : N ≤ n.choose 2) :
    mean n N (fun G => (cycleCount k G : ℝ)) ≤ (2 * N / n : ℝ) ^ k / k := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : n / ((n : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  calc _ ≤ n / ((n : ℝ) - 1) * ((2 * N / n : ℝ) ^ k / (2 * k)) := mean_cycleCount_le hk hn h
    _ ≤ 2 * ((2 * N / n : ℝ) ^ k / (2 * k)) := by gcongr
    _ = _ := by ring

/-- There are no cycles with more points than the graph. -/
theorem mean_cycleCount_eq_zero (hk : 3 ≤ k) (h : N ≤ n.choose 2) (hkn : n < k) :
    mean n N (fun G => (cycleCount k G : ℝ)) = 0 := by
  rw [mean_cycleCount_eq hk h, Nat.descFactorial_of_lt hkn]; simp

/-- `M(γ_k)` as an exponential. -/
theorem mean_cycleCount_eq_exp (hk : 3 ≤ k) (hkn : k ≤ n) (hkN : k ≤ N) (h : N ≤ n.choose 2) :
    mean n N (fun G => (cycleCount k G : ℝ)) = 1 / (2 * k) *
      Real.exp (k * Real.log (2 * N / (n - 1)) + logFalling n k + logFalling N k -
        logFalling (n.choose 2 : ℕ) k) := by
  have hn2 : (3 : ℝ) ≤ n := by exact_mod_cast hk.trans hkn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : (n : ℝ) ^ k * ((N : ℝ) / n.choose 2) ^ k =
      Real.exp (k * Real.log (2 * N / (n - 1))) := by
    rw [← mul_pow, Real.exp_natCast_mul, Real.exp_log (by positivity), Nat.cast_choose_two]
    congr 1
    field_simp
  rw [mean_cycleCount_eq hk h, edgeProb_eq hkN h, Real.cast_descFactorial_eq_exp hkn]
  calc (n : ℝ) ^ k * Real.exp (logFalling n k) / (2 * k) * (((N : ℝ) / n.choose 2) ^ k *
        Real.exp (logFalling N k - logFalling (n.choose 2 : ℕ) k))
      = 1 / (2 * k) * ((n : ℝ) ^ k * ((N : ℝ) / n.choose 2) ^ k * Real.exp (logFalling n k) *
          Real.exp (logFalling N k - logFalling (n.choose 2 : ℕ) k)) := by ring
    _ = _ := by
        rw [h1, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

/-- For `N ≤ n/2 + O(√n)` the mean number of cycles of order `k` decreases like `e^{-k²/4n}` when
`k` is of larger order than `√n`. -/
theorem mean_cycleCount_le_exp (a : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n N k : ℕ, 3 ≤ k → 2 ≤ n →
    N ≤ n.choose 2 → (N : ℝ) ≤ n / 2 + a * √n →
      mean n N (fun G => (cycleCount k G : ℝ)) ≤
        C * (1 / k * Real.exp (-((k : ℝ) ^ 2 / (4 * n)))) := by
  refine ⟨Real.exp (3 + 4 * a ^ 2), Real.exp_pos _, fun n N k hk hn h hN => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rcases lt_or_ge n k with hkn | hkn
  · rw [mean_cycleCount_eq_zero hk h hkn]; positivity
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  -- the falling factorial
  have h1 : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k * Real.exp (-(k * (k - 1) / (2 * n))) := by
    rw [Real.cast_descFactorial_eq_exp hkn]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h2 : ∀ i ∈ range k, Real.log (1 - i / n) ≤ -(i / n) := by
      intro i hi
      have h3 : (i : ℝ) < n := by exact_mod_cast (mem_range.1 hi).trans_le hkn
      have := Real.log_le_sub_one_of_pos (x := 1 - (i : ℝ) / n)
        (by rw [sub_pos, div_lt_one hn0]; exact h3)
      linarith
    refine (sum_le_sum h2).trans_eq ?_
    rw [sum_neg_distrib, ← sum_div, ← Nat.cast_sum, sum_range_id, ← Nat.choose_two_right,
      Nat.cast_choose_two]
    ring
  have h2 : ((n : ℝ) * (N / n.choose 2)) ^ k ≤ Real.exp (2 + (2 * |a| * k / √n)) := by
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    have hss : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn0.le
    have h3 : (n : ℝ) * (N / n.choose 2) ≤ (1 + 1 / (n - 1)) * (1 + 2 * |a| / √n) := by
      have h4 : (n : ℝ) * (N / n.choose 2) = n / (n - 1) * (2 * N / n) := by
        rw [Nat.cast_choose_two]; field_simp
      have h5 : (1 : ℝ) + 1 / (n - 1) = n / (n - 1) := by field_simp; ring
      rw [h4, h5]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ hn0]
      have h6 : a * √n ≤ |a| * √n := mul_le_mul_of_nonneg_right (le_abs_self a) hs.le
      have h7 : 2 * |a| / √n * n = 2 * (|a| * √n) := by
        rw [div_mul_eq_mul_div, div_eq_iff hs.ne', mul_assoc, mul_assoc, mul_assoc, hss]
      linarith
    calc ((n : ℝ) * (N / n.choose 2)) ^ k
        ≤ ((1 + 1 / ((n : ℝ) - 1)) * (1 + 2 * |a| / √n)) ^ k := by gcongr
      _ ≤ (Real.exp (1 / ((n : ℝ) - 1)) * Real.exp (2 * |a| / √n)) ^ k := by
          gcongr
          · linarith [Real.add_one_le_exp (1 / ((n : ℝ) - 1))]
          · linarith [Real.add_one_le_exp (2 * |a| / √n)]
      _ = Real.exp (k * (1 / ((n : ℝ) - 1)) + 2 * |a| * k / √n) := by
          rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ _ := by
          rw [Real.exp_le_exp]
          have : (k : ℝ) * (1 / (n - 1)) ≤ 2 := by
            rw [mul_one_div, div_le_iff₀ hn1]; linarith
          linarith
  -- the exponent
  have h3 : 2 * |a| * k / √n ≤ 4 * a ^ 2 + (k : ℝ) ^ 2 / (4 * n) := by
    have h4 : (k : ℝ) ^ 2 / (4 * n) = (k / √n / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hn0.le]; ring
    rw [h4, ← sq_abs a, mul_div_assoc]
    nlinarith [sq_nonneg (2 * |a| - k / √n / 2)]
  have h4 : (k : ℝ) * (k - 1) / (2 * n) ≥ (k : ℝ) ^ 2 / (2 * n) - 1 / 2 := by
    have : (k : ℝ) * (k - 1) / (2 * n) = (k : ℝ) ^ 2 / (2 * n) - k / n / 2 := by
      field_simp
    rw [this]
    have : (k : ℝ) / n ≤ 1 := (div_le_one hn0).2 hkn'
    linarith
  rw [mean_cycleCount_eq hk h]
  calc (n.descFactorial k : ℝ) / (2 * k) * edgeProb n N k
      ≤ (n : ℝ) ^ k * Real.exp (-(k * (k - 1) / (2 * n))) / (2 * k) *
          ((N : ℝ) / n.choose 2) ^ k := by
        have := edgeProb_nonneg n N k
        gcongr
        exact edgeProb_le h k
    _ = 1 / (2 * k) * (((n : ℝ) * (N / n.choose 2)) ^ k *
          Real.exp (-(k * (k - 1) / (2 * n)))) := by rw [mul_pow]; ring
    _ ≤ 1 / (2 * k) * (Real.exp (2 + (2 * |a| * k / √n)) *
          Real.exp (-(k * (k - 1) / (2 * n)))) := by gcongr
    _ ≤ 1 / k * (Real.exp (3 + 4 * a ^ 2) * Real.exp (-((k : ℝ) ^ 2 / (4 * n)))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        have h5 : (k : ℝ) ^ 2 / (2 * n) = 2 * ((k : ℝ) ^ 2 / (4 * n)) := by ring
        refine mul_le_mul ?_ (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
        exact one_div_le_one_div_of_le hk0 (by linarith)
    _ = _ := by ring

end Erdos1960
