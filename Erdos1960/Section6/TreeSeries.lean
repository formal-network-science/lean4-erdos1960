module

public import Erdos1960.External.Renyi1959Trees.Series
public import Erdos1960.Section4.Theorem4b

/-! # Section 6: the series of the mean numbers of isolated trees

By (2.18) the mean number of the isolated trees of order `k` is about
`(n²/2N) k^{k-2} (2N/n e^{-2N/n})^k / k!`. The sum of these numbers over all `k` is the right side
of (6.11), and by (6.6) it is `(n²/2N) (x - x²/2)` with `x = x(N/n)`. The terms with `k > A` have a
sum of at most `n/A`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset

variable {c : ℝ} {n N : ℕ}

/-- The series of (6.6) and (6.11), as a function of `t`: `∑ k^{k-2} (t e^{-t})^k / k!`. -/
noncomputable def treeSeries (t : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (k + 1 - 2) / (k + 1).factorial * (t * Real.exp (-t)) ^ (k + 1)

/-- The series of (6.6) converges for `y = t e^{-t}`, `t ≥ 0`. -/
theorem treeSeries_hasSum {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (k + 1 - 2) / (k + 1).factorial *
      (t * Real.exp (-t)) ^ (k + 1)) (treeSeries t) := by
  obtain ⟨u, hu, h⟩ := Real.bijOn_mul_exp_neg.surjOn
    (Set.mem_Icc.2 ⟨mul_nonneg ht (Real.exp_pos _).le, Real.mul_exp_neg_le_exp_neg_one t⟩)
  simp only at h
  have h1 := (External.Renyi1959Trees.hasSum_treeSeries hu.1 hu.2).summable
  rw [h] at h1
  exact h1.hasSum

/-- **(6.6)** with (6.4): the sum of the series at `t = 2c` is `x(c) - x(c)²/2`. -/
theorem treeSeries_two_mul (hc : 0 < c) : treeSeries (2 * c) = x c - x c ^ 2 / 2 := by
  rcases le_or_gt c (1 / 2) with h | h
  · rw [x_eq_two_mul hc.le h]
    exact (External.Renyi1959Trees.hasSum_treeSeries (by linarith) (by linarith)).tsum_eq
  · obtain ⟨⟨h1, h2, h3⟩, -⟩ := x_eq_root hc h.ne'
    rw [← (External.Renyi1959Trees.hasSum_treeSeries h1.le h2.le).tsum_eq, h3, treeSeries, neg_mul]

/-- `x(c) ≤ 2c`. -/
theorem x_le_two_mul (hc : 0 < c) : x c ≤ 2 * c := by
  rcases le_or_gt c (1 / 2) with h | h
  · exact (x_eq_two_mul hc.le h).le
  · linarith [(x_eq_root hc h.ne').1.2.1]

/-- The sum of the numbers `M_{n,N}` of (2.22) over all orders `k` is the right side of (6.11). -/
theorem hasSum_treeMean (hn : 0 < n) (hN : 0 < N) :
    HasSum (fun k : ℕ => treeMean (k + 1) n N)
      ((n : ℝ) ^ 2 / (2 * N) * treeSeries (2 * N / n)) :=
  ((treeSeries_hasSum (by positivity)).mul_left _).congr_fun fun k =>
    treeMean_eq_mul_pow (by omega) hn hN

/-- The sum of the numbers `k M_{n,N}` over all orders `k` is `(n²/2N) x(N/n)`. -/
theorem hasSum_mul_treeMean (hn : 0 < n) (hN : 0 < N) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * treeMean (k + 1) n N)
      ((n : ℝ) ^ 2 / (2 * N) * x (N / n)) := by
  refine ((hasSum_x (by positivity)).mul_left _).congr_fun fun k => ?_
  rw [mul_treeMean_eq (by omega) hn hN, Nat.add_sub_cancel, neg_mul, mul_div_assoc]

/-- The terms with `k > A` of the right side of (6.11) have a sum of at most `n / A`, because the
sum of all the terms multiplied by `k` is `(n²/2N) x(N/n) ≤ n`. -/
theorem treeSeries_sub_sum_le (hn : 0 < n) (hN : 0 < N) {A : ℕ} (hA : 0 < A) :
    0 ≤ (n : ℝ) ^ 2 / (2 * N) * treeSeries (2 * N / n) - ∑ k ∈ Icc 1 A, treeMean k n N ∧
      (n : ℝ) ^ 2 / (2 * N) * treeSeries (2 * N / n) - ∑ k ∈ Icc 1 A, treeMean k n N ≤ n / A := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hc : (0 : ℝ) < N / n := by positivity
  have h0 : ∀ k, 0 ≤ treeMean k n N := fun k => by unfold treeMean m; positivity
  have h1 := hasSum_treeMean hn hN
  rw [sum_Icc_one_eq]
  refine ⟨sub_nonneg.2 (sum_le_hasSum _ (fun k _ => h0 _) h1), ?_⟩
  have h3 : (n : ℝ) ^ 2 / (2 * N) * x (N / n) ≤ n := by
    refine (mul_le_mul_of_nonneg_left (x_le_two_mul hc) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h4 := ((hasSum_nat_add_iff' A).2 h1).mul_left (A : ℝ)
  have h5 := hasSum_le (fun k => ?_) h4 ((hasSum_nat_add_iff' A).2 (hasSum_mul_treeMean hn hN))
  · have h6 : 0 ≤ ∑ k ∈ range A, ((k + 1 : ℕ) : ℝ) * treeMean (k + 1) n N :=
      sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (h0 _)
    rw [le_div_iff₀ hA', mul_comm]
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (h0 _)
    exact_mod_cast (by omega : A ≤ k + A + 1)

end Erdos1960
