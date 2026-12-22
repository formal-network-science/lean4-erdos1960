module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Section 5: the sums `∑ e^{-ck²/n} / k`

The terms with `k > √n` have a bounded sum, and the other terms behave like the harmonic series. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

private theorem sum_union_le_add {s t : Finset ℕ} {f : ℕ → ℝ} (h : ∀ k, 0 ≤ f k) :
    ∑ k ∈ s ∪ t, f k ≤ ∑ k ∈ s, f k + ∑ k ∈ t, f k := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun k _ => h k)

/-- A finite sum from `3` on as a series. -/
theorem sum_Icc_three_eq_tsum {f : ℕ → ℝ} {n : ℕ} (h : ∀ k, n < k → f k = 0) :
    ∑ k ∈ Icc 3 n, f k = ∑' k, f (k + 3) := by
  rw [tsum_eq_sum (s := range (n - 2)) fun k hk => h _ (by
    rw [mem_range, not_lt] at hk; omega)]
  refine (sum_nbij' (fun k => k + 3) (fun k => k - 3) ?_ ?_ ?_ ?_ ?_).symm
  · intro k hk; simp only [mem_range] at hk; simp only [mem_Icc]; omega
  · intro k hk; simp only [mem_Icc] at hk; simp only [mem_range]; omega
  · intro k _; simp
  · intro k hk; simp only [mem_Icc] at hk; omega
  · intro k _; rfl

/-- `∑_{x < k ≤ y} 1/k ≤ 1 + log y - log x`. -/
theorem sum_one_div_Ioc_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, (1 / k : ℝ) ≤ 1 + Real.log y - Real.log x := by
  have h1 := harmonic_floor_le_one_add_log y (hx.trans hxy)
  have h2 := log_le_harmonic_floor x (by linarith)
  rw [harmonic_eq_sum_Icc] at h1 h2
  push_cast at h1 h2
  have h3 : ∑ k ∈ Icc 1 ⌊x⌋₊, (1 / k : ℝ) + ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, (1 / k : ℝ) =
      ∑ k ∈ Icc 1 ⌊y⌋₊, (1 / k : ℝ) := by
    rw [← sum_union]
    · congr 1
      ext k
      simp only [mem_union, mem_Icc, mem_Ioc]
      have := Nat.floor_mono hxy
      omega
    · rw [disjoint_left]
      intro k h4 h5
      simp only [mem_Icc, mem_Ioc] at h4 h5
      omega
  simp only [one_div] at h3 ⊢
  linarith

/-- The terms with `k > √n` have a bounded sum. -/
theorem sum_exp_tail_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Ioc ⌊√(n : ℝ)⌋₊ n, 1 / (k : ℝ) * Real.exp (-(c * (k : ℝ) ^ 2 / n)) ≤ 1 + 1 / c := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1
  have hs0 : 0 < √(n : ℝ) := by linarith
  have hss : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by linarith)
  set r : ℝ := Real.exp (-(c / √n)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hx : 0 < c / √n := by positivity
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; linarith
  have h1 : ∀ k ∈ Ioc ⌊√(n : ℝ)⌋₊ n, 1 / (k : ℝ) * Real.exp (-(c * (k : ℝ) ^ 2 / n)) ≤
      1 / √n * r ^ k := by
    intro k hk
    have h2 : √(n : ℝ) < k := (Nat.floor_lt hs0.le).1 (mem_Ioc.1 hk).1
    rw [hr, ← Real.exp_natCast_mul]
    refine mul_le_mul (one_div_le_one_div_of_le hs0 h2.le) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (by positivity)
    have h3 : c * (k : ℝ) ^ 2 / n = c * (k / √n) ^ 2 := by rw [div_pow, hss]; ring
    have h4 : (1 : ℝ) ≤ k / √n := (one_le_div hs0).2 h2.le
    rw [h3, mul_neg, neg_le_neg_iff]
    calc (k : ℝ) * (c / √n) = c * (k / √n * 1) := by ring
      _ ≤ c * (k / √n * (k / √n)) := by gcongr
      _ = c * (k / √n) ^ 2 := by ring
  have h2 : (1 - r)⁻¹ ≤ 1 + √n / c := by
    have h3 : r ≤ 1 / (1 + c / √n) := by
      rw [hr, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (c / √n)])
    have h4 : (1 + √n / c)⁻¹ ≤ 1 - r := by
      have h5 : (1 + √n / c)⁻¹ = 1 - 1 / (1 + c / √n) := by field_simp; ring
      rw [h5]; linarith
    exact inv_le_of_inv_le₀ (by positivity) h4
  calc ∑ k ∈ Ioc ⌊√(n : ℝ)⌋₊ n, 1 / (k : ℝ) * Real.exp (-(c * (k : ℝ) ^ 2 / n))
      ≤ ∑ k ∈ Ioc ⌊√(n : ℝ)⌋₊ n, 1 / √n * r ^ k := sum_le_sum h1
    _ ≤ ∑ k ∈ range (n + 1), 1 / √n * r ^ k := by
        refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => by positivity
        simp only [mem_Ioc, mem_range] at hk ⊢
        omega
    _ = 1 / √n * ∑ k ∈ range (n + 1), r ^ k := by rw [mul_sum]
    _ ≤ 1 / √n * (1 - r)⁻¹ := by
        gcongr
        exact (Summable.sum_le_tsum _ (fun k _ => by positivity)
          (summable_geometric_of_lt_one hr0.le hr1)).trans_eq
          (tsum_geometric_of_lt_one hr0.le hr1)
    _ ≤ 1 / √n * (1 + √n / c) := by gcongr
    _ = 1 / √n + 1 / c := by field_simp
    _ ≤ 1 + 1 / c := by
        gcongr
        rw [div_le_one hs0]; exact hs1

theorem tendsto_log_natCast : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `∑ e^{-3k²/2n} / 2k` differs from `(log n) / 4` by a bounded quantity. -/
theorem abs_sum_exp_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |∑ k ∈ Icc 3 n, 1 / (2 * k : ℝ) * Real.exp (-(3 * (k : ℝ) ^ 2 / (2 * n))) -
      1 / 4 * Real.log n| ≤ 3 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1
  have hlog : Real.log √(n : ℝ) = Real.log n / 2 := Real.log_sqrt hn0.le
  set s : ℕ := ⌊√(n : ℝ)⌋₊ with hs
  have hss : (s : ℝ) ≤ √n := Nat.floor_le (by linarith)
  have hsn : s ≤ n := by
    have h1 : √(n : ℝ) ≤ n := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    exact_mod_cast hss.trans h1
  have h0 : ∀ k : ℕ, 0 ≤ 1 / (2 * k : ℝ) * Real.exp (-(3 * (k : ℝ) ^ 2 / (2 * n))) := fun k => by
    positivity
  have hup := harmonic_floor_le_one_add_log _ hs1
  have hlow := log_le_harmonic_floor √(n : ℝ) (by linarith)
  rw [harmonic_eq_sum_Icc, ← hs, hlog] at hup hlow
  push_cast at hup hlow
  rw [abs_le]
  constructor
  · -- the terms with `k ≤ √n`
    have h1 : ∑ k ∈ Icc 3 s, (1 / 2 * (k : ℝ)⁻¹ - 3 / (4 * n) * s) ≤
        ∑ k ∈ Icc 3 n, 1 / (2 * k : ℝ) * Real.exp (-(3 * (k : ℝ) ^ 2 / (2 * n))) := by
      refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc le_rfl hsn) fun k _ _ => h0 k)
      have hk0 : (0 : ℝ) < k := by
        have := (mem_Icc.1 hk).1
        exact_mod_cast (by omega : 0 < k)
      have hks : (k : ℝ) ≤ s := by exact_mod_cast (mem_Icc.1 hk).2
      have h2 := Real.add_one_le_exp (-(3 * (k : ℝ) ^ 2 / (2 * n)))
      calc 1 / 2 * (k : ℝ)⁻¹ - 3 / (4 * n) * s ≤ 1 / 2 * (k : ℝ)⁻¹ - 3 / (4 * n) * k := by gcongr
        _ = 1 / (2 * k) * (-(3 * (k : ℝ) ^ 2 / (2 * n)) + 1) := by field_simp; ring
        _ ≤ _ := by gcongr
    have h2 : ∑ k ∈ Icc 1 s, (k : ℝ)⁻¹ ≤ ∑ k ∈ Icc 3 s, (k : ℝ)⁻¹ + 3 / 2 := by
      have h3 : Icc 1 s ⊆ Icc 3 s ∪ {1, 2} := by
        intro k hk
        simp only [mem_union, mem_Icc, mem_insert, mem_singleton] at hk ⊢
        omega
      refine (sum_le_sum_of_subset_of_nonneg h3 fun k _ _ => by positivity).trans ?_
      refine (sum_union_le_add fun k => by positivity).trans ?_
      norm_num
    have h3 : ∑ k ∈ Icc 3 s, 3 / (4 * n : ℝ) * s ≤ 3 / 4 := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
      have h4 : ((s + 1 - 3 : ℕ) : ℝ) ≤ s := by exact_mod_cast (by omega : s + 1 - 3 ≤ s)
      have h5 : (s : ℝ) * s ≤ n := by
        have := mul_le_mul hss hss (Nat.cast_nonneg _) (by linarith)
        rwa [Real.mul_self_sqrt hn0.le] at this
      calc ((s + 1 - 3 : ℕ) : ℝ) * (3 / (4 * n) * s) ≤ s * (3 / (4 * n) * s) := by gcongr
        _ = 3 / (4 * n) * (s * s) := by ring
        _ ≤ 3 / (4 * n) * n := by gcongr
        _ = 3 / 4 := by field_simp
    rw [sum_sub_distrib, ← mul_sum] at h1
    linarith
  · have h1 : Icc 3 n ⊆ Icc 1 s ∪ Ioc s n := by
      intro k hk
      simp only [mem_union, mem_Icc, mem_Ioc] at hk ⊢
      omega
    have h2 := sum_exp_tail_le (c := 3 / 2) (by norm_num) hn
    rw [← hs] at h2
    have h3 : ∑ k ∈ Icc 3 n, 1 / (2 * k : ℝ) * Real.exp (-(3 * (k : ℝ) ^ 2 / (2 * n))) ≤
        ∑ k ∈ Icc 1 s, 1 / 2 * (k : ℝ)⁻¹ +
          ∑ k ∈ Ioc s n, 1 / 2 * (1 / (k : ℝ) * Real.exp (-(3 / 2 * (k : ℝ) ^ 2 / n))) := by
      refine (sum_le_sum_of_subset_of_nonneg h1 fun k _ _ => h0 k).trans
        ((sum_union_le_add h0).trans (add_le_add (sum_le_sum fun k _ => ?_)
          (sum_le_sum fun k _ => le_of_eq ?_)))
      · have h4 : Real.exp (-(3 * (k : ℝ) ^ 2 / (2 * n))) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_nonpos]; positivity
        calc _ ≤ 1 / (2 * k : ℝ) * 1 := by gcongr
          _ = _ := by rw [mul_one, one_div, mul_inv, one_div]
      · rw [show 3 * (k : ℝ) ^ 2 / (2 * n) = 3 / 2 * (k : ℝ) ^ 2 / n by ring]
        ring
    rw [← mul_sum, ← mul_sum] at h3
    linarith

end Erdos1960
