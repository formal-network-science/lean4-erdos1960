module

public import Erdos1960.External.Renyi1959Trees.Series
public import Erdos1960.Section2.Bounds
public import Erdos1960.Section4.Theorem4b
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Section 6: the mean number of isolated trees for `N / n ≤ b < 1/2`

The sum of (2.18) over all orders `k`, with (6.6). The formula (2.18) is used for `k² ≤ N`, and its
errors have a bounded sum. The trees of greater order are few, because the points of the trees of
the first kind are already `n - O(1)`. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N : ℕ}

/-- `M(V_{n,N}) = ∑ k M(τ_k) ≤ n`. -/
private theorem sum_mul_mean_treeCount_le (h : N ≤ n.choose 2) :
    ∑ k ∈ range n, ((k + 1 : ℕ) : ℝ) * mean n N (fun G => (treeCount (k + 1) G : ℝ)) ≤ n := by
  have h1 := equation4_9 n N
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel] at h1
  simp only [add_comm 1] at h1
  rw [← h1]
  refine (mean_mono fun G _ => ?_).trans (mean_const h _).le
  have h2 := Set.ncard_le_ncard (Set.subset_univ {v : Fin n |
    (G.induce (G.connectedComponentMk v).supp).IsTree}) (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_fin] at h2
  exact_mod_cast h2

/-- The mean number of isolated points is `n e^{-2N/n} + O(1)` for `N ≤ n/2`. -/
private theorem abs_mean_treeCount_one_sub_le (hn : 0 < n) (h : N ≤ n.choose 2) (h2 : 2 * N ≤ n) :
    |mean n N (fun G => (treeCount 1 G : ℝ)) - treeMean 1 n N| ≤ 72 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2' : 2 * (N : ℝ) ≤ n := by exact_mod_cast h2
  have hP : treeMean 1 n N = n * Real.exp (-(2 * N / n)) := by
    simp [treeMean, m]
  rcases Nat.lt_or_ge n 36 with h3 | h3
  · -- both numbers are between `0` and `n`
    have h4 : mean n N (fun G => (treeCount 1 G : ℝ)) ≤ n := by
      refine le_trans ?_ (sum_mul_mean_treeCount_le h)
      have h5 := single_le_sum (f := fun k : ℕ => ((k + 1 : ℕ) : ℝ) *
        mean n N (fun G => (treeCount (k + 1) G : ℝ))) (fun k _ => mul_nonneg (by positivity)
          (mean_nonneg fun G _ => Nat.cast_nonneg _)) (mem_range.2 hn)
      simpa using h5
    have h5 : 0 ≤ mean n N (fun G => (treeCount 1 G : ℝ)) :=
      mean_nonneg fun G _ => Nat.cast_nonneg _
    have h6 : treeMean 1 n N ≤ n := by
      rw [hP]
      exact mul_le_of_le_one_right hn'.le (Real.exp_le_one_iff.2 (by
        rw [neg_nonpos]; positivity))
    have h7 : 0 ≤ treeMean 1 n N := by rw [hP]; positivity
    have h8 : (n : ℝ) < 36 := by exact_mod_cast h3
    rw [abs_le]
    constructor <;> linarith
  · have h3' : (36 : ℝ) ≤ n := by exact_mod_cast h3
    obtain ⟨θ, hθ, hiso⟩ := isoProb_eq (n := n) (N := N) (v := 1) (e := 0) (by omega) (by omega)
      (by nlinarith)
    have h4 : mean n N (fun G => (treeCount 1 G : ℝ)) = n * isoProb n N 1 0 := by
      rw [mean_treeCount le_rfl]
      simp
    simp only [Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_add, mul_one,
      pow_zero, one_mul, sub_zero, add_zero] at hθ hiso
    have hlog0 : Real.logFalling N 0 = 0 := by simp [Real.logFalling]
    rw [hlog0, zero_add] at hiso
    set δ : ℝ := 2 * N * (Real.log (1 - 1 / n) + 1 / n) + θ with hδ
    have hx : (0 : ℝ) < 1 - 1 / n := by
      rw [sub_pos, div_lt_one hn']
      linarith
    have h5 : Real.log (1 - 1 / n) + 1 / n ≤ 0 := by
      have := Real.log_le_sub_one_of_pos hx
      linarith
    have h6 : -(2 / (n : ℝ) ^ 2) ≤ Real.log (1 - 1 / n) + 1 / n := by
      have h7 := Real.one_sub_inv_le_log_of_pos hx
      have h8 : 1 - (1 - 1 / (n : ℝ))⁻¹ = -(1 / (n - 1)) := by
        have : (n : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [h8] at h7
      have h9 : -(1 / ((n : ℝ) - 1)) + 1 / n = -(1 / (n * (n - 1))) := by
        have : (n : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring
      have h10 : 1 / ((n : ℝ) * (n - 1)) ≤ 2 / (n : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith
      linarith
    have h7 : |2 * (N : ℝ) * (Real.log (1 - 1 / n) + 1 / n)| ≤ 2 / n := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * N), abs_of_nonpos h5]
      calc 2 * (N : ℝ) * -(Real.log (1 - 1 / n) + 1 / n) ≤ n * (2 / (n : ℝ) ^ 2) :=
            mul_le_mul h2' (by linarith) (by linarith) hn'.le
        _ = 2 / n := by field_simp
    have h8 : |θ| ≤ 34 / n := by
      refine hθ.trans ?_
      have h9 : 3 * (N : ℝ) / (n : ℝ) ^ 2 ≤ 2 / n := by
        rw [div_le_div_iff₀ (by positivity) hn']
        nlinarith
      have h10 : 128 * (N : ℝ) ^ 2 / (n : ℝ) ^ 3 ≤ 32 / n := by
        rw [div_le_div_iff₀ (by positivity) hn']
        have : (2 * (N : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2' 2
        have h11 := mul_le_mul_of_nonneg_right this hn'.le
        nlinarith
      calc _ ≤ 2 / (n : ℝ) + 32 / n := by linarith
        _ = 34 / n := by ring
    have h9 : |δ| ≤ 36 / n := by
      refine (abs_add_le _ _).trans ?_
      calc _ ≤ 2 / (n : ℝ) + 34 / n := add_le_add h7 h8
        _ = 36 / n := by ring
    have h10 : |δ| ≤ 1 := h9.trans ((div_le_one hn').2 h3')
    have h11 : isoProb n N 1 0 = Real.exp (-(2 * N / n)) * Real.exp δ := by
      rw [hiso, ← Real.exp_add]
      congr 1
      rw [hδ]
      ring
    rw [h4, hP, h11]
    have h12 : (n : ℝ) * (Real.exp (-(2 * N / n)) * Real.exp δ) - n * Real.exp (-(2 * N / n)) =
        Real.exp (-(2 * N / n)) * (n * (Real.exp δ - 1)) := by ring
    rw [h12, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hn']
    have h13 : Real.exp (-(2 * N / n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by rw [neg_nonpos]; positivity)
    have h14 : (n : ℝ) * |Real.exp δ - 1| ≤ 72 := by
      calc (n : ℝ) * |Real.exp δ - 1| ≤ n * (2 * (36 / n)) :=
            mul_le_mul_of_nonneg_left ((Real.abs_exp_sub_one_le h10).trans
              (mul_le_mul_of_nonneg_left h9 zero_le_two)) hn'.le
        _ = 72 := by field_simp; norm_num
    calc _ ≤ 1 * (n * |Real.exp δ - 1|) := mul_le_mul_of_nonneg_right h13 (by positivity)
      _ ≤ 72 := by rw [one_mul]; exact h14

/-- The terms of the series of (6.6), weighted by the errors of (2.18), are bounded by those of a
geometric series with weights. -/
private theorem mul_treeMean_le {b : ℝ} (hb : b < 1 / 2) (hN : 0 < N) (hNb : (N : ℝ) / n ≤ b)
    (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2 / n + ((k + 1 : ℕ) : ℝ) ^ 2 / N) *
      treeMean (k + 1) n N ≤
        3 * Real.exp 2 * ((k + 1 : ℕ) * (2 * b * Real.exp (1 - 2 * b)) ^ (k - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set t : ℝ := 2 * N / n with ht
  have ht0 : 0 < t := by positivity
  have htb : t ≤ 2 * b := by rw [ht, mul_div_assoc]; linarith
  set K : ℝ := ((j + 1 + 1 : ℕ) : ℝ) with hK
  have hK0 : 0 < K := by positivity
  have hNt : (N : ℝ) = t * n / 2 := by rw [ht]; field_simp
  have h1 : treeMean (j + 1 + 1) n N =
      n * (K ^ j * t ^ (j + 1) * Real.exp (-(K * t)) / (j + 1 + 1).factorial) := by
    rw [treeMean, m]
    rfl
  -- `k^k / k! ≤ e^k`
  have h2 : K ^ (j + 1 + 1) / (j + 1 + 1).factorial ≤ Real.exp K :=
    Real.pow_div_factorial_le_exp _ hK0.le _
  have h3 : t * Real.exp (1 - t) ≤ 2 * b * Real.exp (1 - 2 * b) := by
    have h4 := Real.strictMonoOn_mul_exp_neg.monotoneOn (Set.mem_Icc.2 ⟨ht0.le, by linarith⟩)
      (Set.mem_Icc.2 ⟨by linarith, by linarith⟩) htb
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos 1).le
    simp only [mul_assoc, ← Real.exp_add] at h5 ⊢
    rwa [show 1 - t = -t + 1 by ring, show 1 - 2 * b = -(2 * b) + 1 by ring]
  have h4 : Real.exp K * Real.exp (-(K * t)) = Real.exp (2 * (1 - t)) * Real.exp (1 - t) ^ j := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    rw [hK]
    push_cast
    ring
  calc K * (K ^ 2 / n + K ^ 2 / N) * treeMean (j + 1 + 1) n N
      = K * (K ^ (j + 1 + 1) / (j + 1 + 1).factorial) *
          ((t + 2) * t ^ j * Real.exp (-(K * t))) := by
        rw [h1, hNt]
        field_simp
        ring
    _ ≤ K * Real.exp K * ((t + 2) * t ^ j * Real.exp (-(K * t))) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK0.le) (by positivity)
    _ = (t + 2) * Real.exp (2 * (1 - t)) * (K * (t * Real.exp (1 - t)) ^ j) := by
        rw [mul_pow]
        linear_combination K * (t + 2) * t ^ j * h4
    _ ≤ 3 * Real.exp 2 * (K * (2 * b * Real.exp (1 - 2 * b)) ^ j) := by
        refine mul_le_mul (mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith))
          (Real.exp_pos _).le (by norm_num)) (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) h3 j) hK0.le) (by positivity) (by positivity)

private theorem summable_weights {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) * y ^ (k - 1) := by
  rw [← summable_nat_add_iff 1]
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := y)
    (by rwa [Real.norm_of_nonneg hy0])
  have h2 := summable_geometric_of_lt_one hy0 hy1
  refine (h1.add (h2.mul_left 2)).congr fun k => ?_
  rw [Nat.add_sub_cancel]
  push_cast
  ring

/-- The numbers `M_{n,N}` of (2.22), for `t = 2N/n`, are the terms of the series of (6.6). -/
private theorem treeMean_succ_eq_term (hN : 0 < N) (hn : 0 < n) (k : ℕ) :
    treeMean (k + 1) n N = (n : ℝ) / (2 * N / n) * (((k + 1 : ℕ) : ℝ) ^ (k + 1 - 2) /
      (k + 1).factorial * (2 * N / n * Real.exp (-(2 * N / n))) ^ (k + 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ht0 : (0 : ℝ) < 2 * N / n := by positivity
  rw [treeMean, m, Nat.add_sub_cancel]
  set t : ℝ := 2 * N / n
  rw [mul_pow, ← Real.exp_natCast_mul, mul_neg, pow_succ t k]
  field_simp

/-- `∑ k M_{n,N}(k) = n`, by the series of the tree function, for `N ≤ n/2`. -/
private theorem hasSum_mul_treeMean (hN : 0 < N) (hn : 0 < n) (h2 : 2 * (N : ℝ) / n ≤ 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * treeMean (k + 1) n N) n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set t : ℝ := 2 * N / n with ht
  have ht0 : 0 < t := by positivity
  have h1 := (Real.hasSum_treeFunction ht0.le h2).mul_left ((n : ℝ) / t)
  rw [div_mul_cancel₀ _ ht0.ne'] at h1
  refine h1.congr_fun ?_
  intro k
  rw [treeMean_succ_eq_term hN hn]
  have h3 : ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (k + 1 - 2) = ((k + 1 : ℕ) : ℝ) ^ k := by
    rcases k with _ | k
    · simp
    · rw [← pow_succ']
      congr 1
  linear_combination (n : ℝ) / t * (1 / (k + 1).factorial * (t * Real.exp (-t)) ^ (k + 1)) * h3

/-- **(6.6)** for `2N/n`: `∑ M_{n,N}(k) = n - N`, for `N ≤ n/2`. -/
private theorem hasSum_treeMean (hN : 0 < N) (hn : 0 < n) (h2 : 2 * (N : ℝ) / n ≤ 1) :
    HasSum (fun k : ℕ => treeMean (k + 1) n N) ((n : ℝ) - N) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set t : ℝ := 2 * N / n with ht
  have ht0 : 0 < t := by positivity
  have h1 := (External.Renyi1959Trees.hasSum_treeSeries ht0.le h2).mul_left ((n : ℝ) / t)
  have h3 : (n : ℝ) / t * (t - t ^ 2 / 2) = n - N := by
    rw [ht]
    field_simp
  rw [h3] at h1
  refine h1.congr_fun fun k => ?_
  rw [treeMean_succ_eq_term hN hn]

/-- The rest of a series with sum `a` over the numbers `k` with `(k + 1)² > N` is at most `Q` when
its terms are bounded there by the terms of a series with sum `Q`. -/
private theorem sub_sum_le_of_hasSum {f q : ℕ → ℝ} {a : ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hq0 : ∀ k, 0 ≤ q k) (hq : Summable q) (hf : HasSum f a) (I : Finset ℕ)
    (hfq : ∀ k ∉ I, f k ≤ q k) : a - ∑ k ∈ I, f k ≤ ∑' k, q k := by
  classical
  rw [sub_le_iff_le_add]
  refine hasSum_le_of_sum_le hf fun s => ?_
  rw [← sum_filter_add_sum_filter_not s (· ∈ I), add_comm]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum fun k hk => hfq k (mem_filter.1 hk).2).trans ?_
    exact hq.sum_le_tsum _ fun k _ => hq0 k
  · exact sum_le_sum_of_subset_of_nonneg (fun k hk => (mem_filter.1 hk).2) fun k _ _ => hf0 k

/-- The mean number of the isolated trees of all orders is `n - N + O(1)` for `N / n ≤ b < 1/2`. -/
theorem abs_sum_mean_treeCount_sub_le {b : ℝ} (hb : b < 1 / 2) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n →
    N ≤ n.choose 2 → (N : ℝ) / n ≤ b →
      |∑ k ∈ range n, mean n N (fun G => (treeCount (k + 1) G : ℝ)) - ((n : ℝ) - N)| ≤ C := by
  rcases lt_or_ge b 0 with hb0 | hb0
  · exact ⟨0, fun n N _ _ h => absurd (h.trans_lt hb0) (not_lt.2 (by positivity))⟩
  obtain ⟨D, hD, herr⟩ := abs_mean_treeCount_sub_le b
  -- the majorant
  set y : ℝ := 2 * b * Real.exp (1 - 2 * b) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by
    have h1 := Real.strictMonoOn_mul_exp_neg (Set.mem_Icc.2 ⟨by linarith, by linarith⟩)
      (Set.mem_Icc.2 ⟨zero_le_one, le_rfl⟩) (by linarith : 2 * b < 1)
    have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos 1)
    simp only [mul_assoc, ← Real.exp_add, one_mul, neg_add_cancel, Real.exp_zero] at h2
    rwa [← mul_assoc, show -(2 * b) + 1 = 1 - 2 * b by ring] at h2
  let q : ℕ → ℝ := fun k => 3 * Real.exp 2 * ((k + 1 : ℕ) * y ^ (k - 1))
  have hq0 : ∀ k, 0 ≤ q k := fun k => by positivity
  have hq : Summable q := (summable_weights hy0 hy1).mul_left _
  set Q : ℝ := ∑' k, q k with hQ
  have hQ0 : 0 ≤ Q := tsum_nonneg hq0
  refine ⟨2 * (72 + D * Q) + 2 * Q + 72, fun n N hn h hNb => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hNb' : (N : ℝ) ≤ b * n := (div_le_iff₀ hn').1 hNb
  have h2N : 2 * N ≤ n := by
    have : (2 * N : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  set M : ℕ → ℝ := fun k => mean n N (fun G => (treeCount (k + 1) G : ℝ)) with hM
  have hM0 : ∀ k, 0 ≤ M k := fun k => mean_nonneg fun G _ => Nat.cast_nonneg _
  have hMn : ∑ k ∈ range n, ((k + 1 : ℕ) : ℝ) * M k ≤ n := sum_mul_mean_treeCount_le h
  have hMle : ∀ s : Finset ℕ, ∑ k ∈ s, M k ≤ ∑ k ∈ s, ((k + 1 : ℕ) : ℝ) * M k := fun s =>
    sum_le_sum fun k _ => le_mul_of_one_le_left (hM0 k) (by push_cast; linarith [
      (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have h1 : |M 0 - treeMean 1 n N| ≤ 72 := abs_mean_treeCount_one_sub_le hn h h2N
  have hDQ : 0 ≤ D * Q := mul_nonneg hD.le hQ0
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- without edges all the points are isolated
    have h2 : treeMean 1 n 0 = n := by simp [treeMean, m]
    rw [h2] at h1
    have h3 : M 0 ≤ ∑ k ∈ range n, M k :=
      single_le_sum (fun k _ => hM0 k) (mem_range.2 hn)
    have h4 := (hMle (range n)).trans hMn
    rw [Nat.cast_zero, sub_zero, abs_le]
    have h5 := (abs_le.1 h1).1
    constructor <;> linarith
  set P : ℕ → ℝ := fun k => treeMean (k + 1) n N with hP
  have hP0 : ∀ k, 0 ≤ P k := fun k => by
    simp only [hP, treeMean, m]
    positivity
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h2N' : 2 * (N : ℝ) / n ≤ 1 := by
    rw [div_le_one hn']
    exact_mod_cast h2N
  have hsum1 : HasSum (fun k => ((k + 1 : ℕ) : ℝ) * P k) n := hasSum_mul_treeMean hN hn h2N'
  have hsum2 : HasSum P ((n : ℝ) - N) := hasSum_treeMean hN hn h2N'
  have hq1 : ∀ k, 1 ≤ k → ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2 / n +
      ((k + 1 : ℕ) : ℝ) ^ 2 / N) * P k ≤ q k := fun k hk => mul_treeMean_le hb hN hNb hn hk
  -- the orders `k` with `k² ≤ N`
  set I : Finset ℕ := (range n).filter fun k => (k + 1) ^ 2 ≤ N with hI
  have hIn : ∀ k, k ∉ I → N < (k + 1) ^ 2 := by
    intro k hk
    by_contra h3
    rw [not_lt] at h3
    refine hk (mem_filter.2 ⟨mem_range.2 ?_, h3⟩)
    nlinarith
  have htail : ∀ k, k ∉ I → ((k + 1 : ℕ) : ℝ) * P k ≤ q k := by
    intro k hk
    have h3 := hIn k hk
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · rw [zero_add, one_pow] at h3
        omega
      · exact hk1
    refine le_trans ?_ (hq1 k hk1)
    have h4 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / N := by
      rw [one_le_div hN']
      exact_mod_cast h3.le
    have h5 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / n + ((k + 1 : ℕ) : ℝ) ^ 2 / N := by
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / n := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h5) (hP0 k)
  have hT1 : (n : ℝ) - ∑ k ∈ I, ((k + 1 : ℕ) : ℝ) * P k ≤ Q :=
    sub_sum_le_of_hasSum (fun k => mul_nonneg (by positivity) (hP0 k)) hq0 hq hsum1 I htail
  have hT2 : (n : ℝ) - N - ∑ k ∈ I, P k ≤ Q := by
    refine sub_sum_le_of_hasSum hP0 hq0 hq hsum2 I fun k hk => le_trans ?_ (htail k hk)
    exact le_mul_of_one_le_left (hP0 k) (by push_cast; linarith [
      (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hT2' : 0 ≤ (n : ℝ) - N - ∑ k ∈ I, P k :=
    sub_nonneg.2 (sum_le_hasSum I (fun k _ => hP0 k) hsum2)
  -- the errors of (2.18)
  have herr' : ∑ k ∈ I, ((k + 1 : ℕ) : ℝ) * |M k - P k| ≤ 72 + D * Q := by
    have h3 : ∀ k ∈ I, ((k + 1 : ℕ) : ℝ) * |M k - P k| ≤ (if k = 0 then 72 else 0) + D * q k := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · rw [ite_eq_left rfl]
        have h4 : ((0 + 1 : ℕ) : ℝ) * |M 0 - P 0| ≤ 72 := by simpa using h1
        have h5 := mul_nonneg hD.le (hq0 0)
        linarith
      · rw [ite_eq_right hk1.ne', zero_add]
        have h4 : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ N := by exact_mod_cast (mem_filter.1 hk).2
        have h5 : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
        have h6 := herr n N (k + 1) (by omega) hN h hNb' (h4.trans h5) h4
        calc ((k + 1 : ℕ) : ℝ) * |M k - P k| ≤ ((k + 1 : ℕ) : ℝ) *
              (D * (((k + 1 : ℕ) : ℝ) ^ 2 / n + ((k + 1 : ℕ) : ℝ) ^ 2 / N) * P k) :=
              mul_le_mul_of_nonneg_left h6 (by positivity)
          _ = D * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2 / n +
              ((k + 1 : ℕ) : ℝ) ^ 2 / N) * P k) := by ring
          _ ≤ D * q k := mul_le_mul_of_nonneg_left (hq1 k hk1) hD.le
    refine (sum_le_sum h3).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hq.sum_le_tsum _ fun k _ => hq0 k) hD.le)
    rw [sum_ite_eq']
    split_ifs <;> norm_num
  have herr1 : |∑ k ∈ I, (M k - P k)| ≤ 72 + D * Q := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun k _ => ?_) herr')
    exact le_mul_of_one_le_left (abs_nonneg _) (by push_cast; linarith [
      (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have herr2 : ∑ k ∈ I, ((k + 1 : ℕ) : ℝ) * P k - ∑ k ∈ I, ((k + 1 : ℕ) : ℝ) * M k ≤
      72 + D * Q := by
    rw [← sum_sub_distrib]
    refine le_trans (sum_le_sum fun k _ => ?_) herr'
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_sub_comm _ _).le) (by positivity)
  -- the trees of greater order
  have hsplit : ∀ f : ℕ → ℝ, ∑ k ∈ range n, f k =
      ∑ k ∈ I, f k + ∑ k ∈ (range n).filter fun k => ¬ (k + 1) ^ 2 ≤ N, f k := fun f =>
    (sum_filter_add_sum_filter_not (range n) _ f).symm
  have hrest := hMle ((range n).filter fun k => ¬ (k + 1) ^ 2 ≤ N)
  have hrest0 : 0 ≤ ∑ k ∈ (range n).filter (fun k => ¬ (k + 1) ^ 2 ≤ N), M k :=
    sum_nonneg fun k _ => hM0 k
  rw [hsplit] at hMn ⊢
  rw [sum_sub_distrib] at herr1
  obtain ⟨h3, h4⟩ := abs_le.1 herr1
  rw [abs_le]
  constructor <;> linarith

end Erdos1960
