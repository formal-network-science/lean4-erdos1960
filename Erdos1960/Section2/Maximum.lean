module

public import Erdos1960.Section2.Moments
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # Section 2: the functions `m_k`

The mean number of isolated trees of order `k` is asymptotically `n m_k(2N / n)`. The function `m_k`
increases up to `(k-1)/k` and then decreases, so that the mean number of trees of order `k` is
largest for `N ~ (n/2)(1 - 1/k)`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

variable {k : ℕ}

/-- The derivative of `m_k`, multiplied by `t`. -/
private theorem hasDerivAt_m (k : ℕ) (t : ℝ) : ∃ d : ℝ, HasDerivAt (m k) d t ∧
    t * d = (k : ℝ) ^ (k - 2) / k.factorial * (t ^ (k - 1) * Real.exp (-(k * t))) *
      ((k - 1 : ℕ) - k * t) := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(k * t))) (Real.exp (-(k * t)) * -(k * 1)) t :=
    ((hasDerivAt_id t).const_mul (k : ℝ)).neg.exp
  have h2 := (((hasDerivAt_pow (k - 1) t).const_mul ((k : ℝ) ^ (k - 2))).mul h1).div_const
    (k.factorial : ℝ)
  refine ⟨_, h2, ?_⟩
  rcases Nat.eq_zero_or_pos (k - 1) with h | h
  · simp only [h, pow_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add, zero_sub]
    ring
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, Nat.add_sub_cancel_left, pow_add, pow_one]
    push_cast
    ring

theorem continuous_m (k : ℕ) : Continuous (m k) := by
  unfold m; fun_prop

theorem m_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ m k t := by
  unfold m; positivity

theorem m_pos (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) : 0 < m k t := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  unfold m; positivity

/-- **Section 2** (`s2:mk:increasing`). `m_k` increases for `t < (k-1)/k`. -/
theorem m_strictMonoOn (hk : 1 ≤ k) : StrictMonoOn (m k) (Set.Icc 0 ((k - 1 : ℝ) / k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_m k).continuousOn fun t ht => ?_
  rw [interior_Icc, Set.mem_Ioo, lt_div_iff₀ hk0] at ht
  obtain ⟨d, hd, hd'⟩ := hasDerivAt_m k t
  rw [hd.deriv]
  have ht0 := ht.1
  refine pos_of_mul_pos_right (a := t) ?_ ht0.le
  rw [hd', Nat.cast_sub hk, Nat.cast_one]
  have : 0 < (k : ℝ) - 1 - k * t := by linarith
  positivity

/-- **Section 2** (`s2:mk:decreasing`). `m_k` decreases for `t > (k-1)/k`. -/
theorem m_strictAntiOn (hk : 1 ≤ k) : StrictAntiOn (m k) (Set.Ici ((k - 1 : ℝ) / k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_m k).continuousOn fun t ht => ?_
  rw [interior_Ici, Set.mem_Ioi] at ht
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (by linarith) hk0.le) ht
  rw [div_lt_iff₀ hk0] at ht
  obtain ⟨d, hd, hd'⟩ := hasDerivAt_m k t
  rw [hd.deriv]
  by_contra hcon
  have h1 : 0 ≤ t * d := mul_nonneg ht0.le (not_lt.1 hcon)
  rw [hd', Nat.cast_sub hk, Nat.cast_one] at h1
  have h2 : 0 < (k : ℝ) ^ (k - 2) / k.factorial * (t ^ (k - 1) * Real.exp (-(k * t))) := by
    positivity
  nlinarith

/-- **Section 2** (`s2:mk:order`). `m_k(t) ≥ m_{k+1}(t)` for every `t > 0`. -/
theorem m_succ_le (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) : m (k + 1) t ≤ m k t := by
  have h1 : t * Real.exp (-t) ≤ Real.exp (-1) := by
    have h2 := Real.add_one_le_exp (t - 1)
    calc t * Real.exp (-t) ≤ Real.exp (t - 1) * Real.exp (-t) := by gcongr; linarith
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) = Real.exp (-(k * t)) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rcases hk.eq_or_lt with rfl | hk2
  · have h4 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have h5 := Real.exp_pos (-(((1 : ℕ) : ℝ) * t))
    simp only [m, h3]
    norm_num
    nlinarith [Real.exp_pos (-t)]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk2
    -- `(1 + 1/k)^{k-2} ≤ e`
    have hk0 : (0 : ℝ) < ((1 + 1 + j : ℕ) : ℝ) := by positivity
    have h6 : (((1 + 1 + j + 1 : ℕ) : ℝ)) ^ j ≤ ((1 + 1 + j : ℕ) : ℝ) ^ j * Real.exp 1 := by
      have h7 : ((1 + 1 + j + 1 : ℕ) : ℝ) ≤
          ((1 + 1 + j : ℕ) : ℝ) * Real.exp (1 / ((1 + 1 + j : ℕ) : ℝ)) := by
        have := Real.add_one_le_exp (1 / ((1 + 1 + j : ℕ) : ℝ))
        calc ((1 + 1 + j + 1 : ℕ) : ℝ) =
              ((1 + 1 + j : ℕ) : ℝ) * (1 / ((1 + 1 + j : ℕ) : ℝ) + 1) := by
              field_simp; push_cast; ring
          _ ≤ _ := by gcongr
      calc _ ≤ (((1 + 1 + j : ℕ) : ℝ) * Real.exp (1 / ((1 + 1 + j : ℕ) : ℝ))) ^ j := by gcongr
        _ = ((1 + 1 + j : ℕ) : ℝ) ^ j * Real.exp (j * (1 / ((1 + 1 + j : ℕ) : ℝ))) := by
          rw [mul_pow, ← Real.exp_natCast_mul]
        _ ≤ _ := by
          gcongr
          rw [mul_one_div, div_le_one hk0]
          push_cast; linarith
    have e1 : 1 + 1 + j + 1 - 2 = j + 1 := by omega
    have e2 : 1 + 1 + j + 1 - 1 = j + 1 + 1 := by omega
    have e3 : 1 + 1 + j - 2 = j := by omega
    have e4 : 1 + 1 + j - 1 = j + 1 := by omega
    rw [m, m, h3, e1, e2, e3, e4, Nat.factorial_succ, Nat.cast_mul]
    set K : ℝ := ((1 + 1 + j + 1 : ℕ) : ℝ) with hK
    set F : ℝ := ((1 + 1 + j).factorial : ℝ) with hF
    have hK0 : 0 < K := by positivity
    have hF0 : 0 < F := by positivity
    set E := Real.exp (-(((1 + 1 + j : ℕ) : ℝ) * t))
    calc K ^ (j + 1) * t ^ (j + 1 + 1) * (E * Real.exp (-t)) / (K * F)
        = K ^ j * (t * Real.exp (-t)) * (t ^ (j + 1) * E / F) := by field_simp; ring
      _ ≤ (((1 + 1 + j : ℕ) : ℝ) ^ j * Real.exp 1) * Real.exp (-1) * (t ^ (j + 1) * E / F) := by
          gcongr
      _ = ((1 + 1 + j : ℕ) : ℝ) ^ j * (t ^ (j + 1) * E / F) := by
          rw [mul_assoc (_ ^ j), ← Real.exp_add]; simp
      _ = _ := by ring

/-- The greatest value of `m_k` is `m_k((k-1)/k)`. -/
theorem m_le_max (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) : m k t ≤ m k ((k - 1 : ℝ) / k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℝ) ≤ (k - 1 : ℝ) / k := div_nonneg (by linarith) (by linarith)
  rcases le_total t ((k - 1 : ℝ) / k) with h | h
  · exact (m_strictMonoOn hk).monotoneOn ⟨ht, h⟩ ⟨h0, le_rfl⟩ h
  · exact (m_strictAntiOn hk).antitoneOn Set.self_mem_Ici h h

/-- The value of `m_k` at `(k-1)/k`. -/
private theorem m_max_eq (hk : 1 ≤ k) : m k ((k - 1 : ℝ) / k) =
    (1 - 1 / k) ^ (k - 1) * Real.exp (-(k - 1 : ℝ)) * (k : ℝ) ^ (k - 2) / k.factorial := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [m, mul_div_cancel₀ _ hk0, sub_div, div_self hk0]
  ring

/-- By (2.18), `M(τ_k) / n - m_k(2N / n)` tends to `0` when `N` tends to infinity and
`N = o(n^{3/2})`. -/
theorem tendsto_mean_div_sub_m (hk : 1 ≤ k) {N : ℕ → ℕ} (hN : Admissible N)
    (hlim : Tendsto N atTop atTop)
    (hsmall : Tendsto (fun n => (N n : ℝ) ^ 2 / (n : ℝ) ^ 3) atTop (𝓝 0)) :
    Tendsto (fun n => mean n (N n) (fun G => (treeCount k G : ℝ)) / n - m k (2 * N n / n)) atTop
      (𝓝 0) := by
  obtain ⟨C, hC⟩ := equation2_18 hk
  have h1 : Tendsto (fun n => error 1 n (N n)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => (1 : ℝ) / N n) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hlim)
    simpa [error] using h2.add hsmall
  have h2 := (h1.const_mul |C|).mul_const (m k ((k - 1 : ℝ) / k))
  rw [mul_zero, zero_mul] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [hN, hlim.eventually_gt_atTop 0, h1.eventually_le_const one_pos,
    eventually_gt_atTop 0] with n hn hn' hE hn0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn0
  have h3 := hC n (N n) hn' hn hE
  rw [treeMean] at h3
  have h4 := m_le_max hk (t := 2 * N n / n) (by positivity)
  have h5 := m_nonneg k (t := 2 * N n / n) (by positivity)
  have h6 := error_nonneg 1 n (N n)
  have e : mean n (N n) (fun G => (treeCount k G : ℝ)) / n - m k (2 * N n / n) =
      (mean n (N n) (fun G => (treeCount k G : ℝ)) - n * m k (2 * N n / n)) / n := by
    field_simp
  rw [Real.norm_eq_abs, e, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
  calc _ ≤ C * error 1 n (N n) * (n * m k (2 * N n / n)) := h3
    _ ≤ |C| * error 1 n (N n) * (n * m k (2 * N n / n)) := by
        gcongr
        exact le_abs_self C
    _ ≤ |C| * error 1 n (N n) * (n * m k ((k - 1 : ℝ) / k)) := by gcongr
    _ = _ := by ring

/-- For `N ~ (n/2)(1 - 1/k)`, `k ≥ 2`, the mean number of isolated trees of order `k` is
asymptotically `n` times the greatest value of `m_k`. -/
private theorem exists_edges_max (hk : 2 ≤ k) : ∃ N : ℕ → ℕ, Admissible N ∧
    Tendsto (fun n => mean n (N n) (fun G => (treeCount k G : ℝ)) / n) atTop
      (𝓝 (m k ((k - 1 : ℝ) / k))) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set t : ℝ := (k - 1 : ℝ) / k with ht
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (⌊t / 2 * n⌋₊ : ℝ) / n) atTop (𝓝 (t / 2)) :=
    (tendsto_nat_floor_mul_div_atTop (by positivity)).comp hcast
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hadm : Admissible fun n : ℕ => ⌊t / 2 * n⌋₊ := by
    refine admissible_of_tendsto_div_sq ?_
    have := h1.mul hinv
    rw [mul_zero] at this
    exact this.congr fun n => by ring
  refine ⟨fun n => ⌊t / 2 * n⌋₊, hadm, ?_⟩
  have h2 := tendsto_mean_div_sub_m (by omega : 1 ≤ k) hadm
    (tendsto_nat_floor_atTop.comp (hcast.const_mul_atTop (by positivity))) (by
      have := (h1.pow 2).mul hinv
      rw [mul_zero] at this
      exact this.congr fun n => by ring)
  have h3 : Tendsto (fun n : ℕ => m k (2 * ⌊t / 2 * n⌋₊ / n)) atTop (𝓝 (m k t)) := by
    have h4 := ((continuous_m k).tendsto _).comp (h1.const_mul 2)
    rw [show 2 * (t / 2) = t by ring] at h4
    refine h4.congr fun n => ?_
    simp only [Function.comp]
    rw [mul_div_assoc]
  simpa using h2.add h3

/-- **Section 2** (`s2:max`). For a given `n` the mean number of isolated trees of order `k` reaches
its maximum for `N ~ (n/2)(1 - 1/k)`, and the maximum is asymptotically
`n (1 - 1/k)^{k-1} e^{-(k-1)} k^{k-2} / k!`.

Departure from the paper: the paper compares the values of `n m_k(2N / n)`, which is asymptotically
equal to the mean number by (2.18), but (2.18) needs that `N` tends to infinity and that
`N = o(n^{3/2})`. The bound `M(τ_k) ≤ C n m_k(2N / n)` for all `N` (`mean_choose_treeCount_le`)
shows first that the maximum is reached for `N` of the order of magnitude `n` when `k ≥ 2`; for
`k = 1` it is reached for `N = 0`. -/
theorem tendsto_of_isMax (hk : 1 ≤ k) {N : ℕ → ℕ} (hN : ∀ n, N n ≤ n.choose 2)
    (hmax : ∀ n, ∀ N' ≤ n.choose 2, mean n N' (fun G => (treeCount k G : ℝ)) ≤
      mean n (N n) fun G => (treeCount k G : ℝ)) :
    Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 ((1 - 1 / k) / 2)) ∧
      (fun n => mean n (N n) fun G => (treeCount k G : ℝ)) ~[atTop] fun n : ℕ =>
        n * ((1 - 1 / k) ^ (k - 1) * Real.exp (-(k - 1 : ℝ)) *
          (k : ℝ) ^ (k - 2) / k.factorial) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hadm : Admissible N := Eventually.of_forall hN
  rw [show (1 - 1 / (k : ℝ)) / 2 = (k - 1 : ℝ) / k / 2 by field_simp]
  simp only [← m_max_eq hk]
  rcases hk.eq_or_lt with rfl | hk2
  · -- isolated points: the maximum is reached for `N = 0`
    have h1 : ∀ᶠ n in atTop, N n = 0 := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      by_contra hne
      have h2 := hmax n 0 (Nat.zero_le _)
      have h3 : ∀ N', mean n N' (fun G => (treeCount 1 G : ℝ)) = n * isoProb n N' 1 0 := by
        intro N'
        have := mean_choose_treeCount_eq_isoProb (n := n) (N := N') le_rfl 1
        simpa using this
      rw [h3, h3] at h2
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have h4 : isoProb n 0 1 0 = 1 := by simp [isoProb]
      have h5 : ((n - 1).choose 2 : ℝ) < n.choose 2 := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [show 2 + j - 1 = j + 1 by omega, show 2 + j = j + 1 + 1 by omega,
          Nat.choose_succ_succ' (j + 1) 1]
        push_cast
        rw [Nat.choose_one_right]
        push_cast
        have : (0 : ℝ) ≤ j := j.cast_nonneg
        linarith
      have h6 : isoProb n (N n) 1 0 < 1 := by
        have h7 := isoProb_le (v := 1) (Nat.zero_le (N n)) (hN n) (by
          have : (n - 1).choose 2 < n.choose 2 := by exact_mod_cast h5
          omega)
        refine h7.trans_lt ?_
        have h8 : (0 : ℝ) < n.choose 2 := lt_of_le_of_lt (Nat.cast_nonneg _) h5
        simp only [Nat.descFactorial_zero, Nat.cast_one, div_one, one_mul, Nat.sub_zero]
        exact pow_lt_one₀ (by positivity) ((div_lt_one h8).2 h5) hne
      rw [h4] at h2
      nlinarith
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1] with n hn
      simp [hn]
    · refine (Asymptotics.IsEquivalent.refl).congr_left ?_
      filter_upwards [h1] with n hn
      have := mean_choose_treeCount_eq_isoProb (n := n) (N := 0) le_rfl 1
      rw [hn]
      simp [m, isoProb] at this ⊢
      exact this.symm
  -- trees of order `k ≥ 2`
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  set t : ℝ := (k - 1 : ℝ) / k with ht
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have hmt : 0 < m k t := m_pos hk ht0
  obtain ⟨N', hN', hlim'⟩ := exists_edges_max hk2
  have hle : ∀ᶠ n in atTop, mean n (N' n) (fun G => (treeCount k G : ℝ)) / n ≤
      mean n (N n) (fun G => (treeCount k G : ℝ)) / n := by
    filter_upwards [hN'] with n hn
    exact div_le_div_of_nonneg_right (hmax n _ hn) (Nat.cast_nonneg _)
  set u : ℕ → ℝ := fun n => 2 * N n / n with hu
  have hu0 : ∀ n, 0 ≤ u n := fun n => by positivity
  -- `2 N / n` stays between two positive constants
  obtain ⟨C, hC0, hC⟩ := mean_choose_treeCount_le hk
  have h1 : ∀ᶠ n in atTop, m k t / 2 < C * m k (u n) := by
    filter_upwards [hle, hlim'.eventually_const_lt (half_lt_self hmt), eventually_gt_atTop 0]
      with n h2 h3 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 := hC 1 n (N n) hn (hN n)
    simp only [Nat.choose_one_right, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h4
    refine (h3.trans_le h2).trans_le ?_
    rw [div_le_iff₀ hn0]
    refine h4.trans (le_of_eq ?_)
    rw [treeMean]; ring
  obtain ⟨δ, hδ, h2⟩ : ∃ δ > 0, ∀ᶠ n in atTop, δ ≤ u n := by
    have h3 : Tendsto (fun s => C * m k s) (𝓝 0) (𝓝 0) := by
      have := ((continuous_m k).tendsto 0).const_mul C
      have h0 : m k 0 = 0 := by simp [m, zero_pow (by omega : k - 1 ≠ 0)]
      rwa [h0, mul_zero] at this
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 (h3.eventually_lt_const (half_pos hmt))
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [h1] with n hn
    by_contra hcon
    refine lt_asymm hn (h4 ?_)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu0 n)]
    exact not_le.1 hcon
  obtain ⟨B, h3⟩ : ∃ B, ∀ᶠ n in atTop, u n ≤ B := by
    have h3 : Tendsto (fun s => C * m k s) atTop (𝓝 0) := by
      have h4 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k - 1)).comp
        (tendsto_id.const_mul_atTop (by linarith : (0 : ℝ) < k))).const_mul
          (C * ((k : ℝ) ^ (k - 2) / k.factorial / (k : ℝ) ^ (k - 1)))
      rw [mul_zero] at h4
      refine h4.congr fun s => ?_
      simp only [Function.comp, id, m, mul_pow]
      field_simp
    obtain ⟨B, hB⟩ := eventually_atTop.1 (h3.eventually_lt_const (half_pos hmt))
    refine ⟨B, ?_⟩
    filter_upwards [h1] with n hn
    by_contra hcon
    exact lt_asymm hn (hB _ (not_le.1 hcon).le)
  -- hence (2.18) applies
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h4 : Tendsto N atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1
      (tendsto_atTop_mono' _ ?_ (hcast.const_mul_atTop (half_pos hδ)))
    filter_upwards [h2, eventually_gt_atTop 0] with n hn hn0
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [hu, le_div_iff₀ hn0] at hn
    linarith
  have h5 : Tendsto (fun n => (N n : ℝ) ^ 2 / (n : ℝ) ^ 3) atTop (𝓝 0) := by
    have h6 : Tendsto (fun n : ℕ => (B / 2) ^ 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((B / 2) ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h6
    filter_upwards [h3, eventually_gt_atTop 0] with n hn hn0
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn0
    have h7 : (N n : ℝ) / n = u n / 2 := by simp only [hu]; ring
    calc (N n : ℝ) ^ 2 / (n : ℝ) ^ 3 = (N n / n : ℝ) ^ 2 * (n : ℝ)⁻¹ := by field_simp
      _ = (u n / 2) ^ 2 * (n : ℝ)⁻¹ := by rw [h7]
      _ ≤ _ := by
        have := hu0 n
        gcongr
  have h6 := tendsto_mean_div_sub_m hk hadm h4 h5
  have h7 : Tendsto (fun n => m k (u n)) atTop (𝓝 (m k t)) := by
    have h8 := hlim'.sub h6
    rw [sub_zero] at h8
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h8 tendsto_const_nhds ?_
      (Eventually.of_forall fun n => m_le_max hk (hu0 n))
    filter_upwards [hle] with n hn
    linarith
  have h8 : Tendsto u atTop (𝓝 t) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rcases lt_or_ge a 0 with ha0 | ha0
      · exact Eventually.of_forall fun n => ha0.trans_le (hu0 n)
      · filter_upwards [h7.eventually_const_lt
          (m_strictMonoOn hk ⟨ha0, ha.le⟩ ⟨ht0.le, le_rfl⟩ ha)] with n hn
        by_contra hcon
        have hcon := not_lt.1 hcon
        exact absurd hn (not_lt.2 ((m_strictMonoOn hk).monotoneOn ⟨hu0 n, hcon.trans ha.le⟩
          ⟨ha0, ha.le⟩ hcon))
    · filter_upwards [h7.eventually_const_lt
        (m_strictAntiOn hk Set.self_mem_Ici (Set.mem_Ici.2 ha.le) ha)] with n hn
      by_contra hcon
      have hcon := not_lt.1 hcon
      exact absurd hn (not_lt.2 ((m_strictAntiOn hk).antitoneOn (Set.mem_Ici.2 ha.le)
        (Set.mem_Ici.2 (ha.le.trans hcon)) hcon))
  constructor
  · refine (h8.div_const 2).congr fun n => ?_
    simp only [hu]; ring
  · have h9 : Tendsto (fun n => mean n (N n) (fun G => (treeCount k G : ℝ)) / n) atTop
        (𝓝 (m k t)) := by
      have h10 := h6.add h7
      rw [zero_add] at h10
      exact h10.congr fun n => sub_add_cancel _ _
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have h10 := h9.div_const (m k t)
    rw [div_self hmt.ne'] at h10
    refine h10.congr fun n => ?_
    simp only [Pi.div_apply]
    rw [div_div]

/-- **Section 2** (`s2:max:large`). For large values of `k` the maximum is asymptotically
`n / (√(2π) k^{5/2})`. -/
theorem max_coefficient_isEquivalent :
    (fun k : ℕ => (1 - 1 / k : ℝ) ^ (k - 1) * Real.exp (-(k - 1 : ℝ)) * (k : ℝ) ^ (k - 2) /
      k.factorial) ~[atTop] fun k : ℕ => 1 / (√(2 * Real.pi) * (k : ℝ) ^ (5 / 2 : ℝ)) := by
  -- `(1 - 1/k)^{k-1}` tends to `1/e`
  have h1 : Tendsto (fun k : ℕ => (1 - 1 / k : ℝ) ^ (k - 1)) atTop (𝓝 (Real.exp (-1))) := by
    have h2 := Real.tendsto_one_add_div_pow_exp (-1)
    have h3 : Tendsto (fun k : ℕ => (1 - 1 / k : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    have h4 := h2.div h3 one_ne_zero
    rw [div_one] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h5 : (1 - 1 / k : ℝ) ≠ 0 := by
      have : (1 : ℝ) / k ≤ 1 / 2 := by gcongr
      linarith
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Pi.div_apply, show 2 + j - 1 = 1 + j by omega, show 2 + j = 1 + j + 1 by omega,
      show (1 : ℝ) + -1 / ((1 + j + 1 : ℕ) : ℝ) = 1 - 1 / ((1 + j + 1 : ℕ) : ℝ) by ring, pow_succ,
      mul_div_assoc, div_self, mul_one]
    rwa [show 1 + j + 1 = 2 + j by omega]
  -- Stirling's formula
  have h2 := Stirling.factorial_isEquivalent_stirling
  have h3 : (fun k : ℕ => (1 - 1 / k : ℝ) ^ (k - 1) * (Real.exp (-(k - 1 : ℝ)) *
      (k : ℝ) ^ (k - 2))) ~[atTop] fun k : ℕ => Real.exp (-1) * (Real.exp (-(k - 1 : ℝ)) *
        (k : ℝ) ^ (k - 2)) :=
    ((Asymptotics.isEquivalent_const_iff_tendsto (Real.exp_ne_zero _)).2 h1).mul
      Asymptotics.IsEquivalent.refl
  refine ((h3.div h2).congr_left (Eventually.of_forall fun k => ?_)).congr_right ?_
  · simp only [Pi.div_apply]; ring
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h4 : (k : ℝ) ^ (5 / 2 : ℝ) = (k : ℝ) ^ 2 * √k := by
    rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hk0, Real.rpow_natCast,
      Real.sqrt_eq_rpow]
  have h5 : (k : ℝ) ^ k = (k : ℝ) ^ (k - 2) * (k : ℝ) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h6 : √(2 * k * Real.pi) = √(2 * Real.pi) * √k := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have h7 : Real.exp (-1) * Real.exp (-(k - 1 : ℝ)) = 1 / Real.exp 1 ^ k := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul, one_div, ← Real.exp_neg]; congr 1; ring
  simp only [Pi.div_apply]
  rw [h4, h6, div_pow, h5, ← mul_assoc, h7]
  have : 0 < √(2 * Real.pi) := by positivity
  have : 0 < √(k : ℝ) := by positivity
  field_simp

end Erdos1960
