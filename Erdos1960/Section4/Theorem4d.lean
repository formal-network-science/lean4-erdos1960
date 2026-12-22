module

public import Erdos1960.External.Renyi1959Trees.Series
public import Erdos1960.Section4.Theorem4b

/-! # Section 4: Theorems 4c, 4d and 4e

The number of points that belong to isolated trees lies near its mean value. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

variable {c : ℝ} {N : ℕ → ℕ}

/-- An event has a probability that tends to `1` when the opposite event has a probability that
tends to `0`. -/
theorem tendsto_prob_one_of_not (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    {A : ∀ n, SimpleGraph (Fin n) → Prop}
    (h : Tendsto (fun n => prob n (N n) fun G => ¬ A n G) atTop (𝓝 0)) :
    Tendsto (fun n => prob n (N n) (A n)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n => 1 - prob n (N n) fun G => ¬ A n G) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h
  rw [sub_zero] at h1
  refine h1.congr' ((eventually_le_choose_two_of_tendsto hN).mono fun n hn => ?_)
  rw [prob_not hn, sub_sub_cancel]

/-- **Theorem 4c** (`thm:4c`). If `N(n) / n` tends to `c`, `0 < c < 1/2`, and `ω_n` tends
arbitrarily slowly to infinity, then `V_{n,N(n)} ≥ n - ω_n` with probability tending to `1`. -/
theorem theorem4c (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => (n : ℝ) - ω n ≤ treePoints G) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := equation4_18 (b := (c + 1 / 2) / 2) (by linarith)
  refine tendsto_prob_one_of_not hN ?_
  have h1 : Tendsto (fun n => C / ω n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hω
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ h1
  filter_upwards [eventually_le_choose_two_of_tendsto hN, eventually_gt_atTop 0,
    hN.eventually (gt_mem_nhds (by linarith : c < (c + 1 / 2) / 2)),
    hω.eventually_gt_atTop 0] with n hn1 hn2 hn3 hn4
  have h2 : mean n (N n) (fun G => (n : ℝ) - treePoints G) ≤ C := by
    rw [mean_sub, mean_const hn1]
    linarith [hC n (N n) hn2 hn1 hn3.le]
  calc prob n (N n) (fun G => ¬ (n : ℝ) - ω n ≤ treePoints G)
      ≤ prob n (N n) (fun G => ω n ≤ (n : ℝ) - treePoints G) :=
        prob_mono fun G _ hG => by linarith [not_le.1 hG]
    _ ≤ mean n (N n) (fun G => (n : ℝ) - treePoints G) / ω n :=
        prob_le_mean_div (fun G _ => sub_nonneg.2 (by exact_mod_cast treePoints_le G)) hn4
    _ ≤ _ := by gcongr

/-- **Section 4** (`thm:4d:series`). The series `∑ (k^k / k!) (2c e^{-2c})^k` converges for
`c ≠ 1/2`. -/
theorem summable_pow_div_factorial (hc : 0 < c) (hc' : c ≠ 1 / 2) :
    Summable fun k : ℕ => (k : ℝ) ^ k / k.factorial * (2 * c * Real.exp (-2 * c)) ^ k := by
  obtain ⟨ϱ, h0, h1, h⟩ := exists_mul_exp_neg_le (a := 2 * c) (b := 2 * c)
    ((lt_or_gt_of_ne hc').imp (fun h => by linarith) fun h => by linarith)
  have hy := h (2 * c) (by linarith) le_rfl le_rfl
  rw [← two_mul_exp_eq] at hy
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_geometric_of_lt_one h0.le h1)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc (k : ℝ) ^ k / k.factorial * (2 * c * Real.exp (-2 * c)) ^ k
      ≤ Real.exp 1 ^ k * (ϱ * Real.exp (-1)) ^ k := by
        refine mul_le_mul ((pow_self_div_factorial_le hk).trans (div_le_self (by positivity) ?_))
          (pow_le_pow_left₀ (by positivity) hy k) (by positivity) (by positivity)
        rw [Real.one_le_sqrt]; exact hk0
    _ = (Real.exp 1 * Real.exp (-1)) ^ k * ϱ ^ k := by rw [mul_pow, mul_pow]; ring
    _ = ϱ ^ k := by rw [← Real.exp_add]; simp

/-- The function `u e^{-u}` decreases for `u ≥ 1`. -/
theorem mul_exp_neg_le_of_le {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    v * Real.exp (-v) ≤ u * Real.exp (-u) := by
  have h1 : v ≤ u * Real.exp (v - u) := by
    have := Real.add_one_le_exp (v - u)
    nlinarith
  calc v * Real.exp (-v) ≤ u * Real.exp (v - u) * Real.exp (-v) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The sum of the terms `k² M(τ_k)` of the variance is `O(n)`: up to `O(1)` it is
`(n² / 2N) ∑ (k^k / k!) ((2N/n) e^{-2N/n})^k`. -/
theorem sum_sq_mul_mean_treeCount_le {a b : ℝ} (ha : 1 / 2 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n N : ℕ,
    0 < n → N ≤ n.choose 2 → a ≤ (N : ℝ) / n → (N : ℝ) / n ≤ b →
      ∑ k ∈ Icc 1 n, (k : ℝ) ^ 2 * mean n N (fun G => (treeCount k G : ℝ)) ≤ C * n := by
  obtain ⟨D, ϱ, hD, h0, h1, h⟩ := abs_mul_treeMean_sub_le (b := b) ha
  have hs := summable_pow_div_factorial (c := a) (by linarith) ha.ne'
  have hs' : Summable fun k : ℕ => (k : ℝ) ^ 4 * ϱ ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one 4 (by rwa [Real.norm_of_nonneg h0.le])
  set S := ∑' k : ℕ, (k : ℝ) ^ k / k.factorial * (2 * a * Real.exp (-2 * a)) ^ k
  set S' := ∑' k : ℕ, (k : ℝ) ^ 4 * ϱ ^ k
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  have hS' : 0 ≤ S' := tsum_nonneg fun _ => by positivity
  refine ⟨S + D * S', by positivity, fun n N hn hNM haN hNb => ?_⟩
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have haN' := (le_div_iff₀ (by linarith)).1 haN
  have hN0 : (0 : ℝ) < N := by nlinarith
  have hN : 0 < N := by exact_mod_cast hN0
  have hratio : (n : ℝ) ^ 2 / (2 * N) ≤ n := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have ht : 2 * N / n * Real.exp (-(2 * N / n)) ≤ 2 * a * Real.exp (-2 * a) := by
    rw [neg_mul]
    exact mul_exp_neg_le_of_le (by linarith) (by rw [mul_div_assoc]; linarith)
  have hterm : ∀ k ∈ Icc 1 n, (k : ℝ) ^ 2 * mean n N (fun G => (treeCount k G : ℝ)) ≤
      n * ((k : ℝ) ^ k / k.factorial * (2 * a * Real.exp (-2 * a)) ^ k) +
        D * ((k : ℝ) ^ 4 * ϱ ^ k) := by
    intro k hk
    have hk1 := (mem_Icc.1 hk).1
    have h2 := (abs_le.1 (h n N k hk1 hn hNM haN hNb)).2
    have h3 : k * (k * treeMean k n N) ≤
        n * ((k : ℝ) ^ k / k.factorial * (2 * a * Real.exp (-2 * a)) ^ k) := by
      have h4 : (k : ℝ) ^ k = k * (k : ℝ) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk1]
      calc _ = (n : ℝ) ^ 2 / (2 * N) * ((k : ℝ) ^ k / k.factorial *
            (2 * N / n * Real.exp (-(2 * N / n))) ^ k) := by
            rw [mul_treeMean_eq hk1 hn hN, h4]; ring
        _ ≤ _ := by gcongr
    calc (k : ℝ) ^ 2 * mean n N (fun G => (treeCount k G : ℝ))
        = k * (k * treeMean k n N) +
          k * (k * mean n N (fun G => (treeCount k G : ℝ)) - k * treeMean k n N) := by ring
      _ ≤ n * ((k : ℝ) ^ k / k.factorial * (2 * a * Real.exp (-2 * a)) ^ k) +
          k * (D * ((k : ℝ) ^ 3 * ϱ ^ k)) := by gcongr
      _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h5 : ∑ k ∈ Icc 1 n, (k : ℝ) ^ k / k.factorial * (2 * a * Real.exp (-2 * a)) ^ k ≤ S :=
    hs.sum_le_tsum _ fun _ _ => by positivity
  have h6 : ∑ k ∈ Icc 1 n, (k : ℝ) ^ 4 * ϱ ^ k ≤ S' :=
    hs'.sum_le_tsum _ fun _ _ => by positivity
  calc _ ≤ n * S + D * S' := by gcongr
    _ ≤ n * S + D * S' * n :=
        add_le_add_right (le_mul_of_one_le_right (by positivity) hn0) _
    _ = _ := by ring

/-- The mean number of the pairs of different isolated trees of the orders `j` and `k` with
`n < j k` is exponentially small. -/
theorem mul_pairMean_le {n N j k : ℕ} {C ϱ σ : ℝ} (hC : 0 ≤ C) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hσ : σ ^ 2 = ϱ) (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : (n : ℝ) < j * k)
    (h : ∀ i, 1 ≤ i → mean n N (fun G => (treeCount i G : ℝ)) ≤ C * n * ϱ ^ i) :
    (j : ℝ) * k * pairMean n N j k ≤ C * (((j : ℝ) ^ 3 * σ ^ j) * ((k : ℝ) ^ 3 * σ ^ k)) := by
  have h1 : ∀ i, j + k ≤ 2 * i → ϱ ^ i ≤ σ ^ (j + k) := fun i hi => by
    rw [← hσ, ← pow_mul]
    exact pow_le_pow_of_le_one hσ0.le hσ1.le hi
  -- one of the two orders is at least their mean
  have h2 : pairMean n N j k ≤ n * (C * n * σ ^ (j + k)) := by
    rcases le_total k j with hkj | hkj
    · refine (pairMean_le hk n N j).trans ?_
      gcongr
      exact (h j hj).trans (by gcongr; exact h1 j (by omega))
    · rw [pairMean_comm]
      refine (pairMean_le hj n N k).trans ?_
      gcongr
      exact (h k hk).trans (by gcongr; exact h1 k (by omega))
  calc (j : ℝ) * k * pairMean n N j k ≤ j * k * (n * (C * n * σ ^ (j + k))) := by gcongr
    _ ≤ j * k * ((j * k) * (C * (j * k) * σ ^ (j + k))) := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- The bound `D²(V_{n,N}) = O(n)`, uniformly for `N / n` in an interval above `1/2`. -/
theorem variance_treePoints_le {a b : ℝ} (ha : 1 / 2 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n N : ℕ,
    0 < n → N ≤ n.choose 2 → a ≤ (N : ℝ) / n → (N : ℝ) / n ≤ b →
      variance n N (fun G => (treePoints G : ℝ)) ≤ C * n := by
  obtain ⟨A, hA, h⟩ := sum_sq_mul_mean_treeCount_le (b := b) ha
  obtain ⟨C, ϱ, hC, h0, h1, h'⟩ := mean_treeCount_le_pow (a := a) (b := b) (Or.inr ha)
  obtain ⟨D, hD, h''⟩ := abs_pairMean_sub_le (a := a) (by linarith) b
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = √ϱ := ⟨_, rfl⟩
  have hσ0 : 0 < σ := hσ ▸ Real.sqrt_pos.2 h0
  have hσ1 : σ < 1 := by rw [hσ, Real.sqrt_lt' one_pos]; simpa using h1
  have hσ2 : σ ^ 2 = ϱ := by rw [hσ, Real.sq_sqrt h0.le]
  have hs := summable_cube_mul_pow hσ0 hσ1
  set B := ∑' k : ℕ, (k : ℝ) ^ 3 * σ ^ k
  have hB : 0 ≤ B := tsum_nonneg fun _ => by positivity
  refine ⟨A + (D * A ^ 2 + C * B ^ 2), by positivity, fun n N hn hNM haN hNb => ?_⟩
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have haN' := (le_div_iff₀ (by linarith)).1 haN
  have hNb' := (div_le_iff₀ (by linarith)).1 hNb
  have h2 := h n N hn hNM haN hNb
  set M : ℕ → ℝ := fun k => mean n N fun G => (treeCount k G : ℝ) with hM
  have hM0 : ∀ k, 0 ≤ M k := fun k => mean_nonneg fun _ _ => Nat.cast_nonneg _
  have hMϱ : ∀ k, 1 ≤ k → M k ≤ C * n * ϱ ^ k := fun k hk => by
    refine (h' n N k hk hNM haN' hNb').trans ?_
    gcongr
    exact div_le_self (by linarith) (Real.one_le_rpow (by exact_mod_cast hk) (by norm_num))
  have hV : variance n N (fun G => (treePoints G : ℝ)) =
      variance n N (fun G => ∑ k ∈ Icc 1 n, (k : ℝ) * treeCount k G) := by
    congr 1
    funext G
    rw [equation4_8]; push_cast; rfl
  rw [hV, variance_sum_treeCount hNM]
  -- the pairs of orders with `j k ≤ n`, and the others
  have hpair : ∀ j ∈ Icc 1 n, ∀ k ∈ Icc 1 n, (j : ℝ) * k * (pairMean n N j k - M j * M k) ≤
      D / n * (((j : ℝ) ^ 2 * M j) * ((k : ℝ) ^ 2 * M k)) +
        C * (((j : ℝ) ^ 3 * σ ^ j) * ((k : ℝ) ^ 3 * σ ^ k)) := by
    intro j hj k hk
    have hj1 := (mem_Icc.1 hj).1
    have hk1 := (mem_Icc.1 hk).1
    have hMj := hM0 j
    have hMk := hM0 k
    have h3 : 0 ≤ D / n * (((j : ℝ) ^ 2 * M j) * ((k : ℝ) ^ 2 * M k)) := by positivity
    have h4 : 0 ≤ C * (((j : ℝ) ^ 3 * σ ^ j) * ((k : ℝ) ^ 3 * σ ^ k)) := by positivity
    rcases le_or_gt ((j : ℝ) * k) n with hjk | hjk
    · have h5 := (le_abs_self _).trans (h'' n N j k hj1 hk1 hNM haN' hNb' hjk)
      calc (j : ℝ) * k * (pairMean n N j k - M j * M k)
          ≤ j * k * (D * ((j : ℝ) * k / n) * (M j * M k)) := by gcongr
        _ = D / n * (((j : ℝ) ^ 2 * M j) * ((k : ℝ) ^ 2 * M k)) := by ring
        _ ≤ _ := le_add_of_nonneg_right h4
    · have h5 := mul_pairMean_le hC.le hσ0 hσ1 hσ2 hj1 hk1 hjk hMϱ
      have h6 : 0 ≤ (j : ℝ) * k * (M j * M k) := by positivity
      rw [mul_sub]; linarith
  have hsum : ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 n, (j : ℝ) * k * (pairMean n N j k - M j * M k) ≤
      D / n * (∑ k ∈ Icc 1 n, (k : ℝ) ^ 2 * M k) ^ 2 +
        C * (∑ k ∈ Icc 1 n, (k : ℝ) ^ 3 * σ ^ k) ^ 2 := by
    refine (sum_le_sum fun j hj => sum_le_sum (hpair j hj)).trans_eq ?_
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sq (∑ k ∈ Icc 1 n, _)]
  have h7 : ∑ k ∈ Icc 1 n, (k : ℝ) ^ 3 * σ ^ k ≤ B := hs.sum_le_tsum _ fun _ _ => by positivity
  have h8 : 0 ≤ ∑ k ∈ Icc 1 n, (k : ℝ) ^ 2 * M k :=
    sum_nonneg fun k _ => mul_nonneg (by positivity) (hM0 k)
  have h9 : 0 ≤ ∑ k ∈ Icc 1 n, (k : ℝ) ^ 3 * σ ^ k := sum_nonneg fun k _ => by positivity
  calc _ ≤ A * n + (D / n * (A * n) ^ 2 + C * B ^ 2) := by
        refine add_le_add h2 (hsum.trans ?_)
        gcongr
    _ = A * n + (D * A ^ 2 * n + C * B ^ 2) := by field_simp
    _ ≤ A * n + (D * A ^ 2 * n + C * B ^ 2 * n) :=
        add_le_add_right (add_le_add_right (le_mul_of_one_le_right (by positivity) hn0) _) _
    _ = _ := by ring

/-- **Section 4** (`thm:4d:variance`). `D²(V_{n,N(n)}) = O(n)` when `N(n) / n` tends to
`c > 1/2`.

Departure from the paper: the paper derives this bound from the convergence of the series
`∑ (k^k / k!) (2c e^{-2c})^k` alone, which bounds the part `∑ k² M(τ_k)` of the variance. The
covariances of `τ_j` and `τ_k` are bounded here as well: they are `O(jk / n) M(τ_j) M(τ_k)` for
`jk ≤ n`, and exponentially small for `jk > n`. -/
theorem variance_treePoints_isBigO (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (fun n => variance n (N n) fun G => (treePoints G : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := variance_treePoints_le (a := (c + 1 / 2) / 2) (b := c + 1) (by linarith)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_le_choose_two_of_tendsto hN, eventually_gt_atTop 0,
    hN.eventually (lt_mem_nhds (by linarith : (c + 1 / 2) / 2 < c)),
    hN.eventually (gt_mem_nhds (lt_add_one c))] with n hn1 hn2 hn3 hn4
  rw [Real.norm_of_nonneg (variance_nonneg _), Real.norm_natCast]
  exact hC n (N n) hn2 hn1 hn3.le hn4.le

/-- **Theorem 4d** (`thm:4d`). If `N(n) / n` tends to `c > 1/2`, and `ω_n` tends arbitrarily slowly
to infinity, then the probability of `|V_{n,N(n)} - (n² / 2N(n)) x(N(n)/n)| > √n ω_n` tends to `0`.
-/
theorem theorem4d (hc : 1 / 2 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G =>
      √n * ω n < |(treePoints G : ℝ) - (n : ℝ) ^ 2 / (2 * N n) * x (N n / n)|) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := equation4_16 (a := (c + 1 / 2) / 2) (b := c + 1) (by linarith)
  obtain ⟨D, hD⟩ := (variance_treePoints_isBigO hc hN).bound
  have h1 : Tendsto (fun n => 4 * D * (1 / ω n) ^ 2) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hω).pow 2
    simpa using this.const_mul (4 * D)
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ h1
  filter_upwards [eventually_le_choose_two_of_tendsto hN, eventually_gt_atTop 0, hD,
    hN.eventually (lt_mem_nhds (by linarith : (c + 1 / 2) / 2 < c)),
    hN.eventually (gt_mem_nhds (lt_add_one c)), hω.eventually_gt_atTop 0,
    hω.eventually_ge_atTop (2 * C)] with n hn1 hn2 hn3 hn4 hn5 hn6 hn7
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn2
  have hs : 1 ≤ √(n : ℝ) := by rw [Real.one_le_sqrt]; exact hn0
  have h2 := hC n (N n) hn2 hn1 hn4.le hn5.le
  rw [Real.norm_of_nonneg (variance_nonneg _), Real.norm_natCast] at hn3
  -- half of the distance is left for the distance from the mean value
  have h3 : C ≤ √n * ω n / 2 := by nlinarith
  have h4 : 0 < √n * ω n / 2 := by positivity
  calc prob n (N n) (fun G =>
        √n * ω n < |(treePoints G : ℝ) - (n : ℝ) ^ 2 / (2 * N n) * x (N n / n)|)
      ≤ prob n (N n) (fun G => √n * ω n / 2 ≤
          |(treePoints G : ℝ) - mean n (N n) fun G => (treePoints G : ℝ)|) := by
        refine prob_mono fun G _ hG => ?_
        have h5 := abs_sub_le (treePoints G : ℝ) (mean n (N n) fun G => (treePoints G : ℝ))
          ((n : ℝ) ^ 2 / (2 * N n) * x (N n / n))
        linarith
    _ ≤ variance n (N n) (fun G => (treePoints G : ℝ)) / (√n * ω n / 2) ^ 2 :=
        prob_abs_sub_mean_le _ h4
    _ ≤ D * n / (√n * ω n / 2) ^ 2 := by gcongr
    _ = _ := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
        field_simp
        ring

/-- **(4.22)** (`eq:4.22`). For `c > 1/2` and any `ε > 0`, the fraction of the points that belong to
isolated trees differs from `x(c) / 2c` by less than `ε`, with probability tending to `1`. -/
theorem equation4_22 (hc : 1 / 2 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => prob n (N n) fun G => |(treePoints G : ℝ) / n - x c / (2 * c)| < ε) atTop
      (𝓝 1) := by
  have hω : Tendsto (fun n : ℕ => ε / 2 * √(n : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  refine tendsto_prob_one_of_not hN ?_
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ (theorem4d hc hN hω)
  have h1 := tendsto_x_ratio (by linarith) hN
  rw [one_div_mul_eq_div] at h1
  filter_upwards [(Metric.tendsto_nhds.1 h1) (ε / 2) (by positivity), eventually_gt_atTop 0]
    with n hn1 hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn2
  refine prob_mono fun G _ hG => ?_
  rw [Real.dist_eq] at hn1
  have h2 := abs_sub_le ((treePoints G : ℝ) / n) (1 / (2 * ((N n : ℝ) / n)) * x (N n / n))
    (x c / (2 * c))
  have h3 : ε / 2 < |(treePoints G : ℝ) / n - 1 / (2 * ((N n : ℝ) / n)) * x (N n / n)| := by
    linarith [not_lt.1 hG]
  have h4 : (treePoints G : ℝ) - (n : ℝ) ^ 2 / (2 * N n) * x (N n / n) =
      n * ((treePoints G : ℝ) / n - 1 / (2 * ((N n : ℝ) / n)) * x (N n / n)) := by
    field_simp
  rw [h4, abs_mul, Nat.abs_cast]
  calc √(n : ℝ) * (ε / 2 * √n) = n * (ε / 2) := by
        rw [mul_left_comm, Real.mul_self_sqrt hn0.le]; ring
    _ < _ := by gcongr

/-! ### The case `N ~ n/2` -/

/-- `V_{n,N}(r) = ∑_{k ≥ r} k τ_k`. -/
theorem treePointsFrom_eq (r : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    treePointsFrom r G = ∑ k ∈ Icc r n, k * treeCount k G := by
  classical
  have h1 := sum_ncard_supp G fun C => r ≤ C.supp.ncard ∧ (G.induce C.supp).IsTree
  rw [treePointsFrom, ← h1, ← sum_fiberwise_of_maps_to (g := fun C : G.ConnectedComponent =>
    C.supp.ncard) (t := Icc r n) fun C hC => mem_Icc.2 ⟨(mem_filter.1 hC).2.1,
      (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp [Set.ncard_univ])⟩]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_congr rfl fun C hC => (mem_filter.1 hC).2, sum_const, smul_eq_mul, mul_comm, treeCount,
    ← Set.ncard_coe_finset]
  congr 2
  ext C
  simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1 ▸ (mem_Icc.1 hk).1, h.2⟩, h.1⟩⟩

/-- A random variable with a mean distance from `a` that tends to `0` lies near `a` with
probability tending to `1`. -/
theorem tendsto_prob_of_tendsto_mean_abs (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    {X : ∀ n, SimpleGraph (Fin n) → ℝ} {a : ℝ}
    (h : Tendsto (fun n => mean n (N n) fun G => |X n G - a|) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => prob n (N n) fun G => |X n G - a| < δ) atTop (𝓝 1) := by
  refine tendsto_prob_one_of_not hN ?_
  have h1 := h.div_const δ
  rw [zero_div] at h1
  refine squeeze_zero (fun n => prob_nonneg _) (fun n => ?_) h1
  simp only [not_lt]
  exact prob_le_mean_div (fun G _ => abs_nonneg _) hδ

/-- The variance of `τ_k` is `O(n)`, for a given order `k`. -/
theorem variance_treeCount_le {a : ℝ} (ha : 0 < a) (b : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n N : ℕ, N ≤ n.choose 2 → a * n ≤ N → (N : ℝ) ≤ b * n →
      (k : ℝ) * k ≤ n → variance n N (fun G => (treeCount k G : ℝ)) ≤ C * n := by
  obtain ⟨C, hC, h⟩ := abs_pairMean_sub_le ha b
  refine ⟨1 + C * k ^ 2, by positivity, fun n N hNM haN hNb hkn => ?_⟩
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by nlinarith
  have h1 := variance_sum_treeCount hNM {k} fun _ => 1
  simp only [sum_singleton, one_pow, one_mul] at h1
  have h2 := mean_treeCount_le_points hk n N
  have h3 : 0 ≤ mean n N (fun G => (treeCount k G : ℝ)) := mean_nonneg fun _ _ => Nat.cast_nonneg _
  have h4 := (le_abs_self _).trans (h n N k k hk hk hNM haN hNb hkn)
  rw [h1]
  calc _ ≤ (n : ℝ) + C * ((k : ℝ) * k / n) * (n * n) := by
        refine add_le_add h2 (h4.trans ?_)
        gcongr
    _ = _ := by field_simp

/-- If `N(n) ~ n/2`, the mean distance of `τ_k / n` from `k^{k-2} e^{-k} / k!` tends to `0`. -/
theorem tendsto_mean_abs_treeCount (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2)))
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n => mean n (N n) fun G => |(treeCount k G : ℝ) / n -
      (k : ℝ) ^ (k - 2) / k.factorial * Real.exp (-(k : ℝ))|) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := variance_treeCount_le (a := 1 / 4) (by norm_num) 1 hk
  set l : ℝ := (k : ℝ) ^ (k - 2) / k.factorial * Real.exp (-(k : ℝ))
  -- the mean value of `τ_k / n`
  have h1 : Tendsto (fun n : ℕ => |1 / (n : ℝ) * (mean n (N n) fun G => (treeCount k G : ℝ)) - l|)
      atTop (𝓝 0) := by
    have h2 := equation4_10 hk (by norm_num) hN
    have h3 : 1 / (2 * (1 / 2 : ℝ)) * ((k : ℝ) ^ (k - 2) / k.factorial *
        (2 * (1 / 2 : ℝ) * Real.exp (-2 * (1 / 2 : ℝ))) ^ k) = l := by
      rw [show (2 * (1 / 2 : ℝ)) = 1 by norm_num, show (-2 * (1 / 2 : ℝ)) = -1 by norm_num,
        div_one, one_mul, one_mul, ← Real.exp_natCast_mul, mul_neg_one]
    rw [h3] at h2
    simpa using (h2.sub_const l).abs
  have h2 : Tendsto (fun n : ℕ => (1 + C) / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h3 := h2.add h1
  rw [add_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun n => mean_nonneg fun _ _ => abs_nonneg _) ?_ h3
  filter_upwards [eventually_le_choose_two_of_tendsto hN, eventually_gt_atTop 0,
    hN.eventually (lt_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)),
    hN.eventually (gt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    eventually_ge_atTop (k * k)] with n hn1 hn2 hn3 hn4 hn5
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn2
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hss : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn0.le
  have hvar := h n (N n) hn1 ((lt_div_iff₀ hn0).1 hn3).le ((div_lt_iff₀ hn0).1 hn4).le
    (by exact_mod_cast hn5)
  set μ := mean n (N n) fun G => (treeCount k G : ℝ)
  -- the distance from the mean value, by the inequality `|y| ≤ √n + y² / √n`
  have h4 : ∀ y : ℝ, |y| / n ≤ 1 / √n + 1 / (n * √n) * y ^ 2 := by
    intro y
    have h5 : |y| ≤ √n + y ^ 2 / √n := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hs, ← sq_abs y]
      nlinarith [sq_nonneg (|y| - √n)]
    calc |y| / n ≤ (√n + y ^ 2 / √n) / n := by gcongr
      _ = _ := by
        rw [add_div]
        congr 1
        · nth_rewrite 2 [← hss]; field_simp
        · field_simp
  calc mean n (N n) (fun G => |(treeCount k G : ℝ) / n - l|)
      ≤ mean n (N n) (fun G => (1 / √n + 1 / (n * √n) * ((treeCount k G : ℝ) - μ) ^ 2) +
          |1 / (n : ℝ) * μ - l|) := by
        refine mean_mono fun G _ => ?_
        refine (abs_sub_le _ (1 / (n : ℝ) * μ) _).trans (add_le_add_left ?_ _)
        refine le_trans (le_of_eq ?_) (h4 _)
        rw [one_div_mul_eq_div, ← sub_div, abs_div, Nat.abs_cast]
    _ = 1 / √n + 1 / (n * √n) * variance n (N n) (fun G => (treeCount k G : ℝ)) +
          |1 / (n : ℝ) * μ - l| := by
        rw [mean_add, mean_add, mean_const hn1, mean_const hn1, mean_const_mul]; rfl
    _ ≤ 1 / √n + 1 / (n * √n) * (C * n) + |1 / (n : ℝ) * μ - l| := by gcongr
    _ = _ := by
        congr 1
        field_simp

/-- The sum of the series `∑ k^{k-1} e^{-k} / k!` is `x(1/2) = 1`. -/
theorem hasSum_critical : HasSum (fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ (i + 1 - 1) /
    (i + 1).factorial * Real.exp (-((i + 1 : ℕ) : ℝ))) 1 := by
  have h := hasSum_x (c := 1 / 2) (by norm_num)
  rw [x_eq_two_mul (by norm_num) le_rfl, show (2 * (1 / 2 : ℝ)) = 1 by norm_num,
    show (-2 * (1 / 2 : ℝ)) = -1 by norm_num, one_mul] at h
  refine h.congr_fun fun i => ?_
  rw [← Real.exp_natCast_mul, mul_neg_one, Nat.add_sub_cancel]

/-- If `N(n) ~ n/2`, the mean fraction of the points that do not belong to isolated trees tends to
`0`. -/
theorem tendsto_mean_abs_treePoints
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => mean n (N n) fun G => |(treePoints G : ℝ) / n - 1|) atTop (𝓝 0) := by
  have h := theorem4b (by norm_num) hN
  rw [ite_eq_left le_rfl] at h
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_self] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_le_choose_two_of_tendsto hN] with n hn1
  rw [div_eq_inv_mul, ← mean_const_mul]
  nth_rewrite 1 [← mean_const (n := n) hn1 1]
  rw [← mean_sub]
  refine mean_congr fun G _ => ?_
  have h2 : (treePoints G : ℝ) / n ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast treePoints_le G) (Nat.cast_nonneg n)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2), div_eq_inv_mul]

/-- **Theorem 4e** (`thm:4e:points`), (4.23). If `N(n) ~ n/2`, then for any `δ > 0` the quotient
`V_{n,N(n)}(r) / n` differs from `∑_{k ≥ r} k^{k-1} e^{-k} / k!` by less than `δ`, with probability
tending to `1`. -/
theorem theorem4e_points (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) {r : ℕ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => prob n (N n) fun G => |(treePointsFrom r G : ℝ) / n -
      ∑' k : ℕ, ((k + r : ℕ) : ℝ) ^ (k + r - 1) / (k + r).factorial *
        Real.exp (-((k + r : ℕ) : ℝ))| < δ) atTop (𝓝 1) := by
  refine tendsto_prob_of_tendsto_mean_abs hN ?_ hδ
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun k : ℕ => (k : ℝ) ^ (k - 1) / k.factorial *
    Real.exp (-(k : ℝ)) := ⟨_, rfl⟩
  have hsum : HasSum (fun i => g (i + 1)) 1 := by rw [hg]; exact hasSum_critical
  -- the points of the trees of order less than `r`
  have hL : ∑' k : ℕ, ((k + (q + 1) : ℕ) : ℝ) ^ (k + (q + 1) - 1) / (k + (q + 1)).factorial *
      Real.exp (-((k + (q + 1) : ℕ) : ℝ)) = 1 - ∑ k ∈ Icc 1 q, g k := by
    have h1 := hsum.summable.sum_add_tsum_nat_add q
    rw [hsum.tsum_eq] at h1
    rw [sum_Icc_one_eq, ← h1, add_sub_cancel_left, hg]
    rfl
  rw [hL]
  have h1 : Tendsto (fun n => (mean n (N n) fun G => |(treePoints G : ℝ) / n - 1|) +
      ∑ k ∈ Icc 1 q, (k : ℝ) * mean n (N n) fun G => |(treeCount k G : ℝ) / n -
        (k : ℝ) ^ (k - 2) / k.factorial * Real.exp (-(k : ℝ))|) atTop (𝓝 0) := by
    have h2 := (tendsto_mean_abs_treePoints hN).add (tendsto_finsetSum (Icc 1 q) fun k hk =>
      (tendsto_mean_abs_treeCount hN (mem_Icc.1 hk).1).const_mul (k : ℝ))
    simpa using h2
  refine squeeze_zero' (Eventually.of_forall fun n => mean_nonneg fun _ _ => abs_nonneg _) ?_ h1
  filter_upwards [eventually_ge_atTop q] with n hn
  simp only [← mean_const_mul]
  rw [← mean_sum, ← mean_add]
  refine mean_mono fun G _ => ?_
  have h3 : (treePoints G : ℝ) = ∑ k ∈ Icc 1 q, (k : ℝ) * treeCount k G +
      treePointsFrom (q + 1) G := by
    have h4 := sum_Ico_consecutive (fun k => (k : ℝ) * treeCount k G) (m := 1) (n := q + 1)
      (k := n + 1) (by omega) (by omega)
    simp only [Finset.Ico_add_one_right_eq_Icc] at h4
    rw [equation4_8, treePointsFrom_eq]
    push_cast
    exact h4.symm
  have h4 : ∀ k ∈ Icc 1 q, g k =
      k * ((k : ℝ) ^ (k - 2) / k.factorial * Real.exp (-(k : ℝ))) := by
    intro k hk
    have hk1 := (mem_Icc.1 hk).1
    rw [hg]
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      simp
    · simp only
      rw [show k - 1 = k - 2 + 1 by omega, pow_succ]; ring
  have h5 : (treePointsFrom (q + 1) G : ℝ) / n - (1 - ∑ k ∈ Icc 1 q, g k) =
      ((treePoints G : ℝ) / n - 1) - ∑ k ∈ Icc 1 q, (k : ℝ) * ((treeCount k G : ℝ) / n -
        (k : ℝ) ^ (k - 2) / k.factorial * Real.exp (-(k : ℝ))) := by
    rw [h3, sum_congr rfl h4]
    simp only [mul_sub, sum_sub_distrib, add_div, sum_div, mul_div_assoc]
    ring
  rw [h5]
  refine (abs_sub _ _).trans (add_le_add_right ((abs_sum_le_sum_abs _ _).trans_eq ?_) _)
  exact sum_congr rfl fun k _ => by rw [abs_mul, Nat.abs_cast]

/-- **Theorem 4e** (`thm:4e:trees`), (4.24). If `N(n) ~ n/2`, then for any `δ > 0` the quotient
`τ_{n,N(n)}(r) / n` differs from `∑_{k ≥ r} k^{k-2} e^{-k} / k!` by less than `δ`, with probability
tending to `1`. -/
theorem theorem4e_trees (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) {r : ℕ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => prob n (N n) fun G => |(treeCountFrom r G : ℝ) / n -
      ∑' k : ℕ, ((k + r : ℕ) : ℝ) ^ (k + r - 2) / (k + r).factorial *
        Real.exp (-((k + r : ℕ) : ℝ))| < δ) atTop (𝓝 1) := by
  refine tendsto_prob_of_tendsto_mean_abs hN ?_ hδ
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun k : ℕ => (k : ℝ) ^ (k - 2) / k.factorial *
    Real.exp (-(k : ℝ)) := ⟨_, rfl⟩
  have hg0 : ∀ k, 0 ≤ g k := fun k => by rw [hg]; positivity
  have hsum : Summable g := by
    refine (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le (fun k => hg0 _) (fun k => ?_)
      hasSum_critical.summable)
    rw [hg]
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    gcongr ?_ / _ * _
    exact pow_le_pow_right₀ this (by omega)
  have hL : ∑' k : ℕ, ((k + r : ℕ) : ℝ) ^ (k + r - 2) / (k + r).factorial *
      Real.exp (-((k + r : ℕ) : ℝ)) = ∑' k, g (k + r) := by rw [hg]
  rw [hL]
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- the trees of order at least `K` are few
  obtain ⟨K, hK1, hK2, hK3⟩ : ∃ K : ℕ, r ≤ K ∧ 1 / (K : ℝ) < ε / 4 ∧ ∑' k, g (k + K) < ε / 4 :=
    ((eventually_ge_atTop r).and ((tendsto_one_div_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (by positivity : 0 < ε / 4))).and ((tendsto_sum_nat_add g).eventually
        (gt_mem_nhds (by positivity : 0 < ε / 4))))).exists
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hr.trans hK1
  have hS : ∑' k, g (k + r) = ∑ k ∈ Ico r K, g k + ∑' k, g (k + K) := by
    have h1 := ((summable_nat_add_iff r).2 hsum).sum_add_tsum_nat_add (K - r)
    rw [← h1, sum_Ico_eq_sum_range]
    congr 1
    · exact sum_congr rfl fun i _ => by rw [add_comm]
    · exact tsum_congr fun i => by rw [add_assoc, Nat.sub_add_cancel hK1]
  have h1 : Tendsto (fun n => ∑ k ∈ Ico r K, mean n (N n) fun G =>
      |(treeCount k G : ℝ) / n - g k|) atTop (𝓝 0) := by
    have h2 := tendsto_finsetSum (Ico r K) fun k hk =>
      tendsto_mean_abs_treeCount hN (hr.trans (mem_Ico.1 hk).1)
    rw [hg]
    simpa using h2
  filter_upwards [eventually_le_choose_two_of_tendsto hN, eventually_ge_atTop K,
    eventually_gt_atTop 0, h1.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))]
    with n hn1 hn2 hn3 hn4
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mean_nonneg fun _ _ => abs_nonneg _)]
  have h2 : (mean n (N n) fun G => |(treeCountFrom r G : ℝ) / n - ∑' k, g (k + r)|) ≤
      ∑ k ∈ Ico r K, (mean n (N n) fun G => |(treeCount k G : ℝ) / n - g k|) +
        (1 / K + ∑' k, g (k + K)) := by
    rw [← mean_sum, ← mean_const hn1 (1 / (K : ℝ) + ∑' k, g (k + K)), ← mean_add]
    refine mean_mono fun G _ => ?_
    have h3 : (treeCountFrom r G : ℝ) = ∑ k ∈ Ico r K, (treeCount k G : ℝ) +
        ∑ k ∈ Icc K n, (treeCount k G : ℝ) := by
      have h4 := sum_Ico_consecutive (fun k => (treeCount k G : ℝ)) hK1 (k := n + 1) (by omega)
      simp only [Finset.Ico_add_one_right_eq_Icc] at h4
      rw [treeCountFrom_eq, max_eq_left hr]
      push_cast
      exact h4.symm
    have h4 : (∑ k ∈ Icc K n, (treeCount k G : ℝ)) / n ≤ 1 / K := by
      rw [div_le_div_iff₀ hn0 hK0, one_mul, sum_mul]
      have h5 : ∑ k ∈ Icc K n, k * treeCount k G ≤ n := by
        refine le_trans ?_ (treePoints_le G)
        rw [equation4_8]
        exact sum_le_sum_of_subset (Icc_subset_Icc_left (hr.trans hK1))
      calc ∑ k ∈ Icc K n, (treeCount k G : ℝ) * K ≤ ∑ k ∈ Icc K n, (k : ℝ) * treeCount k G := by
            refine sum_le_sum fun k hk => ?_
            rw [mul_comm]
            gcongr
            exact (mem_Icc.1 hk).1
        _ ≤ n := by exact_mod_cast h5
    have h5 : 0 ≤ (∑ k ∈ Icc K n, (treeCount k G : ℝ)) / n := by positivity
    have h6 : 0 ≤ ∑' k, g (k + K) := tsum_nonneg fun k => hg0 _
    have h7 : (treeCountFrom r G : ℝ) / n - ∑' k, g (k + r) =
        ∑ k ∈ Ico r K, ((treeCount k G : ℝ) / n - g k) +
          ((∑ k ∈ Icc K n, (treeCount k G : ℝ)) / n - ∑' k, g (k + K)) := by
      rw [h3, hS, sum_sub_distrib, add_div, sum_div]; ring
    rw [h7]
    refine (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) ?_)
    exact abs_le.2 ⟨by linarith [show (0 : ℝ) ≤ 1 / K by positivity], by linarith⟩
  linarith

end Erdos1960
