module

public import GraphEnumeration.TreeFunction.Basic
public import Erdos1960.Section2.Bounds
public import Erdos1960.Section4.Series

/-! # Section 4: Theorem 4b

The mean number of points that belong to isolated trees, when `N ~ cn`: almost all points for
`c ≤ 1/2`, and the fraction `x(c) / 2c` for `c > 1/2`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

variable {c : ℝ} {N : ℕ → ℕ}

theorem two_mul_exp_eq (c : ℝ) : 2 * c * Real.exp (-2 * c) = 2 * c * Real.exp (-(2 * c)) := by
  rw [neg_mul]

theorem two_mul_exp_nonneg (hc : 0 ≤ c) : 0 ≤ 2 * c * Real.exp (-2 * c) := by positivity

theorem two_mul_exp_le (c : ℝ) : 2 * c * Real.exp (-2 * c) ≤ Real.exp (-1) := by
  rw [two_mul_exp_eq]; exact Real.mul_exp_neg_le_exp_neg_one _

/-- **(4.5)** (`eq:4.5`). The series of `x(c)` converges. -/
theorem hasSum_x (hc : 0 ≤ c) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ k / (k + 1).factorial *
      (2 * c * Real.exp (-2 * c)) ^ (k + 1)) (x c) := by
  have h := treeSeries_summable (two_mul_exp_nonneg hc) (two_mul_exp_le c)
  exact h.hasSum

/-- **(4.4)** (`eq:4.4`). For `c ≠ 1/2`, `x(c)` is the only root satisfying `0 < x < 1` of the
equation `x e^{-x} = 2c e^{-2c}`. -/
theorem x_eq_root (hc : 0 < c) (hc' : c ≠ 1 / 2) :
    (0 < x c ∧ x c < 1 ∧ x c * Real.exp (-x c) = 2 * c * Real.exp (-2 * c)) ∧
      ∀ y : ℝ, 0 < y → y < 1 → y * Real.exp (-y) = 2 * c * Real.exp (-2 * c) → y = x c := by
  have h0 := two_mul_exp_nonneg hc.le
  obtain ⟨u, hu, h⟩ := Real.bijOn_mul_exp_neg.surjOn (Set.mem_Icc.2 ⟨h0, two_mul_exp_le c⟩)
  simp only at h
  have hxu : x c = u := by
    have := (hasSum_x hc.le).unique (h ▸ Real.hasSum_treeFunction hu.1 hu.2)
    exact this
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    have : 0 < 2 * c * Real.exp (-2 * c) := by positivity
    linarith
  have hu1 : u ≠ 1 := by
    rintro rfl
    have := mul_exp_neg_lt (u := 2 * c) (by intro h; exact hc' (by linarith))
    rw [two_mul_exp_eq, one_mul] at h
    linarith
  rw [hxu]
  refine ⟨⟨lt_of_le_of_ne hu.1 hu0.symm, lt_of_le_of_ne hu.2 hu1, h⟩, fun y hy0 hy1 hy => ?_⟩
  exact Real.bijOn_mul_exp_neg.injOn ⟨hy0.le, hy1.le⟩ hu (hy.trans h.symm)

/-- **Section 4** (`eq:4.12:below`). `x(c) = 2c` for `0 ≤ c ≤ 1/2`. -/
theorem x_eq_two_mul (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) : x c = 2 * c := by
  have h := Real.hasSum_treeFunction (x := 2 * c) (by linarith) (by linarith)
  rw [← two_mul_exp_eq] at h
  exact (hasSum_x hc).unique h

/-- **(4.8)** (`eq:4.8`). `V_{n,N} = ∑ k τ_k`. -/
theorem equation4_8 {n : ℕ} (G : SimpleGraph (Fin n)) :
    treePoints G = ∑ k ∈ Icc 1 n, k * treeCount k G := by
  classical
  have h1 := sum_ncard_supp G fun C => (G.induce C.supp).IsTree
  rw [treePoints, ← h1, ← sum_fiberwise_of_maps_to (g := fun C : G.ConnectedComponent =>
    C.supp.ncard) (t := Icc 1 n) fun C _ => mem_Icc.2 ⟨(Set.ncard_pos).2 C.nonempty_supp,
      (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp [Set.ncard_univ])⟩]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl fun C hC => (mem_filter.1 hC).2, sum_const, smul_eq_mul, mul_comm, treeCount,
    ← Set.ncard_coe_finset]
  congr 2
  ext C
  simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
  exact and_comm

/-- **(4.9)** (`eq:4.9`). `M(V_{n,N}) = ∑ k M(τ_k)`. -/
theorem equation4_9 (n N : ℕ) : mean n N (fun G => (treePoints G : ℝ)) =
    ∑ k ∈ Icc 1 n, k * mean n N fun G => (treeCount k G : ℝ) := by
  rw [mean_congr (Y := fun G => ∑ k ∈ Icc 1 n, (k : ℝ) * treeCount k G) fun G _ => by
    rw [equation4_8]; push_cast; rfl, mean_sum]
  exact sum_congr rfl fun k _ => mean_const_mul _ _

/-- `V_{n,N} ≤ n`. -/
theorem treePoints_le {n : ℕ} (G : SimpleGraph (Fin n)) : treePoints G ≤ n :=
  (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp [Set.ncard_univ])

theorem mean_treePoints_nonneg (n N : ℕ) : 0 ≤ mean n N fun G => (treePoints G : ℝ) :=
  mean_nonneg fun _ _ => Nat.cast_nonneg _

theorem mean_treePoints_le (n N : ℕ) : (mean n N fun G => (treePoints G : ℝ)) ≤ n := by
  rcases lt_or_ge (n.choose 2) N with h | h
  · have : (mean n N fun G => (treePoints G : ℝ)) = 0 := by
      rw [mean, card_graphs, Nat.choose_eq_zero_of_lt h]; simp
    rw [this]; exact Nat.cast_nonneg n
  · refine (mean_mono (Y := fun _ => (n : ℝ)) fun G _ => ?_).trans_eq (mean_const h _)
    exact_mod_cast treePoints_le G

/-- If `N(n) / n` has a limit, then `N(n)` is at most the number of pairs of points from some point
on. -/
theorem eventually_le_choose_two_of_tendsto (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, N n ≤ n.choose 2 := by
  filter_upwards [hN.eventually (gt_mem_nhds (lt_add_one c)), eventually_gt_atTop 0,
    eventually_ge_atTop (⌈2 * (c + 1)⌉₊ + 1)] with n h1 hn h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : 2 * (c + 1) + 1 ≤ n := by
    have := Nat.le_ceil (2 * (c + 1))
    have h4 : ((⌈2 * (c + 1)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
    push_cast at h4; linarith
  have h4 : (N n : ℝ) ≤ (n.choose 2 : ℕ) := by
    rw [Nat.cast_choose_two]
    have := (div_lt_iff₀ hn0).1 h1
    nlinarith
  exact_mod_cast h4

/-- `M_{n,N} = (n² / 2N) (k^{k-2} / k!) ((2N/n) e^{-2N/n})^k`. -/
theorem treeMean_eq_mul_pow {n N k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) (hN : 0 < N) :
    treeMean k n N = (n : ℝ) ^ 2 / (2 * N) * ((k : ℝ) ^ (k - 2) / k.factorial *
      (2 * N / n * Real.exp (-(2 * N / n))) ^ k) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [treeMean, m, mul_pow, ← Real.exp_natCast_mul, Nat.add_sub_cancel,
    pow_succ (2 * (N : ℝ) / n) j, mul_neg]
  field_simp

/-- **(4.10)** (`eq:4.10`). -/
theorem equation4_10 {k : ℕ} (hk : 1 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => 1 / (n : ℝ) * mean n (N n) fun G => (treeCount k G : ℝ)) atTop
      (𝓝 (1 / (2 * c) * ((k : ℝ) ^ (k - 2) / k.factorial * (2 * c * Real.exp (-2 * c)) ^ k))) := by
  obtain ⟨C, hC⟩ := equation2_18 hk
  have hn1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hpos : ∀ᶠ n in atTop, 0 < N n := by
    filter_upwards [hN.eventually (lt_mem_nhds hc)] with n h
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0] at h
    simp at h
  -- the error of (2.18) tends to `0`
  have herr : Tendsto (fun n => error 1 n (N n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ) * ((N n : ℝ) / n)⁻¹ +
        ((N n : ℝ) / n) ^ 2 * (1 / n)) atTop (𝓝 (0 * c⁻¹ + c ^ 2 * 0)) :=
      (hn1.mul (hN.inv₀ hc.ne')).add ((hN.pow 2).mul hn1)
    rw [zero_mul, mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hpos] with n hn hN0
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hN0' : (N n : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
    rw [error]; field_simp; push_cast; ring
  -- the main term
  have hmain : Tendsto (fun n : ℕ => 1 / (n : ℝ) * treeMean k n (N n)) atTop
      (𝓝 (1 / (2 * c) * ((k : ℝ) ^ (k - 2) / k.factorial * (2 * c * Real.exp (-2 * c)) ^ k))) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (2 * ((N n : ℝ) / n)) * ((k : ℝ) ^ (k - 2) / k.factorial *
        (2 * ((N n : ℝ) / n) * Real.exp (-2 * ((N n : ℝ) / n))) ^ k)) atTop
        (𝓝 (1 / (2 * c) * ((k : ℝ) ^ (k - 2) / k.factorial *
          (2 * c * Real.exp (-2 * c)) ^ k))) := by
      have h2 : ContinuousAt (fun t : ℝ => 1 / (2 * t) * ((k : ℝ) ^ (k - 2) / k.factorial *
          (2 * t * Real.exp (-2 * t)) ^ k)) c := by
        have : 2 * c ≠ 0 := by positivity
        fun_prop (disch := assumption)
      exact h2.tendsto.comp hN
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hpos] with n hn hN0
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hN0' : (N n : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
    rw [treeMean_eq_mul_pow hk hn hN0, neg_mul, mul_div_assoc]
    field_simp
  -- the difference is at most the error
  have hdiff : Tendsto (fun n : ℕ => 1 / (n : ℝ) * (mean n (N n) fun G => (treeCount k G : ℝ)) -
      1 / (n : ℝ) * treeMean k n (N n)) atTop (𝓝 0) := by
    have h1 := (herr.const_mul C).mul hmain
    rw [mul_zero, zero_mul] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_le_choose_two_of_tendsto hN, hpos,
      herr.eventually (gt_mem_nhds one_pos)] with n h2 h3 h4
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    calc _ ≤ 1 / (n : ℝ) * (C * error 1 n (N n) * treeMean k n (N n)) := by
          gcongr; exact hC n (N n) h3 h2 h4.le
      _ = _ := by ring
  simpa using hdiff.add hmain

/-- **(4.11)** (`eq:4.11`). If `N(n) / n` tends to `c > 0`, the lower limit of `M(V_{n,N(n)}) / n`
is at least `(1 / 2c) ∑_{k ≤ s} k^{k-1} (2c e^{-2c})^k / k!`, for any `s`. -/
theorem equation4_11 (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (s : ℕ) :
    1 / (2 * c) * ∑ k ∈ Icc 1 s, (k : ℝ) ^ (k - 1) / k.factorial *
        (2 * c * Real.exp (-2 * c)) ^ k ≤
      liminf (fun n => (mean n (N n) fun G => (treePoints G : ℝ)) / n) atTop := by
  have h1 : Tendsto (fun n : ℕ => ∑ k ∈ Icc 1 s, (k : ℝ) *
      (1 / (n : ℝ) * mean n (N n) fun G => (treeCount k G : ℝ))) atTop
      (𝓝 (1 / (2 * c) * ∑ k ∈ Icc 1 s, (k : ℝ) ^ (k - 1) / k.factorial *
        (2 * c * Real.exp (-2 * c)) ^ k)) := by
    rw [mul_sum]
    refine tendsto_finsetSum _ fun k hk => ?_
    have hk1 := (mem_Icc.1 hk).1
    have h2 := (equation4_10 hk1 hc hN).const_mul (k : ℝ)
    convert h2 using 2
    have h3 : (k : ℝ) ^ (k - 1) / k.factorial = k * ((k : ℝ) ^ (k - 2) / k.factorial) := by
      rcases Nat.lt_or_ge k 2 with h | h
      · obtain rfl : k = 1 := by omega
        simp
      · rw [show k - 1 = k - 2 + 1 by omega, pow_succ]; ring
    rw [h3]; ring
  rw [← h1.liminf_eq]
  refine liminf_le_liminf ?_ h1.isBoundedUnder_ge ?_
  · filter_upwards [eventually_ge_atTop s] with n hn
    rw [equation4_9, sum_div]
    refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn) fun k _ _ => ?_).trans_eq
      (sum_congr rfl fun k _ => ?_)
    · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
        (mean_nonneg fun _ _ => Nat.cast_nonneg _))
    · ring
  · refine IsBoundedUnder.isCoboundedUnder_ge ⟨1, ?_⟩
    rw [eventually_map]
    exact Eventually.of_forall fun n =>
      div_le_one_of_le₀ (mean_treePoints_le n (N n)) (Nat.cast_nonneg n)

/-- **(4.12)** (`eq:4.12`). If `N(n) / n` tends to `c > 0`, the lower limit of `M(V_{n,N(n)}) / n`
is at least `(1 / 2c) ∑ k^{k-1} (2c e^{-2c})^k / k!`, where the sum of the whole series is
`x(c)`. -/
theorem equation4_12 (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    1 / (2 * c) * x c ≤
      liminf (fun n => (mean n (N n) fun G => (treePoints G : ℝ)) / n) atTop := by
  refine le_of_tendsto (((hasSum_x hc.le).tendsto_sum_nat).const_mul (1 / (2 * c)))
    (Eventually.of_forall fun s => ?_)
  have h := equation4_11 hc hN s
  rw [sum_Icc_one_eq] at h
  simpa only [Nat.add_sub_cancel] using h

/-- **(4.13)** (`eq:4.13`). If `N(n) / n` tends to `c` with `0 < c ≤ 1/2`, the lower limit of
`M(V_{n,N(n)}) / n` is at least `1`. -/
theorem equation4_13 (hc : 0 < c) (hc' : c ≤ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    1 ≤ liminf (fun n => (mean n (N n) fun G => (treePoints G : ℝ)) / n) atTop := by
  have h := equation4_12 hc hN
  rwa [x_eq_two_mul hc.le hc', one_div, inv_mul_cancel₀ (by positivity)] at h

/-- `M_{n,N}` decreases exponentially with `k` when `N / n` stays away from `1/2`. The second bound
is better when `N` is small against `n`. -/
theorem treeMean_le_pow {n N k : ℕ} {ϱ : ℝ} (hk : 1 ≤ k) (hn : 0 < n) (h0 : 0 < ϱ) (h1 : ϱ ≤ 1)
    (h : 2 * N / n * Real.exp (-(2 * N / n)) ≤ ϱ * Real.exp (-1)) :
    treeMean k n N ≤ n * (Real.exp 1 ^ 2 / ϱ ^ 2 * ϱ ^ k) ∧
      (2 ≤ k → treeMean k n N ≤ 2 * N * (Real.exp 1 ^ 2 / ϱ ^ 2 * ϱ ^ k)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set t : ℝ := 2 * N / n with ht
  have ht0 : 0 ≤ t := by positivity
  have hE : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  -- the number of trees, against the factorial
  have h2 : (k : ℝ) ^ (k - 2) / k.factorial ≤ Real.exp 1 ^ k := by
    have h3 : (k : ℝ) ^ (k - 2) / k.factorial ≤ (k : ℝ) ^ k / k.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ hk0 (Nat.sub_le k 2)) (Nat.cast_nonneg _)
    refine h3.trans ((pow_self_div_factorial_le hk).trans (div_le_self (by positivity) ?_))
    rw [Real.one_le_sqrt]; exact hk0
  have key : ∀ j, j ≤ k →
      (k : ℝ) ^ (k - 2) / k.factorial * (t * Real.exp (-t)) ^ (k - j) ≤
        Real.exp 1 ^ j / ϱ ^ j * ϱ ^ k := by
    intro j hj
    calc (k : ℝ) ^ (k - 2) / k.factorial * (t * Real.exp (-t)) ^ (k - j)
        ≤ Real.exp 1 ^ k * (ϱ * Real.exp (-1)) ^ (k - j) := by gcongr
      _ = Real.exp 1 ^ j * (Real.exp 1 * Real.exp (-1)) ^ (k - j) * ϱ ^ (k - j) := by
          rw [mul_pow, mul_pow]
          nth_rewrite 1 [show k = j + (k - j) by omega]
          rw [pow_add]; ring
      _ = Real.exp 1 ^ j * ϱ ^ (k - j) := by rw [← Real.exp_add]; simp
      _ = _ := by
          nth_rewrite 2 [show k = j + (k - j) by omega]
          rw [pow_add]; field_simp
  have hT : treeMean k n N ≤ n * ((k : ℝ) ^ (k - 2) / k.factorial *
      (t ^ (k - 1) * Real.exp (-t) ^ (k - 1))) := by
    have h3 : Real.exp (-(k * t)) ≤ Real.exp (-t) ^ (k - 1) := by
      rw [← mul_neg, Real.exp_natCast_mul]
      exact pow_le_pow_of_le_one (Real.exp_nonneg _) he1 (Nat.sub_le k 1)
    calc treeMean k n N = n * ((k : ℝ) ^ (k - 2) / k.factorial *
          (t ^ (k - 1) * Real.exp (-(k * t)))) := by rw [treeMean, m]; ring
      _ ≤ _ := by gcongr
  constructor
  · refine hT.trans ?_
    rw [← mul_pow]
    refine mul_le_mul_of_nonneg_left ((key 1 hk).trans ?_) hn0.le
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← div_pow, ← div_pow]
    exact pow_le_pow_right₀ (by rw [one_le_div h0]; linarith) (by norm_num)
  · intro hk2
    refine hT.trans ?_
    have h4 : n * t = 2 * N := by rw [ht]; field_simp
    have h5 : Real.exp (-t) ^ (k - 1) ≤ Real.exp (-t) ^ (k - 2) :=
      pow_le_pow_of_le_one (Real.exp_nonneg _) he1 (by omega)
    calc n * ((k : ℝ) ^ (k - 2) / k.factorial * (t ^ (k - 1) * Real.exp (-t) ^ (k - 1)))
        ≤ n * ((k : ℝ) ^ (k - 2) / k.factorial * (t ^ (k - 1) * Real.exp (-t) ^ (k - 2))) := by
          gcongr
      _ = n * t * ((k : ℝ) ^ (k - 2) / k.factorial * (t * Real.exp (-t)) ^ (k - 2)) := by
          rw [show k - 1 = k - 2 + 1 by omega, pow_succ, mul_pow]; ring
      _ ≤ _ := by rw [h4]; exact mul_le_mul_of_nonneg_left (key 2 hk2) (by positivity)

/-- The difference of `k M_{n,N}` and of `k M(τ_k)` for the orders `k` with `k² ≤ n` and `k² ≤ N`,
and for `k = 1`. -/
theorem abs_mul_treeMean_sub_le_of_sq_le {n N k : ℕ} {C B : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    (hk : 1 ≤ k) (hn : 0 < n) (hkN : k = 1 ∨ (k : ℝ) ^ 2 ≤ N)
    (hT1 : treeMean k n N ≤ n * B) (hT2 : 2 ≤ k → treeMean k n N ≤ 2 * N * B)
    (h : |mean n N (fun G => (treeCount k G : ℝ)) - treeMean k n N| ≤
      C * ((k : ℝ) ^ 2 / n + ((k : ℝ) ^ 2 - k) / N) * treeMean k n N) :
    |k * mean n N (fun G => (treeCount k G : ℝ)) - k * treeMean k n N| ≤
      3 * C * ((k : ℝ) ^ 3 * B) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (k : ℝ) ^ 2 / n * treeMean k n N ≤ (k : ℝ) ^ 2 * B := by
    calc _ ≤ (k : ℝ) ^ 2 / n * (n * B) := by gcongr
      _ = _ := by field_simp
  have h2 : ((k : ℝ) ^ 2 - k) / N * treeMean k n N ≤ 2 * ((k : ℝ) ^ 2 * B) := by
    rcases hkN with rfl | hkN
    · simpa using hB
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      simpa using hB
    have hN0 : (0 : ℝ) < N := by nlinarith
    have hkk : 0 ≤ (k : ℝ) ^ 2 - k := by nlinarith
    calc _ ≤ ((k : ℝ) ^ 2 - k) / N * (2 * N * B) := by gcongr; exact hT2 hk2
      _ = 2 * (((k : ℝ) ^ 2 - k) * B) := by field_simp
      _ ≤ _ := by gcongr; linarith
  rw [← mul_sub, abs_mul, Nat.abs_cast]
  calc (k : ℝ) * |mean n N (fun G => (treeCount k G : ℝ)) - treeMean k n N|
      ≤ k * (C * ((k : ℝ) ^ 2 / n + ((k : ℝ) ^ 2 - k) / N) * treeMean k n N) := by gcongr
    _ = k * C * ((k : ℝ) ^ 2 / n * treeMean k n N +
        ((k : ℝ) ^ 2 - k) / N * treeMean k n N) := by ring
    _ ≤ k * C * ((k : ℝ) ^ 2 * B + 2 * ((k : ℝ) ^ 2 * B)) := by gcongr
    _ = _ := by ring

/-- `k M_{n,N}` for the other orders `k`, those with `n < k²`, and those with `N < k²` and
`k ≥ 2`. -/
theorem mul_treeMean_le_of_lt_sq {n N k : ℕ} {B : ℝ} (hB : 0 ≤ B) (hk : 1 ≤ k)
    (h : ¬ ((k : ℝ) ^ 2 ≤ n ∧ (k = 1 ∨ (k : ℝ) ^ 2 ≤ N)))
    (hT1 : treeMean k n N ≤ n * B) (hT2 : 2 ≤ k → treeMean k n N ≤ 2 * N * B) :
    k * treeMean k n N ≤ 2 * ((k : ℝ) ^ 3 * B) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [not_and_or, not_or] at h
  rcases h with h | ⟨h1, h2⟩
  · have h := (not_le.1 h).le
    calc k * treeMean k n N ≤ k * ((k : ℝ) ^ 2 * B) := by
          gcongr; exact hT1.trans (by gcongr)
      _ = 1 * ((k : ℝ) ^ 3 * B) := by ring
      _ ≤ _ := by gcongr; norm_num
  · have h2 := (not_le.1 h2).le
    calc k * treeMean k n N ≤ k * (2 * (k : ℝ) ^ 2 * B) := by
          gcongr; exact (hT2 (by omega)).trans (by gcongr)
      _ = _ := by ring

/-- The difference of `k M_{n,N}` and of `k M(τ_k)` is at most `k³ ϱ^k`, up to a constant, uniformly
in `k`, when `N / n` stays away from `1/2`. -/
theorem mul_treeMean_sub_le {a b : ℝ} (hab : b < 1 / 2 ∨ 1 / 2 < a) : ∃ D ϱ : ℝ, 0 < D ∧ 0 < ϱ ∧
    ϱ < 1 ∧ ∀ n N k : ℕ, 1 ≤ k → 0 < n → N ≤ n.choose 2 → a ≤ (N : ℝ) / n → (N : ℝ) / n ≤ b →
      k * treeMean k n N - k * mean n N (fun G => (treeCount k G : ℝ)) ≤
        D * ((k : ℝ) ^ 3 * ϱ ^ k) := by
  obtain ⟨ϱ, h0, h1, h⟩ := exists_mul_exp_neg_le (a := 2 * a) (b := 2 * b)
    (hab.imp (fun h => by linarith) fun h => by linarith)
  obtain ⟨C, hC, h2⟩ := abs_mean_treeCount_sub_le_sharp b
  refine ⟨(3 * C + 2) * (Real.exp 1 ^ 2 / ϱ ^ 2), ϱ, by positivity, h0, h1,
    fun n N k hk hn hNM haN hNb => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hB : 0 ≤ Real.exp 1 ^ 2 / ϱ ^ 2 * ϱ ^ k := by positivity
  obtain ⟨hT1, hT2⟩ := treeMean_le_pow (N := N) hk hn h0 h1.le (h _ (by positivity)
    (by rw [mul_div_assoc]; linarith) (by rw [mul_div_assoc]; linarith))
  have hM : 0 ≤ k * mean n N (fun G => (treeCount k G : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg k) (mean_nonneg fun _ _ => Nat.cast_nonneg _)
  have hkB : 0 ≤ (k : ℝ) ^ 3 * (Real.exp 1 ^ 2 / ϱ ^ 2 * ϱ ^ k) := by positivity
  have hD : (3 * C + 2) * (Real.exp 1 ^ 2 / ϱ ^ 2) * ((k : ℝ) ^ 3 * ϱ ^ k) =
      3 * C * ((k : ℝ) ^ 3 * (Real.exp 1 ^ 2 / ϱ ^ 2 * ϱ ^ k)) +
        2 * ((k : ℝ) ^ 3 * (Real.exp 1 ^ 2 / ϱ ^ 2 * ϱ ^ k)) := by ring
  have hCB := mul_nonneg hC.le hkB
  rw [hD]
  by_cases hS : (k : ℝ) ^ 2 ≤ n ∧ (k = 1 ∨ (k : ℝ) ^ 2 ≤ N)
  · have h3 := abs_mul_treeMean_sub_le_of_sq_le hC hB hk hn hS.2 hT1 hT2
      (h2 n N k hk hn hNM ((div_le_iff₀ hn0).1 hNb) hS.1 hS.2)
    linarith [(abs_le.1 h3).1]
  · have h3 := mul_treeMean_le_of_lt_sq hB hk hS hT1 hT2
    linarith

/-- The two-sided bound of the difference, for `N / n` in an interval above `1/2`. -/
theorem abs_mul_treeMean_sub_le {a b : ℝ} (ha : 1 / 2 < a) : ∃ D ϱ : ℝ, 0 < D ∧ 0 < ϱ ∧
    ϱ < 1 ∧ ∀ n N k : ℕ, 1 ≤ k → 0 < n → N ≤ n.choose 2 → a ≤ (N : ℝ) / n → (N : ℝ) / n ≤ b →
      |k * mean n N (fun G => (treeCount k G : ℝ)) - k * treeMean k n N| ≤
        D * ((k : ℝ) ^ 3 * ϱ ^ k) := by
  obtain ⟨ϱ, h0, h1, h⟩ := exists_mul_exp_neg_le (a := 2 * a) (b := 2 * b)
    (Or.inr (by linarith))
  obtain ⟨C, hC, h2⟩ := abs_mean_treeCount_sub_le_sharp b
  obtain ⟨C', ϱ', hC', h0', h1', h'⟩ := mean_treeCount_le_pow (a := a) (b := b) (Or.inr ha)
  refine ⟨(3 * C + 2) * (Real.exp 1 ^ 2 / ϱ ^ 2) + 2 * C', max ϱ ϱ', by positivity,
    lt_max_of_lt_left h0, max_lt h1 h1', fun n N k hk hn hNM haN hNb => ?_⟩
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hB : 0 ≤ Real.exp 1 ^ 2 / ϱ ^ 2 * ϱ ^ k := by positivity
  have haN' := (le_div_iff₀ hn0).1 haN
  have hNb' := (div_le_iff₀ hn0).1 hNb
  obtain ⟨hT1, hT2⟩ := treeMean_le_pow (N := N) hk hn h0 h1.le (h _ (by positivity)
    (by rw [mul_div_assoc]; linarith) (by rw [mul_div_assoc]; linarith))
  have hM : 0 ≤ k * mean n N (fun G => (treeCount k G : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg k) (mean_nonneg fun _ _ => Nat.cast_nonneg _)
  have hT : 0 ≤ k * treeMean k n N := by rw [treeMean, m]; positivity
  have hp1 : ϱ ^ k ≤ max ϱ ϱ' ^ k := by gcongr; exact le_max_left _ _
  have hp2 : ϱ' ^ k ≤ max ϱ ϱ' ^ k := by gcongr; exact le_max_right _ _
  have hle : (3 * C + 2) * ((k : ℝ) ^ 3 * (Real.exp 1 ^ 2 / ϱ ^ 2 * ϱ ^ k)) +
      2 * C' * ((k : ℝ) ^ 3 * ϱ' ^ k) ≤
      ((3 * C + 2) * (Real.exp 1 ^ 2 / ϱ ^ 2) + 2 * C') * ((k : ℝ) ^ 3 * max ϱ ϱ' ^ k) := by
    rw [add_mul ((3 * C + 2) * (Real.exp 1 ^ 2 / ϱ ^ 2))]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp2 (by positivity)) (by positivity))
    calc _ = (3 * C + 2) * (Real.exp 1 ^ 2 / ϱ ^ 2) * ((k : ℝ) ^ 3 * ϱ ^ k) := by ring
      _ ≤ _ := by gcongr
  refine le_trans ?_ hle
  have hkB : 0 ≤ (k : ℝ) ^ 3 * (Real.exp 1 ^ 2 / ϱ ^ 2 * ϱ ^ k) := by positivity
  have hCB := mul_nonneg hC.le hkB
  have hkB' : 0 ≤ 2 * C' * ((k : ℝ) ^ 3 * ϱ' ^ k) := by positivity
  by_cases hS : (k : ℝ) ^ 2 ≤ n ∧ (k = 1 ∨ (k : ℝ) ^ 2 ≤ N)
  · have h3 := abs_mul_treeMean_sub_le_of_sq_le hC hB hk hn hS.2 hT1 hT2
      (h2 n N k hk hn hNM hNb' hS.1 hS.2)
    linarith
  · have h3 := mul_treeMean_le_of_lt_sq hB hk hS hT1 hT2
    have hnk : (n : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
      rw [not_and_or, not_or] at hS
      rcases hS with h4 | ⟨-, h4⟩
      · linarith [not_le.1 h4, sq_nonneg (k : ℝ)]
      · have := not_le.1 h4
        nlinarith
    have h4 : k * mean n N (fun G => (treeCount k G : ℝ)) ≤ 2 * C' * ((k : ℝ) ^ 3 * ϱ' ^ k) := by
      have h5 : (n : ℝ) / (k : ℝ) ^ (5 / 2 : ℝ) ≤ 2 * (k : ℝ) ^ 2 :=
        (div_le_self hn0.le (Real.one_le_rpow hk0 (by norm_num))).trans hnk
      calc k * mean n N (fun G => (treeCount k G : ℝ))
          ≤ k * (C' * (n / (k : ℝ) ^ (5 / 2 : ℝ)) * ϱ' ^ k) := by
            gcongr; exact h' n N k hk hNM haN' hNb'
        _ ≤ k * (C' * (2 * (k : ℝ) ^ 2) * ϱ' ^ k) := by gcongr
        _ = _ := by ring
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem summable_cube_mul_pow {ϱ : ℝ} (h0 : 0 < ϱ) (h1 : ϱ < 1) :
    Summable fun k : ℕ => (k : ℝ) ^ 3 * ϱ ^ k :=
  summable_pow_mul_geometric_of_norm_lt_one 3 (by rwa [Real.norm_of_nonneg h0.le])

/-- `k M_{n,N} = (n² / 2N) (k^{k-1} / k!) ((2N/n) e^{-2N/n})^k`. -/
theorem mul_treeMean_eq {n N k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) (hN : 0 < N) :
    k * treeMean k n N = (n : ℝ) ^ 2 / (2 * N) * ((k : ℝ) ^ (k - 1) / k.factorial *
      (2 * N / n * Real.exp (-(2 * N / n))) ^ k) := by
  have h3 : (k : ℝ) ^ (k - 1) / k.factorial = k * ((k : ℝ) ^ (k - 2) / k.factorial) := by
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      simp
    · rw [show k - 1 = k - 2 + 1 by omega, pow_succ]; ring
  rw [treeMean_eq_mul_pow hk hn hN, h3]; ring

/-- **(4.15)** (`eq:4.15`). For `N / n` in an interval above `1/2`, with a bound that depends only
on the interval.

Departure from the paper: the paper adds the formulas (2.18) for `k = 1, …, n`, but the bound of the
error in (2.18) depends on `k`. Here the terms with `k² ≤ min(n, N)` come from the form of (2.18)
that is uniform in `k`, and the other terms are exponentially small. -/
theorem equation4_15 {a b : ℝ} (ha : 1 / 2 < a) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    a ≤ (N : ℝ) / n → (N : ℝ) / n ≤ b →
      |mean n N (fun G => (treePoints G : ℝ)) - (n : ℝ) ^ 2 / (2 * N) *
        ∑ k ∈ Icc 1 n, (k : ℝ) ^ (k - 1) / k.factorial *
          (2 * N / n * Real.exp (-(2 * N / n))) ^ k| ≤ C := by
  obtain ⟨D, ϱ, hD, h0, h1, h⟩ := abs_mul_treeMean_sub_le (b := b) ha
  refine ⟨D * ∑' k : ℕ, (k : ℝ) ^ 3 * ϱ ^ k, fun n N hn hNM haN hNb => ?_⟩
  have hN : 0 < N := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0] at haN
    simp at haN; linarith
  have h2 : (n : ℝ) ^ 2 / (2 * N) * ∑ k ∈ Icc 1 n, (k : ℝ) ^ (k - 1) / k.factorial *
      (2 * N / n * Real.exp (-(2 * N / n))) ^ k = ∑ k ∈ Icc 1 n, k * treeMean k n N := by
    rw [mul_sum]
    exact sum_congr rfl fun k hk => (mul_treeMean_eq (mem_Icc.1 hk).1 hn hN).symm
  rw [h2, equation4_9, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun k hk => h n N k (mem_Icc.1 hk).1 hn hNM haN hNb).trans ?_
  rw [← mul_sum]
  gcongr
  exact (summable_cube_mul_pow h0 h1).sum_le_tsum _ fun _ _ => by positivity

/-- The rest of the series of `x(c)` after `n` terms is `O(n^{-1/2})`, with a bound that does not
depend on `c`. -/
theorem tail_x_le : ∃ C : ℝ, ∀ c : ℝ, 0 ≤ c → ∀ n : ℕ, 0 < n →
    x c - ∑ k ∈ Icc 1 n, (k : ℝ) ^ (k - 1) / k.factorial * (2 * c * Real.exp (-2 * c)) ^ k ≤
      C / √n := by
  refine ⟨2, fun c hc n hn => ?_⟩
  refine treeSeries_tail_le (two_mul_exp_nonneg hc) (two_mul_exp_le c) (ϱ := 1)
    (by rw [one_mul]; exact two_mul_exp_le c) fun m => ?_
  simp only [one_pow]
  exact sum_inv_mul_sqrt_le hn m

/-- The function `x(c)` is continuous for `c ≥ 0`. -/
theorem continuousOn_x : ContinuousOn x (Set.Ici 0) := by
  obtain ⟨C, hC⟩ := tail_x_le
  have h1 : TendstoUniformlyOn (fun (n : ℕ) (c : ℝ) => ∑ k ∈ Icc 1 n,
      (k : ℝ) ^ (k - 1) / k.factorial * (2 * c * Real.exp (-2 * c)) ^ k) x atTop (Set.Ici 0) := by
    have h2 : Tendsto (fun n : ℕ => C / √(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [h2.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with n hn hn0 c hc
    have hc : 0 ≤ c := hc
    have h5 : 0 ≤ x c - ∑ k ∈ Icc 1 n, (k : ℝ) ^ (k - 1) / k.factorial *
        (2 * c * Real.exp (-2 * c)) ^ k := by
      rw [sub_nonneg, sum_Icc_one_eq]
      simp only [Nat.add_sub_cancel]
      exact sum_le_hasSum _ (fun i _ => by positivity) (hasSum_x hc)
    rw [Real.dist_eq, abs_of_nonneg h5]
    exact (hC c hc n hn0).trans_lt hn
  exact h1.continuousOn (Frequently.of_forall fun n => by fun_prop)

/-- **Section 4** (`s4:tail`), a step of the proof of (4.16). For `c` in an interval that
does not contain `1/2` the rest of the series of `x(c)` after `n` terms is `O(n^{-3/2})`. -/
theorem tail_x_isBigO {a b : ℝ} (ha : 0 ≤ a) (hab : b < 1 / 2 ∨ 1 / 2 < a) : ∃ C : ℝ, ∀ c : ℝ,
    a ≤ c → c ≤ b → ∀ n : ℕ, 0 < n →
      x c - ∑ k ∈ Icc 1 n, (k : ℝ) ^ (k - 1) / k.factorial * (2 * c * Real.exp (-2 * c)) ^ k ≤
        C / (n : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨ϱ, h0, h1, h⟩ := exists_mul_exp_neg_le (a := 2 * a) (b := 2 * b)
    (hab.imp (fun h => by linarith) fun h => by linarith)
  refine ⟨(1 - ϱ)⁻¹, fun c hac hcb n hn => ?_⟩
  have hc := ha.trans hac
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine treeSeries_tail_le (two_mul_exp_nonneg hc) (two_mul_exp_le c) (ϱ := ϱ)
    (by rw [two_mul_exp_eq]; exact h _ (by linarith) (by linarith) (by linarith)) fun m => ?_
  have hp : (n : ℝ) ^ (3 / 2 : ℝ) = n * √n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hp]
  calc _ ≤ ∑ i ∈ range m, ϱ ^ i / (n * √n) := by
        refine sum_le_sum fun i _ => ?_
        have hni : (n : ℝ) ≤ ((i + n + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg i :
          (0 : ℝ) ≤ i)]
        gcongr ?_ / (?_ * √?_)
        exact pow_le_pow_of_le_one h0.le h1.le (by omega)
    _ = (∑ i ∈ range m, ϱ ^ i) / (n * √n) := by rw [sum_div]
    _ ≤ _ := by
        gcongr
        rw [← tsum_geometric_of_lt_one h0.le h1]
        exact (summable_geometric_of_lt_one h0.le h1).sum_le_tsum _ fun _ _ => by positivity

/-- **(4.16)** (`eq:4.16`). For `N / n` in an interval above `1/2`,
`M(V_{n,N}) = (n² / 2N) x(N / n) + O(1)`, with a bound that depends only on the interval. -/
theorem equation4_16 {a b : ℝ} (ha : 1 / 2 < a) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    a ≤ (N : ℝ) / n → (N : ℝ) / n ≤ b →
      |mean n N (fun G => (treePoints G : ℝ)) - (n : ℝ) ^ 2 / (2 * N) * x (N / n)| ≤ C := by
  obtain ⟨C₁, h₁⟩ := equation4_15 (b := b) ha
  obtain ⟨C₂, h₂⟩ := tail_x_isBigO (a := a) (b := b) (by linarith) (Or.inr ha)
  refine ⟨C₁ + |C₂|, fun n N hn hNM haN hNb => ?_⟩
  have h3 := h₁ n N hn hNM haN hNb
  have h4 := h₂ (N / n) haN hNb n hn
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNn : (n : ℝ) / 2 ≤ N := by
    have := (le_div_iff₀ (by linarith)).1 haN
    nlinarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hc0 : (0 : ℝ) ≤ N / n := by positivity
  have h5 : 0 ≤ x (N / n) - ∑ k ∈ Icc 1 n, (k : ℝ) ^ (k - 1) / k.factorial *
      (2 * (N / n) * Real.exp (-2 * (N / n))) ^ k := by
    rw [sub_nonneg, sum_Icc_one_eq]
    simp only [Nat.add_sub_cancel]
    exact sum_le_hasSum _ (fun i _ => by positivity) (hasSum_x hc0)
  have h6 : (2 * (N / n) * Real.exp (-2 * (N / n)) : ℝ) =
      2 * N / n * Real.exp (-(2 * N / n)) := by rw [neg_mul, mul_div_assoc]
  rw [h6] at h4 h5
  set S := ∑ k ∈ Icc 1 n, (k : ℝ) ^ (k - 1) / k.factorial *
      (2 * N / n * Real.exp (-(2 * N / n))) ^ k
  have h7 : (n : ℝ) ^ 2 / (2 * N) * (x (N / n) - S) ≤ |C₂| := by
    have h8 : C₂ / (n : ℝ) ^ (3 / 2 : ℝ) ≤ |C₂| / n := by
      calc C₂ / (n : ℝ) ^ (3 / 2 : ℝ) ≤ |C₂| / (n : ℝ) ^ (3 / 2 : ℝ) := by
            gcongr; exact le_abs_self _
        _ ≤ |C₂| / n := by
            gcongr
            exact Real.self_le_rpow_of_one_le hn0 (by norm_num)
    calc (n : ℝ) ^ 2 / (2 * N) * (x (N / n) - S) ≤ (n : ℝ) ^ 2 / n * (|C₂| / n) := by
          gcongr
          · linarith
          · exact h4.trans h8
      _ = |C₂| := by field_simp
  have h9 : 0 ≤ (n : ℝ) ^ 2 / (2 * N) * (x (N / n) - S) := by positivity
  rw [mul_sub] at h7 h9
  have h10 := abs_le.1 h3
  exact abs_le.2 ⟨by linarith, by linarith [abs_nonneg C₂]⟩

/-- **(4.18)** (`eq:4.18`). For `N / n` below a number less than `1/2`,
`M(V_{n,N}) = n - O(1)`, with a bound that depends only on this number.

Departure from the paper: as in (4.15), the form of (2.18) that is uniform in `k` replaces
(2.18). -/
theorem equation4_18 {b : ℝ} (hb : b < 1 / 2) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    (N : ℝ) / n ≤ b → (n : ℝ) - C ≤ mean n N fun G => (treePoints G : ℝ) := by
  obtain ⟨D, ϱ, hD, h0, h1, h⟩ := mul_treeMean_sub_le (a := 0) (Or.inl hb)
  refine ⟨D * ∑' k : ℕ, (k : ℝ) ^ 3 * ϱ ^ k, fun n N hn hNM hNb => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc0 : (0 : ℝ) ≤ N / n := by positivity
  have hs := summable_cube_mul_pow h0 h1
  have hs1 := (summable_nat_add_iff 1).2 hs
  -- the sum of `k M_{n,N}` over all `k` is `n`
  have h2 : HasSum (fun i : ℕ => ((i + 1 : ℕ) : ℝ) * treeMean (i + 1) n N) n := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have h3 : ∀ i : ℕ, i ≠ 0 → ((i + 1 : ℕ) : ℝ) * treeMean (i + 1) n 0 = 0 := by
        intro i hi
        simp [treeMean, m, hi]
      convert hasSum_single 0 h3 using 1
      simp [treeMean, m]
    · have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have h3 := (hasSum_x hc0).mul_left ((n : ℝ) ^ 2 / (2 * N))
      rw [x_eq_two_mul hc0 (hNb.trans hb.le),
        show (n : ℝ) ^ 2 / (2 * N) * (2 * (N / n)) = n by field_simp] at h3
      refine h3.congr_fun fun i => ?_
      rw [mul_treeMean_eq (by omega) hn hN, Nat.add_sub_cancel, neg_mul, mul_div_assoc]
  -- the trees of order greater than `n` do not exist
  have h4 : HasSum (fun i : ℕ => ((i + 1 : ℕ) : ℝ) *
      mean n N fun G => (treeCount (i + 1) G : ℝ)) (mean n N fun G => (treePoints G : ℝ)) := by
    rw [equation4_9, sum_Icc_one_eq]
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    rw [mean_treeCount_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using hi), mul_zero]
  have h5 : (n : ℝ) ≤ (mean n N fun G => (treePoints G : ℝ)) +
      D * ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ 3 * ϱ ^ (i + 1) :=
    hasSum_le (fun i => by
      have := h n N (i + 1) (by omega) hn hNM hc0 hNb
      linarith) h2 (h4.add (hs1.hasSum.mul_left D))
  have h6 : ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ 3 * ϱ ^ (i + 1) ≤ ∑' k : ℕ, (k : ℝ) ^ 3 * ϱ ^ k := by
    rw [hs.tsum_eq_zero_add]; simp
  have := mul_le_mul_of_nonneg_left h6 hD.le
  linarith

/-- The number `(n / 2N) x(N / n)` tends to `x(c) / 2c`. -/
theorem tendsto_x_ratio (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => 1 / (2 * ((N n : ℝ) / n)) * x (N n / n)) atTop
      (𝓝 (1 / (2 * c) * x c)) := by
  have h3 : ContinuousAt x c := continuousOn_x.continuousAt (Ici_mem_nhds hc)
  exact (tendsto_const_nhds.div (hN.const_mul 2) (by positivity)).mul (h3.tendsto.comp hN)

/-- **Theorem 4b** (`thm:4b`). Let `V_{n,N}` denote the number of those points of `Γ_{n,N}` which
belong to an isolated tree. If `N(n) / n` tends to `c > 0`, then `M(V_{n,N(n)}) / n` tends to `1`
for `c ≤ 1/2`, and to `x(c) / 2c` for `c > 1/2`. -/
theorem theorem4b (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) fun G => (treePoints G : ℝ)) / n) atTop
      (𝓝 (if c ≤ 1 / 2 then 1 else x c / (2 * c))) := by
  have h1 : ∀ n, (mean n (N n) fun G => (treePoints G : ℝ)) / n ≤ 1 := fun n =>
    div_le_one_of_le₀ (mean_treePoints_le n (N n)) (Nat.cast_nonneg n)
  have h0 : ∀ n, 0 ≤ (mean n (N n) fun G => (treePoints G : ℝ)) / n := fun n =>
    div_nonneg (mean_treePoints_nonneg n (N n)) (Nat.cast_nonneg n)
  split_ifs with hc'
  · have hb1 : IsBoundedUnder (· ≤ ·) atTop
        fun n => (mean n (N n) fun G => (treePoints G : ℝ)) / n := isBoundedUnder_of ⟨1, h1⟩
    have hb0 : IsBoundedUnder (· ≥ ·) atTop
        fun n => (mean n (N n) fun G => (treePoints G : ℝ)) / n := isBoundedUnder_of ⟨0, h0⟩
    exact tendsto_of_le_liminf_of_limsup_le (equation4_13 hc hc' hN)
      (limsup_le_of_le hb0.isCoboundedUnder_le (Eventually.of_forall h1)) hb1 hb0
  · have hc' := not_le.1 hc'
    obtain ⟨C, hC⟩ := equation4_16 (a := (c + 1 / 2) / 2) (b := c + 1) (by linarith)
    have h2 := tendsto_x_ratio hc hN
    have h3 : Tendsto (fun n : ℕ => |C| * (1 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul |C|
    have h4 : Tendsto (fun n => (mean n (N n) fun G => (treePoints G : ℝ)) / n -
        1 / (2 * ((N n : ℝ) / n)) * x (N n / n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [eventually_le_choose_two_of_tendsto hN, eventually_gt_atTop 0,
        hN.eventually (lt_mem_nhds (by linarith : (c + 1 / 2) / 2 < c)),
        hN.eventually (gt_mem_nhds (lt_add_one c))] with n hn1 hn2 hn3 hn4
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn2
      have hN0 : (0 : ℝ) < N n := by
        have := (lt_div_iff₀ hn0).1 hn3
        have : 0 < (c + 1 / 2) / 2 * n := by positivity
        linarith
      have h5 := (hC n (N n) hn2 hn1 hn3.le hn4.le).trans (le_abs_self C)
      have h6 : (mean n (N n) fun G => (treePoints G : ℝ)) / n -
          1 / (2 * ((N n : ℝ) / n)) * x (N n / n) =
          ((mean n (N n) fun G => (treePoints G : ℝ)) -
            (n : ℝ) ^ 2 / (2 * N n) * x (N n / n)) * (1 / n) := by field_simp
      rw [h6, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      gcongr
    have h5 := h4.add h2
    simp only [sub_add_cancel, zero_add] at h5
    rwa [div_eq_inv_mul, ← one_div]

/-- **Section 4** (`s4:fraction`). The fraction `x(c) / 2c` of the points that belong to isolated
trees tends to `0` when `c` tends to infinity. -/
theorem tendsto_x_div : Tendsto (fun c : ℝ => x c / (2 * c)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun c : ℝ => 1 / (2 * c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_gt_atTop 1] with c hc
    have := (x_eq_root (c := c) (by linarith) (by linarith)).1.1
    positivity
  · filter_upwards [eventually_gt_atTop 1] with c hc
    have := (x_eq_root (c := c) (by linarith) (by linarith)).1.2.1
    gcongr

end Erdos1960
