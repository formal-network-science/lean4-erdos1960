module

public import Erdos1960.Section2.Lemma1
public import Erdos1960.Section4.Theorem4d
public import Erdos1960.Section7.LargeTrees

/-! # Section 7: the greatest tree when `N ~ cn`, `c ≠ 1/2`

The order of the greatest isolated tree is `(log n - (5/2) log log n) / α_n + O(1)` in probability,
where `α_n = α(N(n)/n)` and `α(c) = 2c - 1 - log 2c`. The number `α(c)` itself can replace `α_n`
when `(N(n)/n - c) log n` is bounded. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

variable {c : ℝ} {N : ℕ → ℕ}

/-- **(7.3)** (`eq:7.3:pos`). `e^{-α} = 2c e^{1-2c}`, and `α > 0` for `c ≠ 1/2`. -/
theorem equation7_3 (hc : 0 < c) :
    Real.exp (-alpha c) = 2 * c * Real.exp (1 - 2 * c) ∧ (c ≠ 1 / 2 → 0 < alpha c) :=
  ⟨exp_neg_alpha hc, alpha_pos hc⟩

/-- **(7.4)** (`eq:7.4:equality`), the equality: the greatest tree has at least `z` points when
there is at least one isolated tree of order at least `z`. -/
theorem equation7_4_eq {n N : ℕ} (z : ℝ) (hz : 0 < z) :
    prob n N (fun G => z ≤ greatestTree G) =
      prob n N fun G => 1 ≤ ∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ => z ≤ k), treeCount k G := by
  refine prob_congr fun G _ => ?_
  rw [le_greatestTree_iff hz, Nat.one_le_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff]
  push Not
  exact exists_congr fun k => and_congr_right fun _ => Nat.pos_iff_ne_zero

/-- **(7.4)** (`eq:7.4`), the inequality. -/
theorem equation7_4 {n N : ℕ} (z : ℝ) (hz : 0 < z) :
    prob n N (fun G => z ≤ greatestTree G) ≤
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ => z ≤ k),
        mean n N fun G => (treeCount k G : ℝ) := by
  rw [equation7_4_eq z hz, ← mean_sum]
  refine (prob_pos_le_mean _).trans (le_of_eq (mean_congr fun G _ => ?_))
  push_cast
  rfl

/-- **(7.5)** (`eq:7.5`). `P(Δ_{n,N} ≥ z) = O(n e^{-αz} / z^{5/2})` for `z ≥ 1`, with `α = α(N/n)`,
for `N / n` in an interval that does not contain `1/2`. For `1/2 < N/n < 1` it is assumed that
`z = O(√n)`: there the formula is false for `z` of larger order, an assumption that the paper does
not make.

Departure from the paper: the paper refers to (2.18), which is an estimate for a fixed order `k`.
The sum in (7.4) needs a bound of `M(τ_k)` for all orders `k ≥ z` together. It is
`mean_treeCount_le_rate`, from the exact formula of the mean value. -/
theorem equation7_5 {a b K : ℝ} (ha : 0 < a) (hab : b < 1 / 2 ∨ 1 / 2 < a) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 → a ≤ (N : ℝ) / n → (N : ℝ) / n ≤ b →
      ∀ z : ℝ, 1 ≤ z → (b < 1 / 2 ∨ 1 ≤ a ∨ z ≤ K * √n) →
      prob n N (fun G => z ≤ greatestTree G) ≤
        C * (n * Real.exp (-(alpha (N / n) * z)) / z ^ (5 / 2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := sum_mean_treeCount_le (K := K) ha hab hK
  refine ⟨C, hC, fun n N hn hNc haN hNb z hz hz' => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (equation7_4 z (by linarith)).trans (h n N hNc ((le_div_iff₀ hn0).1 haN)
    ((div_le_iff₀ hn0).1 hNb) z hz hz' _ fun k hk => (Finset.mem_filter.1 hk).2)

/-- **(7.6)** (`eq:7.6`). `P(Δ_{n,N(n)} ≥ z₁) = O(e^{-α_n ω_n})` for
`z₁ = (1/α_n) (log n - (5/2) log log n) + ω_n`, where `ω_n = O(√n)` as in (7.5). -/
theorem equation7_6 (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop)
    (hω' : ω =O[atTop] fun n : ℕ => √n) :
    (fun n => prob n (N n) fun G => treeSize (alpha (N n / n)) n + ω n ≤ greatestTree G) =O[atTop]
      fun n => Real.exp (-(alpha (N n / n) * ω n)) := by
  obtain ⟨a, b, ha, ha1, hab, hev⟩ := exists_ratio_bounds hc hc' hN
  obtain ⟨K, hK, hωK⟩ := hω'.exists_pos
  obtain ⟨C, hC, h⟩ := equation7_5 (K := K + 1) ha hab (by positivity)
  have hα := alpha_pos hc hc'
  have hT := tendsto_treeSize_add_div hα.ne' (tendsto_alpha_ratio hc hN)
    (isLittleO_zero (fun n : ℕ => Real.log n) atTop)
  simp only [add_zero] at hT
  have hsq : Tendsto (fun n : ℕ => √n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => (1 / alpha c + 1) * (Real.log n / √n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / √x) atTop (𝓝 0) := by
      refine ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero).congr
        fun x => ?_
      rw [Real.sqrt_eq_rpow]
    simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul (1 / alpha c + 1)
  refine IsBigO.of_bound (C * (2 * alpha c) ^ (5 / 2 : ℝ)) ?_
  filter_upwards [hev, hωK.bound, hω.eventually_ge_atTop 1,
    hT.eventually (gt_mem_nhds (lt_add_one _)),
    hT.eventually (lt_mem_nhds (show 1 / (2 * alpha c) < 1 / alpha c by gcongr; linarith)),
    tendsto_log_nat_atTop.eventually_gt_atTop 0, hlog.eventually (gt_mem_nhds one_pos),
    hsq.eventually_gt_atTop 0, (tendsto_alpha_ratio hc hN).eventually (lt_mem_nhds hα)] with
    n ⟨haN, hNb, hNc, _⟩ h1 h2 h3 h4 h5 h6 h7 h8
  rw [div_lt_iff₀ h5] at h3
  rw [lt_div_iff₀ h5] at h4
  rw [mul_div_assoc', div_lt_one h7] at h6
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h7.le] at h1
  have h9 : 0 < 1 / (2 * alpha c) * Real.log n := by positivity
  have hz1 : 1 ≤ treeSize (alpha (N n / n)) n + ω n := by linarith
  have hn1 : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at h5
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h10 := h n (N n) hn1 hNc ((le_div_iff₀ hn0).2 haN) ((div_le_iff₀ hn0).2 hNb) _ hz1
    (Or.inr (Or.inr (by linarith)))
  rw [Real.norm_of_nonneg (prob_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
  refine h10.trans ?_
  have h11 : n * Real.exp (-(alpha (N n / n) * (treeSize (alpha (N n / n)) n + ω n))) =
      Real.log n ^ (5 / 2 : ℝ) * Real.exp (-(alpha (N n / n) * ω n)) := by
    rw [← exp_neg_mul_treeSize h8.ne' h5, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have h12 : Real.log n ^ (5 / 2 : ℝ) / (treeSize (alpha (N n / n)) n + ω n) ^ (5 / 2 : ℝ) ≤
      (2 * alpha c) ^ (5 / 2 : ℝ) := by
    rw [← Real.div_rpow h5.le (by linarith)]
    refine Real.rpow_le_rpow (div_nonneg h5.le (by linarith)) ?_ (by norm_num)
    rw [div_le_iff₀ (by linarith)]
    calc Real.log n = 2 * alpha c * (1 / (2 * alpha c) * Real.log n) := by field_simp
      _ ≤ _ := by gcongr; linarith
  rw [h11, mul_div_right_comm]
  calc C * (Real.log n ^ (5 / 2 : ℝ) / (treeSize (alpha (N n / n)) n + ω n) ^ (5 / 2 : ℝ) *
        Real.exp (-(alpha (N n / n) * ω n)))
      ≤ C * ((2 * alpha c) ^ (5 / 2 : ℝ) * Real.exp (-(alpha (N n / n) * ω n))) := by gcongr
    _ = _ := by ring

/-- **(7.7)** (`eq:7.7`). The mean number of isolated trees of order
`h = (1/α_n) (log n - (5/2) log log n) + l_n`, for `l_n = o(log n)`, is asymptotically
`(α^{5/2} / (2c √(2π))) e^{-α_n l_n}`.

Departure from the paper: the paper takes it from (2.18), which is a formula for a fixed order. Here
`h` tends to infinity with `n`, and the mean number is computed with an error that is uniform in the
order (`tendsto_mean_treeCount_mul_exp`). -/
theorem equation7_7 (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {h : ℕ → ℕ} {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =o[atTop] fun n : ℕ => Real.log n) :
    (fun n => mean n (N n) fun G => (treeCount (h n) G : ℝ)) ~[atTop] fun n =>
      alpha c ^ (5 / 2 : ℝ) / (2 * c * √(2 * Real.pi)) *
        Real.exp (-(alpha (N n / n) * l n)) := by
  have hα := alpha_pos hc hc'
  have h1 := tendsto_mean_treeCount_mul_exp hc hc' hN hh hl
  have h2 : 0 < alpha c ^ (5 / 2 : ℝ) / (2 * c * √(2 * Real.pi)) := by positivity
  refine isEquivalent_of_tendsto_one ?_
  have h3 := h1.div_const (alpha c ^ (5 / 2 : ℝ) / (2 * c * √(2 * Real.pi)))
  rw [div_self h2.ne'] at h3
  refine h3.congr fun n => ?_
  rw [Pi.div_apply, Real.exp_neg]
  field_simp

/-- **(7.8)** (`eq:7.8`). The variance of the number of these trees is of the order of the mean.
The covariances contribute a multiple of `(h²/n) M(τ_h)²`, which is small in comparison with
`M(τ_h)`. -/
theorem equation7_8 (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {h : ℕ → ℕ} {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =o[atTop] fun n : ℕ => Real.log n) :
    (fun n => variance n (N n) fun G => (treeCount (h n) G : ℝ)) =O[atTop] fun n =>
      mean n (N n) fun G => (treeCount (h n) G : ℝ) := by
  have hα := alpha_pos hc hc'
  obtain ⟨a, b, ha, ha1, hab, hev⟩ := exists_ratio_bounds hc hc' hN
  obtain ⟨C, hC, h1⟩ := abs_pairMean_sub_le ha b
  have h2 := tendsto_mean_treeCount_mul_exp hc hc' hN hh hl
  set q : ℝ := alpha c ^ (5 / 2 : ℝ) / (2 * c * √(2 * Real.pi)) with hq
  have hq0 : 0 < q := by positivity
  set K : ℝ := 1 / alpha c + 1 with hK
  have hK0 : 0 < K := by positivity
  have h3 : Tendsto (fun n : ℕ => 4 * K ^ 2 * (q + 1) *
      ((Real.log n / 2) ^ 2 * Real.exp (-(Real.log n / 2)))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_log_nat_atTop.atTop_div_const two_pos)).const_mul (4 * K ^ 2 * (q + 1))
  have h4 : Tendsto (fun n => alpha (N n / n) * l n / Real.log n) atTop (𝓝 0) := by
    have := (tendsto_alpha_ratio hc hN).mul hl.tendsto_div_nhds_zero
    rw [mul_zero] at this
    exact this.congr fun n => (mul_div_assoc _ _ _).symm
  have h5 := (tendsto_log_pow_div 2).const_mul (K ^ 2)
  rw [mul_zero] at h5
  refine IsBigO.of_bound (1 + C) ?_
  filter_upwards [hev, h2.eventually (gt_mem_nhds (lt_add_one q)),
    eventually_order_le hc hc' hN hh hl, h3.eventually (gt_mem_nhds one_pos),
    h4.eventually (lt_mem_nhds (by norm_num : (-(1 / 2) : ℝ) < 0)),
    h5.eventually (gt_mem_nhds one_pos),
    (tendsto_order_atTop hc hc' hN hh hl).eventually_ge_atTop 1,
    tendsto_log_nat_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0] with
    n ⟨haN, hNb, hNc, _⟩ g2 g3 g4 g5 g6 g7 g8 g9
  have hn0 : (0 : ℝ) < n := by exact_mod_cast g9
  have hM0 : 0 ≤ mean n (N n) fun G => (treeCount (h n) G : ℝ) :=
    mean_nonneg fun _ _ => Nat.cast_nonneg _
  have e1 : variance n (N n) (fun G => (treeCount (h n) G : ℝ)) =
      mean n (N n) (fun G => (treeCount (h n) G : ℝ)) + (pairMean n (N n) (h n) (h n) -
        mean n (N n) (fun G => (treeCount (h n) G : ℝ)) *
          mean n (N n) fun G => (treeCount (h n) G : ℝ)) := by
    simpa using variance_sum_treeCount hNc {h n} fun _ => 1
  have e2 : (h n : ℝ) * h n ≤ n := by
    rw [mul_div_assoc', div_lt_one hn0] at g6
    calc (h n : ℝ) * h n ≤ K * Real.log n * (K * Real.log n) := by gcongr
      _ = K ^ 2 * Real.log n ^ 2 := by ring
      _ ≤ n := g6.le
  have e3 := h1 n (N n) (h n) (h n) g7 g7 hNc haN hNb e2
  set M : ℝ := mean n (N n) fun G => (treeCount (h n) G : ℝ) with hM
  have e4 : (h n : ℝ) * h n / n * M ≤ 1 := by
    have f1 : M ≤ (q + 1) * Real.exp (Real.log n / 2) := by
      have f2 : M = M * Real.exp (alpha (N n / n) * l n) *
          Real.exp (-(alpha (N n / n) * l n)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [f2]
      rw [lt_div_iff₀ g8] at g5
      exact mul_le_mul g2.le (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
        (by positivity)
    have f3 : Real.exp (Real.log n / 2) / n = Real.exp (-(Real.log n / 2)) := by
      rw [div_eq_iff hn0.ne']
      nth_rewrite 3 [← Real.exp_log hn0]
      rw [← Real.exp_add]; congr 1; ring
    calc (h n : ℝ) * h n / n * M
        ≤ K * Real.log n * (K * Real.log n) / n * ((q + 1) * Real.exp (Real.log n / 2)) := by
          gcongr
      _ = K ^ 2 * Real.log n ^ 2 * (q + 1) * (Real.exp (Real.log n / 2) / n) := by ring
      _ = 4 * K ^ 2 * (q + 1) * ((Real.log n / 2) ^ 2 * Real.exp (-(Real.log n / 2))) := by
          rw [f3]; ring
      _ ≤ 1 := g4.le
  have e5 : |variance n (N n) fun G => (treeCount (h n) G : ℝ)| ≤ M + C * M := by
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hM0]
    refine add_le_add le_rfl (e3.trans ?_)
    calc C * ((h n : ℝ) * h n / n) * (M * M) = C * M * ((h n : ℝ) * h n / n * M) := by ring
      _ ≤ C * M * 1 := by gcongr
      _ = C * M := mul_one _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hM0]
  linarith

/-- **(7.9)** (`eq:7.9`), by the inequality of Chebyshev. The probability that there is no isolated
tree of order `h = (1/α_n) (log n - (5/2) log log n) + l_n` is `O(e^{α_n l_n})`. -/
theorem equation7_9 (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {h : ℕ → ℕ} {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =o[atTop] fun n : ℕ => Real.log n) :
    (fun n => prob n (N n) fun G => treeCount (h n) G = 0) =O[atTop] fun n =>
      Real.exp (alpha (N n / n) * l n) := by
  have hα := alpha_pos hc hc'
  set q : ℝ := alpha c ^ (5 / 2 : ℝ) / (2 * c * √(2 * Real.pi)) with hq
  have hq0 : 0 < q := by positivity
  have h1 : Tendsto (fun n => mean n (N n) (fun G => (treeCount (h n) G : ℝ)) *
      Real.exp (alpha (N n / n) * l n)) atTop (𝓝 q) := by
    have h2 := ((isEquivalent_iff_tendsto_one (Eventually.of_forall fun n => by positivity)).1
      (equation7_7 hc hc' hN hh hl)).mul_const q
    rw [one_mul] at h2
    refine h2.congr fun n => ?_
    rw [Pi.div_apply, ← hq, Real.exp_neg]
    field_simp
  obtain ⟨C, hC, h2⟩ := (equation7_8 hc hc' hN hh hl).exists_pos
  refine IsBigO.of_bound (2 * C / q) ?_
  filter_upwards [h1.eventually (lt_mem_nhds (half_lt_self hq0)), h2.bound] with n g1 g2
  set M : ℝ := mean n (N n) fun G => (treeCount (h n) G : ℝ) with hM
  have hE := Real.exp_pos (alpha (N n / n) * l n)
  have hM0 : 0 < M := pos_of_mul_pos_left ((half_pos hq0).trans g1) hE.le
  rw [Real.norm_of_nonneg hM0.le] at g2
  rw [Real.norm_of_nonneg (prob_nonneg _), Real.norm_of_nonneg hE.le]
  refine (prob_eq_zero_le _ hM0).trans ?_
  rw [div_le_iff₀ (by positivity)]
  calc variance n (N n) (fun G => (treeCount (h n) G : ℝ)) ≤ C * M :=
        (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at g2)
    _ = 2 * C / q * (q / 2) * M := by field_simp
    _ ≤ 2 * C / q * (M * Real.exp (alpha (N n / n) * l n)) * M := by gcongr
    _ = _ := by ring

/-- **(7.10)** (`eq:7.10`). `P(Δ_{n,N(n)} ≥ z₂) ≥ 1 - O(e^{-α_n ω_n})` for
`z₂ = (1/α_n) (log n - (5/2) log log n) - ω_n`, where `ω_n = o(log n)`.

Departure from the paper: the paper takes the isolated trees of order `z₂`, which need not be an
integer. Here their order is the least integer `h ≥ z₂`; then `h - z₂ < 1` changes the bound (7.9)
by a bounded factor only. -/
theorem equation7_10 (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ}
    (hω' : ω =o[atTop] fun n : ℕ => Real.log n) :
    (fun n => prob n (N n) fun G => ¬ treeSize (alpha (N n / n)) n - ω n ≤ greatestTree G) =O[atTop]
      fun n => Real.exp (-(alpha (N n / n) * ω n)) := by
  have hα := alpha_pos hc hc'
  have hT := tendsto_treeSize_add_div hα.ne' (tendsto_alpha_ratio hc hN) hω'.neg_left
  have hpos : ∀ᶠ n in atTop, 0 < treeSize (alpha (N n / n)) n - ω n := by
    filter_upwards [hT.eventually (lt_mem_nhds (one_div_pos.2 hα)),
      tendsto_log_nat_atTop.eventually_gt_atTop 0] with n h1 h2
    have := (lt_div_iff₀ h2).1 h1
    linarith
  -- the least integer that is not smaller than the bound
  set h : ℕ → ℕ := fun n => ⌈treeSize (alpha (N n / n)) n - ω n⌉₊ with hh
  set l : ℕ → ℝ := fun n => h n - treeSize (alpha (N n / n)) n with hl
  have hl1 : ∀ n, -ω n ≤ l n := fun n => by
    have := Nat.le_ceil (treeSize (alpha (N n / n)) n - ω n)
    simp only [hl, hh]; linarith
  have hl2 : ∀ᶠ n in atTop, l n ≤ -ω n + 1 := by
    filter_upwards [hpos] with n h1
    have := Nat.ceil_lt_add_one h1.le
    simp only [hl, hh]; linarith
  have hl3 : l =o[atTop] fun n : ℕ => Real.log n := by
    have h1 : (fun n => l n + ω n) =O[atTop] fun _ => (1 : ℝ) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [hl2] with n h2
      have := hl1 n
      rw [Real.norm_of_nonneg (by linarith), norm_one]; linarith
    have h2 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] fun n : ℕ => Real.log n :=
      (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_log_nat_atTop)))
    simpa using (h1.trans_isLittleO h2).sub hω'
  have h1 := equation7_9 hc hc' hN (h := h) (l := l)
    (Eventually.of_forall fun n => by simp only [hl]; ring) hl3
  have h2 : (fun n => prob n (N n) fun G =>
      ¬ treeSize (alpha (N n / n)) n - ω n ≤ greatestTree G) =O[atTop]
        fun n => prob n (N n) fun G => treeCount (h n) G = 0 := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (prob_nonneg _), Real.norm_of_nonneg (prob_nonneg _), one_mul]
    refine prob_mono fun G _ hG => ?_
    by_contra h3
    refine hG ((Nat.le_ceil _).trans ?_)
    exact_mod_cast le_greatestTree (Nat.pos_of_ne_zero h3)
  refine (h2.trans h1).trans (IsBigO.of_bound (Real.exp (alpha c + 1)) ?_)
  filter_upwards [hl2, (tendsto_alpha_ratio hc hN).eventually (lt_mem_nhds hα),
    (tendsto_alpha_ratio hc hN).eventually (gt_mem_nhds (lt_add_one _))] with n h3 h4 h5
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith

/-- **Theorem 7a** (`thm:7a:upper`), (7.1). Suppose `N(n) ~ cn` with `c > 0`, `c ≠ 1/2`, and let
`α_n = α(N(n)/n)`. If `ω_n` tends arbitrarily slowly to infinity, then the probability that the
greatest tree which is a component of `Γ_{n,N(n)}` has at least
`(1/α_n) (log n - (5/2) log log n) + ω_n` points tends to `0`. The paper has `α(c)` in the place of
`α_n`. A sequence `ω_n` that grows faster than `√n` is replaced by the smaller number
`min(ω_n, √n)`, to which (7.6) applies. -/
theorem theorem7a_upper (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G =>
      treeSize (alpha (N n / n)) n + ω n ≤ greatestTree G) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ => √n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => min (ω n) √n) atTop atTop :=
    tendsto_atTop.2 fun x => by
      filter_upwards [hω.eventually_ge_atTop x, hsq.eventually_ge_atTop x] with n g1 g2
      exact le_min g1 g2
  have h2 : (fun n : ℕ => min (ω n) √n) =O[atTop] fun n : ℕ => √n := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [h1.eventually_ge_atTop 0] with n h3
    rw [Real.norm_of_nonneg h3, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul]
    exact min_le_right _ _
  have h3 := (tendsto_alpha_ratio hc hN).pos_mul_atTop (alpha_pos hc hc') h1
  refine squeeze_zero (fun n => prob_nonneg _) (fun n => ?_)
    ((equation7_6 hc hc' hN h1 h2).trans_tendsto (Real.tendsto_exp_neg_atTop_nhds_zero.comp h3))
  refine prob_mono fun G _ hG => le_trans ?_ hG
  gcongr
  exact min_le_left _ _

/-- **Theorem 7a** (`thm:7a:lower`), (7.2). With the same assumptions, the probability that the
greatest tree has at least `(1/α_n) (log n - (5/2) log log n) - ω_n` points tends to `1`. The paper
has `α(c)` in the place of `α_n`. By (7.10) for the smaller number `min(ω_n, √(log n))`, which is
`o(log n)`. -/
theorem theorem7a_lower (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G =>
      treeSize (alpha (N n / n)) n - ω n ≤ greatestTree G) atTop (𝓝 1) := by
  have hsq : Tendsto (fun n : ℕ => √(Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_log_nat_atTop
  have h1 : Tendsto (fun n : ℕ => min (ω n) √(Real.log n)) atTop atTop :=
    tendsto_atTop.2 fun x => by
      filter_upwards [hω.eventually_ge_atTop x, hsq.eventually_ge_atTop x] with n g1 g2
      exact le_min g1 g2
  have h2 : (fun n : ℕ => min (ω n) √(Real.log n)) =o[atTop] fun n : ℕ => Real.log n := by
    have h3 : (fun n : ℕ => min (ω n) √(Real.log n)) =O[atTop] fun n : ℕ => √(Real.log n) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [h1.eventually_ge_atTop 0] with n h3
      rw [Real.norm_of_nonneg h3, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul]
      exact min_le_right _ _
    refine h3.trans_isLittleO ((isLittleO_iff_tendsto' ?_).2 ?_)
    · filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with n h4 h5
      exact absurd h5 h4.ne'
    · refine (tendsto_inv_atTop_zero.comp hsq).congr fun n => ?_
      rw [Function.comp_apply, Real.sqrt_div_self']
      simp
  have h3 := (tendsto_alpha_ratio hc hN).pos_mul_atTop (alpha_pos hc hc') h1
  refine tendsto_prob_one_of_not hN (squeeze_zero (fun n => prob_nonneg _) (fun n => ?_)
    ((equation7_10 hc hc' hN h2).trans_tendsto
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h3)))
  refine prob_mono fun G _ hG hG' => hG (le_trans ?_ hG')
  gcongr
  exact min_le_left _ _

/-- **Theorem 7a** (`thm:7a:printed`), with `α = 2c - 1 - log 2c` itself, when
`(N(n)/n - c) log n` is bounded. -/
theorem theorem7a_of_isBigO (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (hO : (fun n : ℕ => ((N n : ℝ) / n - c) * Real.log n) =O[atTop] fun _ => (1 : ℝ)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => treeSize (alpha c) n + ω n ≤ greatestTree G) atTop
        (𝓝 0) ∧
      Tendsto (fun n => prob n (N n) fun G => treeSize (alpha c) n - ω n ≤ greatestTree G) atTop
        (𝓝 1) := by
  obtain ⟨B, hB, h1⟩ := ((treeSize_sub_isBigO hc hc' hN).trans hO).exists_pos
  set D : ℕ → ℝ := fun n => treeSize (alpha c) n - treeSize (alpha (N n / n)) n with hD
  have h2 : ∀ᶠ n in atTop, |D n| ≤ B := by
    filter_upwards [h1.bound] with n h3
    simpa using h3
  have h3 : ∀ n, treeSize (alpha c) n = treeSize (alpha (N n / n)) n + D n := fun n => by
    simp only [hD]; ring
  constructor
  · have h4 : Tendsto (fun n => D n + ω n) atTop atTop := tendsto_atTop.2 fun x => by
      filter_upwards [h2, hω.eventually_ge_atTop (x + B)] with n h5 h6
      linarith [(abs_le.1 h5).1]
    simpa only [h3, add_assoc] using theorem7a_upper hc hc' hN h4
  · have h4 : Tendsto (fun n => ω n - D n) atTop atTop := tendsto_atTop.2 fun x => by
      filter_upwards [h2, hω.eventually_ge_atTop (x + B)] with n h5 h6
      linarith [(abs_le.1 h5).2]
    refine (theorem7a_lower hc hc' hN h4).congr fun n => ?_
    rw [h3 n, sub_sub_eq_add_sub, add_sub_right_comm]

/-- **Section 7** (`s7:remark`). If `c < 1/2`, the greatest tree which is a component is at the same
time the greatest component, with probability tending to `1`. -/
theorem greatestTree_eq_greatestComponent (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => greatestTree G = greatestComponent G) atTop (𝓝 1) := by
  have hα := alpha_pos hc hc'.ne
  have hsq : Tendsto (fun n : ℕ => √(Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_log_nat_atTop
  have h1 := theorem4c hc hc' hN hsq
  have h2 := theorem7a_lower hc hc'.ne hN hsq
  have hT := tendsto_treeSize_add_div hα.ne' (tendsto_alpha_ratio hc hN)
    (isLittleO_zero (fun n : ℕ => Real.log n) atTop)
  simp only [add_zero] at hT
  -- eventually the lower bound of the greatest tree is larger than the number of the other points
  have h3 : ∀ᶠ n : ℕ in atTop, √(Real.log n) < treeSize (alpha (N n / n)) n - √(Real.log n) := by
    filter_upwards [hT.eventually (lt_mem_nhds (half_lt_self (one_div_pos.2 hα))),
      hsq.eventually_gt_atTop (4 * alpha c), tendsto_log_nat_atTop.eventually_gt_atTop 0]
      with n g1 g2 g3
    have g4 := (lt_div_iff₀ g3).1 g1
    have g5 : 2 * √(Real.log n) < 1 / alpha c / 2 * Real.log n := by
      calc 2 * √(Real.log n) = 4 * alpha c * √(Real.log n) / (2 * alpha c) := by
            field_simp; ring
        _ < √(Real.log n) * √(Real.log n) / (2 * alpha c) := by gcongr
        _ = _ := by rw [Real.mul_self_sqrt g3.le]; field_simp
    linarith
  obtain ⟨a, b, _, _, _, hev⟩ := exists_ratio_bounds hc hc'.ne hN
  have h5 : Tendsto (fun n => (prob n (N n) fun G => ¬ (n : ℝ) - √(Real.log n) ≤ treePoints G) +
      prob n (N n) fun G => ¬ treeSize (alpha (N n / n)) n - √(Real.log n) ≤ greatestTree G) atTop
        (𝓝 0) := by
    have := (h1.const_sub 1).add (h2.const_sub 1)
    rw [sub_self, add_zero] at this
    refine this.congr' ?_
    filter_upwards [hev] with n ⟨_, _, h6, _⟩
    rw [prob_not h6, prob_not h6]
  refine tendsto_prob_one_of_not hN (squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _)
    ?_ h5)
  filter_upwards [h3] with n h6
  refine le_trans (prob_mono fun G _ hG => ?_) (prob_or_le _ _)
  by_contra h7
  rw [not_or, not_not, not_not] at h7
  refine hG (greatestTree_eq_greatestComponent_of_lt ?_)
  have : (n : ℝ) < treePoints G + greatestTree G := by linarith [h7.1, h7.2]
  exact_mod_cast this

/-- **Section 7** (`s7:infinite`). The factor `1/α` of `log n` becomes infinitely large when `c`
tends to `1/2`. -/
theorem tendsto_one_div_alpha : Tendsto (fun c => 1 / alpha c) (𝓝[≠] (1 / 2)) atTop := by
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_nhdsGT_zero.comp tendsto_alpha_half

/-- **Section 7** (`s7:conform`). For `c = (log n) / 2k` the number `(log n) / α` tends to `k`. -/
theorem tendsto_log_div_alpha {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => Real.log n / alpha (Real.log n / (2 * k))) atTop (𝓝 k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- `α = x - 1 - log x` for `x = (log n) / k`
  have h1 : Tendsto (fun x : ℝ => (k : ℝ) * (1 - 1 / x - Real.log x / x)⁻¹) atTop (𝓝 k) := by
    have h2 := (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)).sub
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).inv₀ (by norm_num)
    simpa using h2.const_mul (k : ℝ)
  refine (h1.comp (tendsto_log_nat_atTop.atTop_div_const hk0)).congr' ?_
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hn
  have h3 : alpha (Real.log n / (2 * k)) = Real.log n / k - 1 - Real.log (Real.log n / k) := by
    rw [alpha, show 2 * (Real.log n / (2 * k)) = Real.log n / k by field_simp]
  have h4 : 0 < Real.log n / k := by positivity
  rw [Function.comp_apply, h3]
  have h5 : Real.log n = k * (Real.log n / k) := by field_simp
  generalize Real.log n / k = x at h4 h5 ⊢
  have h6 : 1 - 1 / x - Real.log x / x = (x - 1 - Real.log x) / x := by field_simp
  rw [h6, inv_div, h5, mul_div_assoc]

/-- **Theorem 7b** (`thm:7b`). If `N(n) ~ cn` with `c > 0`, `c ≠ 1/2`, then the number of isolated
trees of order `h = (1/α_n) (log n - (5/2) log log n) + l_n`, where `l_n` is bounded, has for large
`n` approximately a Poisson distribution with mean value `λ = α^{5/2} e^{-α l_n} / (2c √(2π))`. The
paper has `α(c)` in the place of `α_n = α(N(n)/n)` in `h`. -/
theorem theorem7b (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {h : ℕ → ℕ} {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) (j : ℕ) :
    Tendsto (fun n => (prob n (N n) fun G => treeCount (h n) G = j) -
      (alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) / (2 * c * √(2 * Real.pi))) ^ j *
        Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
          (2 * c * √(2 * Real.pi)))) / j.factorial) atTop (𝓝 0) :=
  tendsto_prob_treeCount_large hc hc' hN hh hl (by simp) j

/-- **Theorem 7b** (`thm:7b:from`). The number of isolated trees of order at least `h` has for large
`n` approximately a Poisson distribution with mean value
`μ = α^{5/2} e^{-α l_n} / (2c √(2π) (1 - e^{-α}))`. The paper has `α(c)` in the place of
`α_n = α(N(n)/n)` in `h`. -/
theorem theorem7b_from (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {h : ℕ → ℕ} {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) (j : ℕ) :
    Tendsto (fun n => (prob n (N n) fun G => treeCountFrom (h n) G = j) -
      (alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
        (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c)))) ^ j *
        Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
          (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c))))) / j.factorial) atTop (𝓝 0) :=
  tendsto_prob_treeCountFrom_large hc hc' hN hh hl (by simp) j

/-- **Corollary** of Theorem 7b (`cor:7b`). The probability that `Γ_{n,N(n)}` does not contain an
isolated tree of order at least `h` is for large `n` approximately
`exp(-α^{5/2} e^{-α l_n} / (2c √(2π) (1 - e^{-α})))`. The paper has `α(c)` in the place of
`α_n = α(N(n)/n)` in `h`, and does not repeat the condition of Theorem 7b that `h` is an integer,
which is needed: for a fixed number `l` in the place of `l_n` the probability oscillates. -/
theorem corollary7b (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {h : ℕ → ℕ} {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) :
    Tendsto (fun n => (prob n (N n) fun G => ¬ h n ≤ greatestTree G) -
      Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
        (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c)))))) atTop (𝓝 0) := by
  have hlo : l =o[atTop] fun n : ℕ => Real.log n := hl.trans_isLittleO
    (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_log_nat_atTop)))
  refine (theorem7b_from hc hc' hN hh hl 0).congr' ?_
  filter_upwards [(tendsto_order_atTop hc hc' hN hh hlo).eventually_ge_atTop 1] with n hn
  rw [prob_congr fun G _ => not_le_greatestTree_iff hn G]
  simp

/-- The orders `h = (1/α) (log n - (5/2) log log n) + l_n` with `α = α(c)`, written with
`α_n = α(N(n)/n)`, when `(N(n)/n - c) log n` tends to `0`. -/
private theorem exists_shift (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (h0 : Tendsto (fun n : ℕ => ((N n : ℝ) / n - c) * Real.log n) atTop (𝓝 0)) {h : ℕ → ℕ}
    {l : ℕ → ℝ} (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha c) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) : ∃ l₁ : ℕ → ℝ,
      (∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l₁ n) ∧
        l₁ =O[atTop] (fun _ => (1 : ℝ)) ∧ Tendsto (fun n => l₁ n - l n) atTop (𝓝 0) := by
  have h1 := (treeSize_sub_isBigO hc hc' hN).trans_tendsto h0
  refine ⟨fun n => l n + (treeSize (alpha c) n - treeSize (alpha (N n / n)) n), ?_, ?_, ?_⟩
  · filter_upwards [hh] with n hn
    rw [hn]; ring
  · exact hl.add (h1.isBigO_one ℝ)
  · simpa using h1

/-- **Theorem 7b** (`thm:7b:printed`), with `α = 2c - 1 - log 2c` itself, when
`(N(n)/n - c) log n` tends to `0`. -/
theorem theorem7b_of_tendsto (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (h0 : Tendsto (fun n : ℕ => ((N n : ℝ) / n - c) * Real.log n) atTop (𝓝 0)) {h : ℕ → ℕ}
    {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha c) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) (j : ℕ) :
    Tendsto (fun n => (prob n (N n) fun G => treeCount (h n) G = j) -
      (alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) / (2 * c * √(2 * Real.pi))) ^ j *
        Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
          (2 * c * √(2 * Real.pi)))) / j.factorial) atTop (𝓝 0) := by
  obtain ⟨l₁, h1, h2, h3⟩ := exists_shift hc hc' hN h0 hh hl
  exact tendsto_prob_treeCount_large hc hc' hN h1 h2 h3 j

/-- **Theorem 7b** (`thm:7b:from:printed`), with `α = 2c - 1 - log 2c` itself, when
`(N(n)/n - c) log n` tends to `0`. -/
theorem theorem7b_from_of_tendsto (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (h0 : Tendsto (fun n : ℕ => ((N n : ℝ) / n - c) * Real.log n) atTop (𝓝 0)) {h : ℕ → ℕ}
    {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha c) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) (j : ℕ) :
    Tendsto (fun n => (prob n (N n) fun G => treeCountFrom (h n) G = j) -
      (alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
        (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c)))) ^ j *
        Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
          (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c))))) / j.factorial) atTop (𝓝 0) := by
  obtain ⟨l₁, h1, h2, h3⟩ := exists_shift hc hc' hN h0 hh hl
  exact tendsto_prob_treeCountFrom_large hc hc' hN h1 h2 h3 j

/-- **Corollary** of Theorem 7b (`cor:7b:printed`), with `α = 2c - 1 - log 2c` itself, when
`(N(n)/n - c) log n` tends to `0`. -/
theorem corollary7b_of_tendsto (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (h0 : Tendsto (fun n : ℕ => ((N n : ℝ) / n - c) * Real.log n) atTop (𝓝 0)) {h : ℕ → ℕ}
    {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha c) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) :
    Tendsto (fun n => (prob n (N n) fun G => ¬ h n ≤ greatestTree G) -
      Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
        (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c)))))) atTop (𝓝 0) := by
  obtain ⟨l₁, h1, h2, _⟩ := exists_shift hc hc' hN h0 hh hl
  have hlo : l₁ =o[atTop] fun n : ℕ => Real.log n := h2.trans_isLittleO
    (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_log_nat_atTop)))
  refine (theorem7b_from_of_tendsto hc hc' hN h0 hh hl 0).congr' ?_
  filter_upwards [(tendsto_order_atTop hc hc' hN h1 hlo).eventually_ge_atTop 1] with n hn
  rw [prob_congr fun G _ => not_le_greatestTree_iff hn G]
  simp

end Erdos1960
