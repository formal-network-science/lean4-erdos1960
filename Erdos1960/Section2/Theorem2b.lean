module

public import Erdos1960.Basic.PoissonNormal
public import Erdos1960.External.Jordan1939.Stirling
public import Erdos1960.Section2.CentralMoments
public import Erdos1960.Section2.Conditions
public import Erdos1960.Section2.Maximum
public import Erdos1960.Section2.MethodOfMoments
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Section 2: Theorem 2b

Between its two thresholds, the number of isolated trees of order `k` is asymptotically normal. Its
variance is asymptotically `s_k(2N/n)² M_{n,N}`. The factor `s_k²` tends to `1` when `N / n` tends
to infinity, and for `k ≥ 3` when `N / n` tends to `0`: there the theorem holds with the
normalization `√M_{n,N}` of the paper. When `N` is of the order of magnitude `n` the factor differs
from `1` in general, and the normalization is the true standard deviation. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics MeasureTheory

variable {k : ℕ}

/-- The factor `s_k(t)²` of the variance is positive for `t > 0`. -/
theorem varianceRatio_pos (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) : 0 < varianceRatio k t :=
  varianceRatio_pos_of_pos hk ht

/-- **Section 2** (`s2:equiv`). The conditions (2.19) and (2.20) are equivalent to the single
condition that `M_{n,N(n)}` tends to infinity. -/
theorem conditions_iff (hk : 2 ≤ k) (N : ℕ → ℕ) :
    Condition2_19 k N ∧ Condition2_20 k N ↔
      Tendsto (fun n => treeMean k n (N n)) atTop atTop :=
  tendsto_treeMean_iff hk N

/-- **Section 2** (`s2:equiv:one`). For `k = 1` the condition (2.20) alone is equivalent to the
condition that `M_{n,N(n)}` tends to infinity. -/
theorem condition_iff_one (N : ℕ → ℕ) :
    Condition2_20 1 N ↔ Tendsto (fun n => treeMean 1 n (N n)) atTop atTop :=
  tendsto_treeMean_one_iff N

/-- **Section 2** (`s2:equiv:mean`). `M(τ_k) ~ M_{n,N}`, when `N(n)` tends to infinity and is of
smaller order than `n^{3/2}`, as it is whenever `M_{n,N(n)}` tends to infinity. -/
theorem mean_treeCount_isEquivalent (hk : 1 ≤ k) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (h : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) :
    (fun n => mean n (N n) fun G => (treeCount k G : ℝ)) ~[atTop] fun n => treeMean k n (N n) := by
  obtain ⟨C, hC⟩ := equation2_18 hk
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- `N² / n³` tends to `0`
  have h1 : Tendsto (fun n => (N n : ℝ) ^ 2 / (n : ℝ) ^ 3) atTop (𝓝 0) := by
    have h2 := h.tendsto_div_nhds_zero.pow 2
    rw [zero_pow two_ne_zero] at h2
    refine h2.congr fun n => ?_
    rw [div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have h2 : Tendsto (fun n => error 1 n (N n)) atTop (𝓝 0) := by
    have h3 := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).add h1
    rw [add_zero] at h3
    refine h3.congr fun n => ?_
    simp [error]
  have H : TreeRegime k N atTop := ⟨hk, hn, fun _ => tendsto_natCast_atTop_atTop.comp hN, h1⟩
  have h4 : (fun n => mean n (N n) (fun G => (treeCount k G : ℝ)) - treeMean k n (N n))
      =O[atTop] fun n => error 1 n (N n) * treeMean k n (N n) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hN.eventually_gt_atTop 0, H.eventually_le_choose 0,
      h2.eventually_le_const one_pos] with n h5 h6 h7
    have h8 : 0 ≤ error 1 n (N n) := by unfold error; positivity
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg h8 (treeMean_nonneg _ _ _)), ← mul_assoc]
    exact hC n (N n) h5 (by simpa using h6.2.2) h7
  refine h4.trans_isLittleO ?_
  have h5 := ((isLittleO_one_iff ℝ).2 h2).mul_isBigO
    (isBigO_refl (fun n => treeMean k n (N n)) atTop)
  simpa using h5

/-- **(2.26)** (`eq:2.26`). The moments of the number of isolated trees of order `k`, with a bound
that depends only on `k`. -/
theorem equation2_26 (hk : 1 ≤ k) : ∃ C : ℝ, ∀ r n N : ℕ, 1 ≤ r → 0 < N → N ≤ n.choose 2 →
    error r n N ≤ 1 →
      |mean n N (fun G => (treeCount k G : ℝ) ^ r) -
        ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) * treeMean k n N ^ j| ≤
        C * error r n N *
          ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) * treeMean k n N ^ j := by
  obtain ⟨C, hC⟩ := equation2_16 hk
  refine ⟨|C|, fun r n N hr hN h he => ?_⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h; omega
    · exact hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hM := treeMean_nonneg k n N
  -- the `r`-th power sorted by the number of different trees, with (2.25) and (2.24)
  have h1 : mean n N (fun G => (treeCount k G : ℝ) ^ r) = ∑ j ∈ Finset.Icc 1 r,
      ((∑ h ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin j)) r) with ∀ i, 1 ≤ h i,
        Nat.multinomial Finset.univ h : ℕ) : ℝ) *
          mean n N fun G => ((treeCount k G).choose j : ℝ) := by
    simp only [← mean_const_mul]
    rw [← mean_sum]
    refine mean_congr fun G _ => ?_
    rw [External.Jordan1939.pow_eq_sum_stirlingSecond hr]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [External.Jordan1939.sum_multinomial, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; ring
  -- the main term of (2.16) is `M^j / j!`
  have h2 : ∀ j : ℕ, ((k : ℝ) ^ (k - 2) / k.factorial) ^ j * ((n : ℝ) ^ (k * j) / j.factorial) *
      (2 * N / (n : ℝ) ^ 2) ^ (j * (k - 1)) * Real.exp (-(2 * N * j * k / n)) =
        treeMean k n N ^ j / j.factorial := by
    intro j
    have h3 : Real.exp (-(2 * N * j * k / n)) = Real.exp (-(k * (2 * N / n))) ^ j := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have h4 : (n : ℝ) ^ k * (2 * N / (n : ℝ) ^ 2) ^ (k - 1) = n * (2 * N / n) ^ (k - 1) := by
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_sub_cancel_left, pow_add, pow_one, mul_assoc, ← mul_pow]
      congr 2
      field_simp
    rw [h3, pow_mul, mul_comm j (k - 1), pow_mul, treeMean, m]
    calc _ = ((k : ℝ) ^ (k - 2) / k.factorial * ((n : ℝ) ^ k * (2 * N / (n : ℝ) ^ 2) ^ (k - 1)) *
          Real.exp (-(k * (2 * N / n)))) ^ j / j.factorial := by
          rw [mul_pow, mul_pow, mul_pow]; ring
      _ = _ := by rw [h4]; ring
  have h3 : ∀ j : ℕ, (Nat.stirlingSecond r j : ℝ) * treeMean k n N ^ j =
      ((∑ h ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin j)) r) with ∀ i, 1 ≤ h i,
        Nat.multinomial Finset.univ h : ℕ) : ℝ) * (treeMean k n N ^ j / j.factorial) := by
    intro j
    rw [External.Jordan1939.sum_multinomial]
    push_cast
    field_simp
  simp only [h3]
  rw [h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [Finset.mem_Icc] at hj
  have h4 : error j n N ≤ error r n N := by
    unfold error
    have : (j : ℝ) ≤ r := by exact_mod_cast hj.2
    gcongr
  have h5 := hC j n N hN h (h4.trans he)
  rw [h2 j] at h5
  have h6 : 0 ≤ error j n N := by unfold error; positivity
  have h7 := h5.trans (show C * error j n N * (treeMean k n N ^ j / j.factorial) ≤
      |C| * error r n N * (treeMean k n N ^ j / j.factorial) by
    gcongr
    exact le_abs_self C)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_left_comm]
  exact mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg _)

/-- **Section 2** (`s2:poisson-normal`). The Poisson distribution approaches the normal distribution
when its mean value `λ` tends to infinity. -/
theorem tendsto_poisson_normal (x : ℝ) :
    Tendsto (fun a : ℝ => ∑' k : ℕ, if ((k : ℝ) - a) / √a < x then
      a ^ k * Real.exp (-a) / k.factorial else 0) atTop (𝓝 (Phi x)) :=
  Real.tendsto_poisson_cdf_normal x

/-- **(2.30)** (`eq:2.30`). The moments of the Poisson distribution, appropriately normalized, tend
to those of the normal distribution. -/
theorem equation2_30 (r : ℕ) :
    Tendsto (fun a : ℝ => 1 / a ^ ((r : ℝ) / 2) *
      ∑' k : ℕ, a ^ k * Real.exp (-a) / k.factorial * ((k : ℝ) - a) ^ r) atTop
      (𝓝 (1 / √(2 * Real.pi) * ∫ x : ℝ, x ^ r * Real.exp (-x ^ 2 / 2))) := by
  refine (tendsto_poissonCentralMoment r).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with a ha
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ha, one_div_mul_eq_div, poissonCentralMoment,
    div_eq_inv_mul, one_div]

/-- The conditions of Theorem 2b imply that `M_{n,N(n)}` tends to infinity, and that `N(n)² / n`
tends to infinity when `k ≤ 2`. -/
private theorem tendsto_of_conditions (hk : 1 ≤ k) {N : ℕ → ℕ}
    (h19 : (3 ≤ k ∧ Condition2_19 k N) ∨
      (k ≤ 2 ∧ Tendsto (fun n : ℕ => (N n : ℝ) / √n) atTop atTop))
    (h20 : Condition2_20 k N) :
    Tendsto (fun n => treeMean k n (N n)) atTop atTop ∧
      (k ≤ 2 → Tendsto (fun n => (N n : ℝ) ^ 2 / n) atTop atTop) := by
  rcases h19 with ⟨h3, h19⟩ | ⟨h2, h19⟩
  · exact ⟨(conditions_iff (by omega) N).1 ⟨h19, h20⟩, fun h => by omega⟩
  refine ⟨?_, fun _ => ?_⟩
  · obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · exact (condition_iff_one N).1 h20
    · refine (conditions_iff le_rfl N).1 ⟨?_, h20⟩
      refine tendsto_atTop_mono' atTop ?_ h19
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h4 : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
      norm_num
      exact div_le_self (Nat.cast_nonneg _) h4
  · refine (h19.atTop_mul_atTop₀ h19).congr fun n => ?_
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n), sq]

/-- **(2.29)** under the conditions that the argument uses: the mean value `M_{n,N(n)}` tends to
infinity, and so does `N(n)² / n` when `k ≤ 2`. The central moments about the exact mean value are
transferred to those about `M_{n,N}`, which differs from it by a bounded amount. -/
private theorem tendsto_normalized_moment (hk : 1 ≤ k) {N : ℕ → ℕ}
    (hM : Tendsto (fun n => treeMean k n (N n)) atTop atTop)
    (hs : k ≤ 2 → Tendsto (fun n => (N n : ℝ) ^ 2 / n) atTop atTop) (r : ℕ) :
    Tendsto (fun n => mean n (N n) fun G => (((treeCount k G : ℝ) - treeMean k n (N n)) /
      √(varianceRatio k (2 * N n / n) * treeMean k n (N n))) ^ r) atTop
      (𝓝 (normalMoment r)) := by
  have H : TreeRegime k N atTop := regime_of_tendsto hk le_rfl hM
  set s : ℕ → ℝ := fun n => √(varianceRatio k (2 * N n / n) * treeMean k n (N n)) with hsdef
  have hs1 : Tendsto s atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_varianceRatio_mul_treeMean hk hM hs)
  set δ : ℕ → ℝ := fun n => (treeMu k n (N n) 0 - treeMeanSeq k n (N n) 0) / s n with hδdef
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h1 := (H.diffOrder_treeMu_sub.isBigO 0).mul
      (isBigO_refl (fun n => (s n)⁻¹) atTop)
    refine (h1.trans_tendsto ?_).congr fun n => (div_eq_mul_inv _ _).symm
    simp only [one_mul]
    exact tendsto_inv_atTop_zero.comp hs1
  -- the binomial theorem
  have h2 : ∀ n, (mean n (N n) fun G => (((treeCount k G : ℝ) - treeMean k n (N n)) / s n) ^ r) =
      ∑ i ∈ Finset.range (r + 1),
        treeCentralMoment k n (N n) i 0 / s n ^ i * δ n ^ (r - i) * (r.choose i : ℝ) := by
    intro n
    have h3 : ∀ i : ℕ, treeCentralMoment k n (N n) i 0 / s n ^ i * δ n ^ (r - i) *
        (r.choose i : ℝ) = mean n (N n) fun G => (δ n ^ (r - i) * (r.choose i : ℝ) / s n ^ i) *
          ((treeCount k G : ℝ) - treeMu k n (N n) 0) ^ i := by
      intro i
      rw [mean_const_mul, show treeCentralMoment k n (N n) i 0 = mean n (N n) fun G =>
        ((treeCount k G : ℝ) - treeMu k n (N n) 0) ^ i from rfl]
      ring
    simp only [h3]
    rw [← mean_sum]
    refine mean_congr fun G _ => ?_
    have h4 : ((treeCount k G : ℝ) - treeMean k n (N n)) / s n =
        ((treeCount k G : ℝ) - treeMu k n (N n) 0) / s n + δ n := by
      simp only [hδdef, treeMeanSeq, mul_zero, Nat.sub_zero]
      ring
    rw [h4, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow]; ring
  refine Tendsto.congr (fun n => (h2 n).symm) ?_
  have h5 : Tendsto (fun n => ∑ i ∈ Finset.range (r + 1),
      treeCentralMoment k n (N n) i 0 / s n ^ i * δ n ^ (r - i) * (r.choose i : ℝ)) atTop
      (𝓝 (∑ i ∈ Finset.range (r + 1), normalMoment i * 0 ^ (r - i) * (r.choose i : ℝ))) :=
    tendsto_finsetSum _ fun i _ =>
      ((tendsto_treeCentralMoment hk hM hs i).mul (hδ.pow _)).mul_const _
  convert h5 using 2
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, Nat.sub_self]
  · simp
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [zero_pow (by omega), mul_zero, zero_mul]

/-- **Theorem 2b** under the conditions that the argument uses: the mean value `M_{n,N(n)}` tends to
infinity, and so does `N(n)² / n` when `k ≤ 2`. -/
private theorem tendsto_prob_normalized (hk : 1 ≤ k) {N : ℕ → ℕ}
    (hM : Tendsto (fun n => treeMean k n (N n)) atTop atTop)
    (hs : k ≤ 2 → Tendsto (fun n => (N n : ℝ) ^ 2 / n) atTop atTop) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G => ((treeCount k G : ℝ) - treeMean k n (N n)) /
      √(varianceRatio k (2 * N n / n) * treeMean k n (N n)) < x) atTop (𝓝 (Phi x)) := by
  have H : TreeRegime k N atTop := regime_of_tendsto hk le_rfl hM
  refine tendsto_prob_of_moments ?_ (tendsto_normalized_moment hk hM hs) x
  filter_upwards [H.eventually_le_choose 0] with n hn
  simpa using hn.2.2

/-- The normalization `√M_{n,N}` of the paper, when `s_k(2N / n)²` tends to a positive limit `L`:
the limit distribution is normal with the variance `L`. -/
private theorem tendsto_prob_of_varianceRatio (hk : 1 ≤ k) {N : ℕ → ℕ}
    (hM : Tendsto (fun n => treeMean k n (N n)) atTop atTop)
    (hs : k ≤ 2 → Tendsto (fun n => (N n : ℝ) ^ 2 / n) atTop atTop) {L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun n => varianceRatio k (2 * N n / n)) atTop (𝓝 L)) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G =>
      ((treeCount k G : ℝ) - treeMean k n (N n)) / √(treeMean k n (N n)) < x) atTop
      (𝓝 (Phi (x / √L))) := by
  have h1 : Tendsto (fun n => x / √(varianceRatio k (2 * N n / n))) atTop (𝓝 (x / √L)) :=
    tendsto_const_nhds.div ((Real.continuous_sqrt.tendsto L).comp h) (Real.sqrt_pos.2 hL).ne'
  refine (tendsto_prob_of_tendsto_arg (tendsto_prob_normalized hk hM hs) h1).congr' ?_
  filter_upwards [h.eventually_const_lt hL] with n hn
  refine prob_congr fun G _ => ?_
  rw [Real.sqrt_mul hn.le, mul_comm (√_), ← div_div, div_lt_div_iff_of_pos_right
    (Real.sqrt_pos.2 hn)]

/-- When `N(n) ~ cn`, the mean value `M_{n,N(n)}` is asymptotically `m_k(2c) n`. -/
private theorem linear_regime (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => treeMean k n (N n)) atTop atTop ∧
      Tendsto (fun n => (N n : ℝ) ^ 2 / n) atTop atTop ∧
      Tendsto (fun n => varianceRatio k (2 * N n / n)) atTop (𝓝 (varianceRatio k (2 * c))) ∧
      Tendsto (fun n => m k (2 * N n / n)) atTop (𝓝 (m k (2 * c))) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n => 2 * (N n : ℝ) / n) atTop (𝓝 (2 * c)) :=
    (hN.const_mul 2).congr fun n => by ring
  have hm : Continuous (m k) := by unfold m; fun_prop
  have h2 : Tendsto (fun n => m k (2 * N n / n)) atTop (𝓝 (m k (2 * c))) :=
    (hm.tendsto _).comp h1
  have h3 : 0 < m k (2 * c) := by unfold m; positivity
  refine ⟨hn.atTop_mul_pos h3 h2, ?_,
    (continuousAt_varianceRatio (by positivity)).tendsto.comp h1, h2⟩
  refine (hn.atTop_mul_pos (show 0 < c ^ 2 by positivity) (hN.pow 2)).congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with n hn
  field_simp

/-- **Section 2** (`thm:2b:variance`). The variance of the number of isolated trees of order `k`
when `N ~ cn`. -/
theorem tendsto_variance_treeCount (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => variance n (N n) (fun G => (treeCount k G : ℝ)) / n) atTop
      (𝓝 (m k (2 * c) * varianceRatio k (2 * c))) := by
  obtain ⟨hM, hs, h1, h2⟩ := linear_regime hk hc hN
  have h3 := tendsto_treeCentralMoment hk hM (fun _ => hs) 2
  have h4 : normalMoment 2 = 1 := by simp [normalMoment_add_two, normalMoment_zero]
  rw [h4] at h3
  have h5 := h3.mul (h2.mul h1)
  rw [one_mul] at h5
  refine h5.congr' ?_
  filter_upwards [(tendsto_varianceRatio_mul_treeMean hk hM fun _ => hs).eventually_gt_atTop 0,
    eventually_gt_atTop 0] with n hn hn0
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have h6 : m k (2 * N n / n) * varianceRatio k (2 * N n / n) =
      varianceRatio k (2 * N n / n) * treeMean k n (N n) / n := by
    rw [treeMean]; field_simp
  rw [variance_treeCount, Real.sq_sqrt hn.le, h6, div_mul_div_cancel₀ hn.ne']

/-- **(2.29)** (`eq:2.29`). The moments of the normalized number of isolated trees of order `k` tend
to those of the normal distribution. The paper prints the normalization `√M_{n,N}` and the moments
of the Poisson distribution with a relative error `O(r² N / n²)`, which is false when `N` is of the
order of magnitude `n`.

Departure from the paper: the paper expands the power `(τ_k - M_{n,N})^r`, puts in (2.26) and
(2.28), and keeps the relative error of the moments. In this sum the terms of the order
`M_{n,N}^r` cancel and only `M_{n,N}^{r/2}` remains, so that a relative error of the single terms
does not give a relative error of the sum, and the factor `s_k` is lost. Here the exact binomial
moments behind (2.16) give a recursion for the central moments,
`Erdos1960.treeCentralMoment_succ`, whose data are the mean numbers of isolated trees that remain
when isolated trees of order `k` are taken away one after the other. The Poisson distribution
satisfies the same recursion with a constant mean value. The finite differences of (2.22) bound
those of the mean numbers, and `s_k² - 1` is the limit of the first difference; the recursion
then gives the moments of the normal distribution. -/
theorem equation2_29 (hk : 1 ≤ k) {N : ℕ → ℕ}
    (h19 : (3 ≤ k ∧ Condition2_19 k N) ∨
      (k ≤ 2 ∧ Tendsto (fun n : ℕ => (N n : ℝ) / √n) atTop atTop))
    (h20 : Condition2_20 k N) (r : ℕ) :
    Tendsto (fun n => mean n (N n) fun G => (((treeCount k G : ℝ) - treeMean k n (N n)) /
      √(varianceRatio k (2 * N n / n) * treeMean k n (N n))) ^ r) atTop
      (𝓝 (1 / √(2 * Real.pi) * ∫ x : ℝ, x ^ r * Real.exp (-x ^ 2 / 2))) := by
  obtain ⟨hM, hs⟩ := tendsto_of_conditions hk h19 h20
  exact tendsto_normalized_moment hk hM hs r

/-- **Theorem 2b** (`thm:2b`). If (2.19) and (2.20) hold, then the number `τ_k` of isolated trees of
order `k` in `Γ_{n,N(n)}` is asymptotically normal, with the mean value `M_{n,N}` of (2.22) and the
variance `s_k(2N/n)² M_{n,N}`. The paper normalizes by `√M_{n,N}`, without the factor `s_k`. For
`k = 1` and `k = 2` the condition (2.19) is replaced by `N(n) / √n → ∞`: at `N(n) ~ c√n` the limit
is not normal. -/
theorem theorem2b (hk : 1 ≤ k) {N : ℕ → ℕ}
    (h19 : (3 ≤ k ∧ Condition2_19 k N) ∨
      (k ≤ 2 ∧ Tendsto (fun n : ℕ => (N n : ℝ) / √n) atTop atTop))
    (h20 : Condition2_20 k N) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G => ((treeCount k G : ℝ) - treeMean k n (N n)) /
      √(varianceRatio k (2 * N n / n) * treeMean k n (N n)) < x) atTop (𝓝 (Phi x)) := by
  have H : TreeRegime k N atTop := regime_of_tendsto hk le_rfl (tendsto_of_conditions hk h19 h20).1
  refine tendsto_prob_of_moments ?_ (fun r => equation2_29 hk h19 h20 r) x
  filter_upwards [H.eventually_le_choose 0] with n hn
  simpa using hn.2.2

/-- **Theorem 2b** (`thm:2b:sparse`), with the normalization of the paper, when `N(n) / n` tends to
`0` and `k ≥ 3`. -/
theorem theorem2b_sparse (hk : 3 ≤ k) {N : ℕ → ℕ} (h19 : Condition2_19 k N)
    (h0 : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G =>
      ((treeCount k G : ℝ) - treeMean k n (N n)) / √(treeMean k n (N n)) < x) atTop
      (𝓝 (Phi x)) := by
  have hk1 : 1 ≤ k := by omega
  have h20 : Condition2_20 k N := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hL := Real.tendsto_log_atTop.comp hn
    have h1 : Tendsto (fun n : ℕ => (N n : ℝ) / n - 1 / (2 * k) * Real.log n) atTop atBot :=
      h0.add_atBot (tendsto_neg_atTop_atBot.comp
        (hL.const_mul_atTop (show (0 : ℝ) < 1 / (2 * k) by positivity)))
    refine tendsto_atBot_mono' atTop ?_ h1
    filter_upwards [hL.eventually_ge_atTop 1, eventually_gt_atTop 0] with n h2 h3
    have h4 : (n : ℝ) ≠ 0 := by exact_mod_cast h3.ne'
    have h5 : 0 ≤ (k - 1 : ℝ) / (2 * k) * Real.log (Real.log n) :=
      mul_nonneg (div_nonneg (sub_nonneg.2 (by exact_mod_cast hk1)) (by positivity))
        (Real.log_nonneg h2)
    have h6 : (N n - 1 / (2 * k) * n * Real.log n -
        (k - 1 : ℝ) / (2 * k) * n * Real.log (Real.log n)) / n = (N n : ℝ) / n -
          1 / (2 * k) * Real.log n - (k - 1 : ℝ) / (2 * k) * Real.log (Real.log n) := by
      field_simp
    rw [h6]
    linarith
  have hM := (conditions_iff (by omega) N).1 ⟨h19, h20⟩
  have H : TreeRegime k N atTop := regime_of_tendsto hk1 le_rfl hM
  have h1 : Tendsto (fun n => 2 * (N n : ℝ) / n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa [mul_div_assoc] using h0.const_mul 2, ?_⟩
    filter_upwards [H.eventually_pos, (H.edges (by omega)).eventually_gt_atTop 0] with n h2 h3
    exact div_pos (by linarith) (by exact_mod_cast h2)
  have h2 := tendsto_prob_of_varianceRatio hk1 hM (fun h => by omega) one_pos
    ((tendsto_varianceRatio_zero hk).comp h1) x
  simpa using h2

/-- **Theorem 2b** (`thm:2b:dense`), with the normalization of the paper, when `N(n) / n` tends to
infinity. -/
theorem theorem2b_dense (hk : 1 ≤ k) {N : ℕ → ℕ} (h20 : Condition2_20 k N)
    (hinf : Tendsto (fun n => (N n : ℝ) / n) atTop atTop) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G =>
      ((treeCount k G : ℝ) - treeMean k n (N n)) / √(treeMean k n (N n)) < x) atTop
      (𝓝 (Phi x)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n => (N n : ℝ) ^ 2 / n) atTop atTop := by
    refine ((hinf.atTop_mul_atTop₀ hinf).atTop_mul_atTop₀ hn).congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with n hn
    field_simp
  have hM : Tendsto (fun n => treeMean k n (N n)) atTop atTop := by
    rcases Nat.lt_or_ge 1 k with h | h
    · refine (conditions_iff h N).1 ⟨?_, h20⟩
      refine tendsto_atTop_mono' atTop ?_ hinf
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast h
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
      calc (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1)) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn' ((div_le_one (by linarith)).2 (by linarith))
        _ = n := Real.rpow_one _
    · obtain rfl : k = 1 := by omega
      exact (condition_iff_one N).1 h20
  have h1 : Tendsto (fun n => 2 * (N n : ℝ) / n) atTop atTop :=
    (hinf.const_mul_atTop two_pos).congr fun n => by ring
  have h2 := tendsto_prob_of_varianceRatio hk hM (fun _ => hs) one_pos
    ((tendsto_varianceRatio_atTop hk).comp h1) x
  simpa using h2

/-- **Theorem 2b** (`thm:2b:linear`), with the normalization of the paper, when `N(n) ~ cn`: the
limit is a normal distribution whose variance is `s_k(2c)²`. -/
theorem theorem2b_linear (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G =>
      ((treeCount k G : ℝ) - treeMean k n (N n)) / √(treeMean k n (N n)) < x) atTop
      (𝓝 (Phi (x / √(varianceRatio k (2 * c))))) := by
  obtain ⟨hM, hs, h1, -⟩ := linear_regime hk hc hN
  exact tendsto_prob_of_varianceRatio hk hM (fun _ => hs)
    (varianceRatio_pos hk (by positivity)) h1 x

end Erdos1960
