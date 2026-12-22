module

public import Erdos1960.External.Jordan1939.Stirling
public import GraphEnumeration.ForMathlib.PoissonNormal
public import Erdos1960.Section2.Conditions
public import Erdos1960.Section2.Maximum
public import Erdos1960.Section2.MethodOfMoments
public import Erdos1960.Section2.MomentLimits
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
open scoped fwdDiff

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
smaller order than `n^{3/2}`. For `k ≥ 2` both hold whenever `M_{n,N(n)}` tends to infinity. For
`k = 1` the second holds then, but `N(n)` need not tend to infinity: `M_{n,0} = n`. -/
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

/-- The moments of the number of isolated trees of order `k`, sorted by the number `j` of the
different trees in the product `ε(S_1) ⋯ ε(S_r)`: the exact form of the formula before (2.24), by
(2.25) and (2.24). -/
theorem mean_treeCount_pow {r : ℕ} (hr : 1 ≤ r) (k n N : ℕ) :
    mean n N (fun G => (treeCount k G : ℝ) ^ r) = ∑ j ∈ Finset.Icc 1 r,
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

/-- **(2.26)** (`eq:2.26`). The moments of the number of isolated trees of order `k`, with a bound
that depends only on `k`. The remainder is `error r n N = r² (1/N + N²/n³)`, as in (2.16), in place
of the printed `O(r² N / n²)`, which is too small already for `r = 1`, where the formula is
(2.18). -/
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
  rw [mean_treeCount_pow hr, ← Finset.sum_sub_distrib, Finset.mul_sum]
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
to those of the normal distribution. The paper prints the sum from `k = 1`; the term of `k = 0`
belongs to the moment, and it tends to `0`. -/
theorem equation2_30 (r : ℕ) :
    Tendsto (fun a : ℝ => 1 / a ^ ((r : ℝ) / 2) *
      ∑' k : ℕ, a ^ k * Real.exp (-a) / k.factorial * ((k : ℝ) - a) ^ r) atTop
      (𝓝 (1 / √(2 * Real.pi) * ∫ x : ℝ, x ^ r * Real.exp (-x ^ 2 / 2))) := by
  refine (tendsto_poissonCentralMoment r).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with a ha
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ha, one_div_mul_eq_div, poissonCentralMoment,
    div_eq_inv_mul, one_div]

/-! ### The formula (2.29) -/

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

/-- The mean value `M_{n,N}` of (2.22) differs from the mean number of isolated trees by a bounded
amount, when `s_k²` has a positive limit: this is (2.26) for `r = 1`, since `M_{n,N}` times the
relative error is bounded there. -/
private theorem isBigO_treeMu_sub_treeMean {N : ℕ → ℕ} {l : Filter ℕ} (H : TreeRegime k N l)
    (hN : ∀ᶠ n in l, 0 < N n) (hM : Tendsto (fun n => treeMean k n (N n)) l atTop)
    {L : ℝ} (hL : 0 < L) (h : Tendsto (fun n => varianceRatio k (2 * N n / n)) l (𝓝 L)) :
    (fun n => treeMu k n (N n) 0 - treeMean k n (N n)) =O[l] fun _ => (1 : ℝ) := by
  obtain ⟨C, hC⟩ := equation2_26 H.pos
  have h1 := H.isBigO_error_mul_treeMean hN hL h
  have h2 : ∀ᶠ n in l, error 1 n (N n) ≤ 1 := by
    obtain ⟨B, hB⟩ := h1.bound
    filter_upwards [hB, hM.eventually_ge_atTop (max B 1)] with n hn hn'
    have h3 : 0 < treeMean k n (N n) := one_pos.trans_le ((le_max_right _ _).trans hn')
    rw [Real.norm_of_nonneg (mul_nonneg (error_nonneg _ _ _) h3.le), norm_one, mul_one] at hn
    by_contra h4
    rw [not_le] at h4
    have h5 := (le_max_left B 1).trans hn'
    nlinarith
  refine (IsBigO.of_bound |C| ?_).trans h1
  filter_upwards [hN, h2, H.eventually_le_choose 0] with n h3 h4 h5
  have h6 := hC 1 n (N n) le_rfl h3 (by simpa using h5.2.2) h4
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.stirlingSecond_self, Nat.cast_one, one_mul,
    pow_one] at h6
  have h7 := mul_nonneg (error_nonneg 1 n (N n)) (treeMean_nonneg k n (N n))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg h7, treeMu, mul_zero, mul_zero, Nat.sub_zero,
    Nat.sub_zero]
  refine h6.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_abs_self C) h7

/-- The formula (2.29) with its whole error term. The power `(τ_k - M)^r` with `M = M_{n,N}` is
expanded, the moments of `τ_k` are put in by the exact form of (2.26), in which the factorial
moments are `F(j) M^j`, and (2.28) gives the moments of the Poisson distribution. The term with
`d = 0` is the printed main term of (2.29), times `M^{r/2}`; the terms with `d ≥ 1` have the finite
differences of `F` at `0`, which vanish when `F = 1`. -/
theorem mean_treeCount_sub_pow {n N : ℕ} (hM : treeMean k n N ≠ 0) (r : ℕ) :
    mean n N (fun G => ((treeCount k G : ℝ) - treeMean k n N) ^ r) =
      ∑ d ∈ Finset.range (r + 1), Δ_[1]^[d] (factorialRatio k n N) 0 / d.factorial *
        (treeMean k n N ^ d * poissonMean (treeMean k n N)
          (Δ_[1]^[d] fun x : ℕ => ((x : ℝ) - treeMean k n N) ^ r)) := by
  rw [← sum_choose_mul_sum_stirlingSecond]
  have h1 : ∀ i : ℕ, mean n N (fun G => (treeCount k G : ℝ) ^ i) =
      ∑ j ∈ Finset.range (i + 1), (Nat.stirlingSecond i j : ℝ) *
        (factorialRatio k n N j * treeMean k n N ^ j) := by
    intro i
    have h2 : ∀ j, factorialRatio k n N j * treeMean k n N ^ j =
        j.factorial * mean n N (fun G => ((treeCount k G).choose j : ℝ)) := fun j => by
      rw [factorialRatio, div_mul_cancel₀ _ (pow_ne_zero _ hM)]
    simp only [h2]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    rw [mean_treeCount_pow hi]
    refine Finset.sum_subset_zero_on_sdiff (fun j hj => ?_) (fun j hj => ?_) fun j _ => ?_
    · simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    · simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_range] at hj
      obtain rfl : j = 0 := by omega
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hi
      rw [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul]
    · rw [External.Jordan1939.sum_multinomial]
      push_cast; ring
  simp only [← h1, ← mean_const_mul]
  rw [← mean_sum]
  refine mean_congr fun G _ => ?_
  rw [sub_eq_add_neg, add_pow]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The moments of the differences `Δ^d (x - λ)^r` for the Poisson distribution, normalized: by
(2.30) only the term `r (r - 1) ⋯ (r - d + 1) (x - λ)^{r-d}` of the difference contributes to the
limit. -/
theorem tendsto_poissonMean_fwdDiff {d r : ℕ} (hd : d ≤ r) :
    Tendsto (fun a : ℝ => poissonMean a (Δ_[1]^[d] fun x : ℕ => ((x : ℝ) - a) ^ r) / √a ^ (r - d))
      atTop (𝓝 (d.factorial * r.choose d * normalMoment (r - d))) := by
  -- the difference in terms of the powers of `x - a`
  have h1 : ∀ (a : ℝ) (x : ℕ), Δ_[1]^[d] (fun x : ℕ => ((x : ℝ) - a) ^ r) x =
      ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) *
        (d.factorial * Nat.stirlingSecond (r - i) d) * ((x : ℝ) - a) ^ i := by
    intro a x
    have h2 : (fun y : ℕ => (((y + x : ℕ) : ℝ) - a) ^ r) = ∑ i ∈ Finset.range (r + 1),
        ((r.choose i : ℝ) * ((x : ℝ) - a) ^ i) • fun y : ℕ => (y : ℝ) ^ (r - i) := by
      funext y
      rw [Finset.sum_apply, show ((y + x : ℕ) : ℝ) - a = ((x : ℝ) - a) + y by push_cast; ring,
        add_pow]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    have h3 := fwdDiff_iter_comp_add 1 (fun x : ℕ => ((x : ℝ) - a) ^ r) x d 0
    rw [zero_add, h2, fwdDiff_iter_finsetSum, Finset.sum_apply] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul,
      External.Jordan1939.fwdDiff_iter_pow_zero]
    ring
  have h2 : ∀ a : ℝ, poissonMean a (Δ_[1]^[d] fun x : ℕ => ((x : ℝ) - a) ^ r) =
      ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) *
        (d.factorial * Nat.stirlingSecond (r - i) d) *
          ∑' x : ℕ, a ^ x * Real.exp (-a) / x.factorial * ((x : ℝ) - a) ^ i := by
    intro a
    simp only [poissonMean, h1, Finset.mul_sum, ← tsum_mul_left]
    rw [Summable.tsum_finsetSum fun i _ => ?_]
    · exact Finset.sum_congr rfl fun i _ => tsum_congr fun x => by ring
    · have h3 := (summable_poisson_mul_pow a i (-a)).mul_left
        ((r.choose i : ℝ) * (d.factorial * Nat.stirlingSecond (r - i) d))
      exact h3.congr fun x => by rw [← sub_eq_add_neg]; ring
  have h3 : Tendsto (fun a : ℝ => ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) *
      (d.factorial * Nat.stirlingSecond (r - i) d) *
        ((∑' x : ℕ, a ^ x * Real.exp (-a) / x.factorial * ((x : ℝ) - a) ^ i) / √a ^ (r - d))) atTop
      (𝓝 (∑ i ∈ Finset.range (r + 1), if i = r - d then
        d.factorial * r.choose d * normalMoment (r - d) else 0)) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    have hi : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h4 : Tendsto (fun a : ℝ => (∑' x : ℕ, a ^ x * Real.exp (-a) / x.factorial *
        ((x : ℝ) - a) ^ i) / √a ^ i) atTop (𝓝 (normalMoment i)) := by
      refine (equation2_30 i).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with a ha
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ha, one_div_mul_eq_div]
      congr 2; ring
    rcases lt_trichotomy i (r - d) with h5 | h5 | h5
    · -- a lower power of `x - a`
      rw [ite_eq_right h5.ne]
      have h6 : Tendsto (fun a : ℝ => (√a)⁻¹ ^ (r - d - i)) atTop (𝓝 0) := by
        have := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).pow (r - d - i)
        rwa [zero_pow (by omega)] at this
      have h7 := (h4.mul h6).const_mul
        ((r.choose i : ℝ) * (d.factorial * Nat.stirlingSecond (r - i) d))
      rw [mul_zero, mul_zero] at h7
      refine h7.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with a ha
      have h8 : √a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
      have h9 : √a ^ (r - d) = √a ^ i * √a ^ (r - d - i) := by
        rw [← pow_add]; congr 1; omega
      generalize ∑' x : ℕ, a ^ x * Real.exp (-a) / x.factorial * ((x : ℝ) - a) ^ i = S
      rw [h9, inv_pow]
      field_simp
    · subst h5
      rw [ite_eq_left rfl, show r - (r - d) = d by omega, Nat.stirlingSecond_self,
        Nat.choose_symm hd]
      have h7 := h4.const_mul ((r.choose d : ℝ) * (d.factorial * (1 : ℕ)))
      rw [show (d.factorial * r.choose d * normalMoment (r - d) : ℝ) =
        r.choose d * (d.factorial * (1 : ℕ)) * normalMoment (r - d) by push_cast; ring]
      exact h7
    · rw [ite_eq_right h5.ne', Nat.stirlingSecond_eq_zero_of_lt (show r - i < d by omega)]
      simp
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))] at h3
  refine h3.congr fun a => ?_
  rw [h2, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **(2.29)** with the normalization `√M_{n,N}` of the paper, when `s_k²` has a positive limit `L`:
the moments of the normalized number of isolated trees tend to those of the normal distribution with
the variance `L`. In the sum of `Erdos1960.mean_treeCount_sub_pow`, the term of the order `d` tends
to `binom(r, d)` times the `d`-th number of `Erdos1960.varianceMoment` for the variance `L - 1`,
times the moment of the order `r - d` of the normal distribution, by (2.30). -/
theorem TreeRegime.tendsto_moment_of_varianceRatio {N : ℕ → ℕ} {l : Filter ℕ}
    (H : TreeRegime k N l) (hN : ∀ᶠ n in l, 0 < N n)
    (hM : Tendsto (fun n => treeMean k n (N n)) l atTop) {L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun n => varianceRatio k (2 * N n / n)) l (𝓝 L)) (r : ℕ) :
    Tendsto (fun n => mean n (N n) fun G =>
      (((treeCount k G : ℝ) - treeMean k n (N n)) / √(treeMean k n (N n))) ^ r) l
      (𝓝 (√L ^ r * normalMoment r)) := by
  have h0 := isBigO_treeMu_sub_treeMean H hN hM hL h
  have h1 : Tendsto (fun n => ∑ d ∈ Finset.range (r + 1), 1 / (d.factorial : ℝ) *
      (√(treeMean k n (N n)) ^ d * Δ_[1]^[d] (factorialRatio k n (N n)) 0) *
        (poissonMean (treeMean k n (N n))
          (Δ_[1]^[d] fun x : ℕ => ((x : ℝ) - treeMean k n (N n)) ^ r) /
            √(treeMean k n (N n)) ^ (r - d))) l
      (𝓝 (∑ d ∈ Finset.range (r + 1), 1 / (d.factorial : ℝ) * varianceMoment (L - 1) d *
        (d.factorial * r.choose d * normalMoment (r - d)))) :=
    tendsto_finsetSum _ fun d hd =>
      ((H.tendsto_fwdDiff_factorialRatio hN hM h0 h d).const_mul _).mul
        ((tendsto_poissonMean_fwdDiff (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))).comp hM)
  -- the variances `L - 1` and `1` are added
  have h2 : ∑ d ∈ Finset.range (r + 1), 1 / (d.factorial : ℝ) * varianceMoment (L - 1) d *
      (d.factorial * r.choose d * normalMoment (r - d)) = √L ^ r * normalMoment r := by
    rw [← varianceMoment_eq hL.le, ← sub_add_cancel L 1, ← sum_choose_mul_varianceMoment,
      sub_add_cancel]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h3 : (d.factorial : ℝ) ≠ 0 := by positivity
    rw [varianceMoment_eq zero_le_one, Real.sqrt_one, one_pow, one_mul]
    field_simp
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [hM.eventually_gt_atTop 0] with n h3
  have h5 : √(treeMean k n (N n)) ≠ 0 := (Real.sqrt_pos.2 h3).ne'
  have h6 : mean n (N n) (fun G => (((treeCount k G : ℝ) - treeMean k n (N n)) /
      √(treeMean k n (N n))) ^ r) = 1 / √(treeMean k n (N n)) ^ r *
        mean n (N n) fun G => ((treeCount k G : ℝ) - treeMean k n (N n)) ^ r := by
    rw [← mean_const_mul]
    exact mean_congr fun G _ => by rw [div_pow]; ring
  rw [h6, mean_treeCount_sub_pow h3.ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd : d ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
  have h7 : √(treeMean k n (N n)) ^ r =
      √(treeMean k n (N n)) ^ d * √(treeMean k n (N n)) ^ (r - d) := by
    rw [← pow_add, Nat.add_sub_cancel' hd]
  have h8 : treeMean k n (N n) ^ d = √(treeMean k n (N n)) ^ d * √(treeMean k n (N n)) ^ d := by
    rw [← mul_pow, Real.mul_self_sqrt h3.le]
  rw [h7, h8]
  field_simp

/-- **(2.29)** from the recursion of the central moments, when the variance tends to infinity and
the finite differences of the mean values are small against `s_k²`. The central moments about the
exact mean value are transferred to those about `M_{n,N}`, which differs from it by a bounded
amount. -/
private theorem tendsto_moment_of_recursion {N : ℕ → ℕ} {l : Filter ℕ} (H : TreeRegime k N l)
    (hN : ∀ᶠ n in l, 0 < N n) (hM : Tendsto (fun n => treeMean k n (N n)) l atTop)
    (hV : VarianceRegime k N l) (r : ℕ) :
    Tendsto (fun n => mean n (N n) fun G => (((treeCount k G : ℝ) - treeMean k n (N n)) /
      √(varianceRatio k (2 * N n / n) * treeMean k n (N n))) ^ r) l (𝓝 (normalMoment r)) := by
  set s : ℕ → ℝ := fun n => √(varianceRatio k (2 * N n / n) * treeMean k n (N n)) with hsdef
  have hs1 : Tendsto s l atTop :=
    Real.tendsto_sqrt_atTop.comp hV.variance
  set δ : ℕ → ℝ := fun n => (treeMu k n (N n) 0 - treeMeanSeq k n (N n) 0) / s n with hδdef
  have hδ : Tendsto δ l (𝓝 0) := by
    have h1 := (H.diffOrder_treeMu_sub.isBigO 0).mul
      (isBigO_refl (fun n => (s n)⁻¹) l)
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
      treeCentralMoment k n (N n) i 0 / s n ^ i * δ n ^ (r - i) * (r.choose i : ℝ)) l
      (𝓝 (∑ i ∈ Finset.range (r + 1), normalMoment i * 0 ^ (r - i) * (r.choose i : ℝ))) :=
    tendsto_finsetSum _ fun i _ =>
      ((H.tendsto_treeCentralMoment hN hM hV.variance hV.scale hV.diff i).mul
        (hδ.pow _)).mul_const _
  convert h5 using 2
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, Nat.sub_self]
  · simp
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [zero_pow (by omega), mul_zero, zero_mul]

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
to those of the normal distribution. The paper prints the normalization `√M_{n,N}`, and the moments
of the Poisson distribution with the relative error `O(r² N / n²)`; its factor `1 / M_{n,N}^{1/2}`
should be `1 / M_{n,N}^{r/2}`. The printed formula is false when `N` is of the order of magnitude
`n`, since the variance is asymptotically `s_k² M_{n,N}`, and `s_k²` differs from `1` in general.
For `k ≤ 2` it is false also when `N` is of larger order than `√n` and of smaller order than `n`,
since `s_k` tends to `0` there.

Departure from the paper: the paper expands the power `(τ_k - M)^r`, where `M = M_{n,N}`, puts in
(2.26) and (2.28), and takes the relative error of the single moments for the relative error of the
sum. But the terms of this sum are of the order `M^r`, they cancel, and only `M^{r/2}` remains, so
that their errors contribute to the limit. Here the sum is the same, and the errors are kept. Let
`F(j)` be the quotient of the mean value of `τ_k (τ_k - 1) ⋯ (τ_k - j + 1)` and of `M^j`, which is
`1` up to the relative error of (2.16). The mean value of `(τ_k - M)^r` is the printed moment of the
Poisson distribution and a sum of terms with the finite differences `Δ^d F(0)`, for `1 ≤ d ≤ r`
(`Erdos1960.mean_treeCount_sub_pow`). The term with `d = 1` vanishes in the limit by (2.26), and
`M^{d/2} Δ^d F(0)` has a limit for every `d`
(`Erdos1960.TreeRegime.tendsto_fwdDiff_factorialRatio`). With (2.30) for each term, the limit of the
sum is the moment of the normal distribution with the variance `s_k²`
(`Erdos1960.TreeRegime.tendsto_moment_of_varianceRatio`).

This argument needs that `s_k` stays away from `0`: it is used for `k ≥ 3`, and for `k ≤ 2` when
`N / n` stays away from `0`. When `k ≤ 2` and `N / n` tends to `0`, then `s_k` tends to `0`, the
leading terms of the sum cancel too, and their limits do not determine the moments normalized by
`s_k √M`. There the recursion `Erdos1960.treeCentralMoment_succ` for the central moments of `τ_k` is
used, whose data are the mean numbers of isolated trees that remain when isolated trees of order `k`
are taken away one after the other. A sequence `N(n)` for which `N / n` has no limit is treated
along ultrafilters, on each of which `N / n` has a limit in `[0, ∞]`. -/
theorem equation2_29 (hk : 1 ≤ k) {N : ℕ → ℕ}
    (h19 : (3 ≤ k ∧ Condition2_19 k N) ∨
      (k ≤ 2 ∧ Tendsto (fun n : ℕ => (N n : ℝ) / √n) atTop atTop))
    (h20 : Condition2_20 k N) (r : ℕ) :
    Tendsto (fun n => mean n (N n) fun G => (((treeCount k G : ℝ) - treeMean k n (N n)) /
      √(varianceRatio k (2 * N n / n) * treeMean k n (N n))) ^ r) atTop
      (𝓝 (1 / √(2 * Real.pi) * ∫ x : ℝ, x ^ r * Real.exp (-x ^ 2 / 2))) := by
  obtain ⟨hM, hs⟩ := tendsto_of_conditions hk h19 h20
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have hMU := hM.mono_left hU
  obtain ⟨H, hN, -⟩ := varianceRegime_ultrafilter hk U hU hMU fun h => (hs h).mono_left hU
  rcases H.varianceRatio_dichotomy hN with ⟨L, hL, h1⟩ | ⟨h2, h0⟩
  · -- `s_k²` has a positive limit: the argument of the paper
    have h3 := (H.tendsto_moment_of_varianceRatio hN hMU hL h1 r).div
      (((Real.continuous_sqrt.tendsto L).comp h1).pow r)
      (pow_ne_zero r (Real.sqrt_pos.2 hL).ne')
    rw [mul_div_cancel_left₀ _ (pow_ne_zero r (Real.sqrt_pos.2 hL).ne')] at h3
    refine h3.congr' ?_
    filter_upwards [h1.eventually_const_lt hL] with n hn
    rw [Pi.div_apply, div_eq_inv_mul, ← mean_const_mul]
    refine mean_congr fun G _ => ?_
    rw [Function.comp_apply, Real.sqrt_mul hn.le, div_pow, div_pow, mul_pow]
    field_simp
  · -- `k ≤ 2` and `N = o(n)`: the recursion of the central moments
    refine tendsto_moment_of_recursion H hN hMU ?_ r
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · exact H.varianceRegime_one hN h0 ((hs h2).mono_left hU)
    · exact H.varianceRegime_two hN h0 ((hs h2).mono_left hU)

/-- **Theorem 2b** (`thm:2b`). If (2.19) and (2.20) hold, then the number `τ_k` of isolated trees of
order `k` in `Γ_{n,N(n)}` is asymptotically normal, with the mean value `M_{n,N}` of (2.22) and the
variance `s_k(2N/n)² M_{n,N}`. The paper states the theorem for the number of disjoint trees of
order `k` contained as subgraphs in `Γ_{n,N(n)}`; its proof is about the number of isolated trees,
and so is this theorem. The paper normalizes by `√M_{n,N}`, without the factor `s_k`. With this
normalization (2.21) is false in general: for `N(n) ~ cn` the limit is `Φ(x / s_k(2c))`
(`theorem2b_linear`). It is true for `N(n) = o(n)` when `k ≥ 3` (`theorem2b_sparse`), and when
`N(n)/n` tends to infinity (`theorem2b_dense`). For `k = 1` and `k = 2` the condition (2.19) is
replaced by `N(n) / √n → ∞`: at `N(n) ~ c√n` the limit is not normal. -/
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

/-! ### The normalization of the paper -/

/-- When the distribution functions of `X_n` tend to the normal distribution function and the
factors `c_n` tend to `L > 0`, the distribution functions of `c_n X_n` tend to that of the normal
distribution with the variance `L²`. -/
theorem tendsto_prob_of_tendsto_scale {N : ℕ → ℕ} {X : ∀ n, SimpleGraph (Fin n) → ℝ}
    (h : ∀ x : ℝ, Tendsto (fun n => prob n (N n) fun G => X n G < x) atTop (𝓝 (Phi x)))
    {c : ℕ → ℝ} {L : ℝ} (hL : 0 < L) (hc : Tendsto c atTop (𝓝 L)) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G => c n * X n G < x) atTop (𝓝 (Phi (x / L))) := by
  refine (tendsto_prob_of_tendsto_arg h (tendsto_const_nhds.div hc hL.ne')).congr' ?_
  filter_upwards [hc.eventually_const_lt hL] with n hn
  exact prob_congr fun G _ => lt_div_iff₀' hn

/-- **Theorem 2b** with the normalization `√M_{n,N}` of the paper, when `s_k(2N / n)²` tends to a
positive limit `L`: the limit distribution is normal with the variance `L`. -/
private theorem tendsto_prob_of_varianceRatio (hk : 1 ≤ k) {N : ℕ → ℕ}
    (h19 : (3 ≤ k ∧ Condition2_19 k N) ∨
      (k ≤ 2 ∧ Tendsto (fun n : ℕ => (N n : ℝ) / √n) atTop atTop))
    (h20 : Condition2_20 k N) {L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun n => varianceRatio k (2 * N n / n)) atTop (𝓝 L)) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G =>
      ((treeCount k G : ℝ) - treeMean k n (N n)) / √(treeMean k n (N n)) < x) atTop
      (𝓝 (Phi (x / √L))) := by
  refine (tendsto_prob_of_tendsto_scale (theorem2b hk h19 h20) (Real.sqrt_pos.2 hL)
    ((Real.continuous_sqrt.tendsto L).comp h) x).congr' ?_
  filter_upwards [h.eventually_const_lt hL] with n hn
  refine prob_congr fun G _ => ?_
  have h1 : √(varianceRatio k (2 * N n / n)) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  have h2 : √(varianceRatio k (2 * N n / n)) * (((treeCount k G : ℝ) - treeMean k n (N n)) /
      √(varianceRatio k (2 * N n / n) * treeMean k n (N n))) =
        ((treeCount k G : ℝ) - treeMean k n (N n)) / √(treeMean k n (N n)) := by
    rw [Real.sqrt_mul hn.le, mul_div_assoc', mul_div_mul_left _ _ h1]
  rw [Function.comp_apply, h2]

/-- **Theorem 2b** (`thm:2b:sparse`), with the normalization of the paper, when `N(n) / n` tends to
`0` and `k ≥ 3`: then `s_k²` tends to `1`. -/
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
  have h2 := tendsto_prob_of_varianceRatio hk1 (Or.inl ⟨hk, h19⟩) h20 one_pos
    ((tendsto_varianceRatio_zero hk).comp h1) x
  simpa using h2

/-- **Theorem 2b** (`thm:2b:dense`), with the normalization of the paper, when `N(n) / n` tends to
infinity: then `s_k²` tends to `1`. -/
theorem theorem2b_dense (hk : 1 ≤ k) {N : ℕ → ℕ} (h20 : Condition2_20 k N)
    (hinf : Tendsto (fun n => (N n : ℝ) / n) atTop atTop) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G =>
      ((treeCount k G : ℝ) - treeMean k n (N n)) / √(treeMean k n (N n)) < x) atTop
      (𝓝 (Phi x)) := by
  -- `N / n^a` tends to infinity for every exponent `a ≤ 1`
  have h1 : ∀ a : ℝ, a ≤ 1 → Tendsto (fun n => (N n : ℝ) / (n : ℝ) ^ a) atTop atTop := by
    intro a ha
    refine tendsto_atTop_mono' atTop ?_ hinf
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
    calc (n : ℝ) ^ a ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' ha
      _ = n := Real.rpow_one _
  have h19 : (3 ≤ k ∧ Condition2_19 k N) ∨
      (k ≤ 2 ∧ Tendsto (fun n : ℕ => (N n : ℝ) / √n) atTop atTop) := by
    rcases Nat.lt_or_ge k 3 with h | h
    · refine Or.inr ⟨by omega, ?_⟩
      simpa only [Real.sqrt_eq_rpow] using h1 (1 / 2) (by norm_num)
    · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast h
      exact Or.inl ⟨h, h1 _ ((div_le_one (by linarith)).2 (by linarith))⟩
  have h2 : Tendsto (fun n => 2 * (N n : ℝ) / n) atTop atTop :=
    (hinf.const_mul_atTop two_pos).congr fun n => by ring
  have h3 := tendsto_prob_of_varianceRatio hk h19 h20 one_pos
    ((tendsto_varianceRatio_atTop hk).comp h2) x
  simpa using h3

/-- **Theorem 2b** (`thm:2b:linear`), with the normalization of the paper, when `N(n) ~ cn`: the
limit is a normal distribution whose variance is `s_k(2c)²`. -/
theorem theorem2b_linear (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G =>
      ((treeCount k G : ℝ) - treeMean k n (N n)) / √(treeMean k n (N n)) < x) atTop
      (𝓝 (Phi (x / √(varianceRatio k (2 * c))))) := by
  obtain ⟨hM, -, h1, -⟩ := linear_regime hk hc hN
  have h20 : Condition2_20 k N := by
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      exact (condition_iff_one N).2 hM
    · exact ((conditions_iff h N).2 hM).2
  have h19 : (3 ≤ k ∧ Condition2_19 k N) ∨
      (k ≤ 2 ∧ Tendsto (fun n : ℕ => (N n : ℝ) / √n) atTop atTop) := by
    rcases Nat.lt_or_ge k 3 with h | h
    · refine Or.inr ⟨by omega, ?_⟩
      refine ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_pos hc
        hN).congr fun n => ?_
      rw [Function.comp_apply, mul_div_left_comm, Real.sqrt_div_self, ← div_eq_mul_inv]
    · exact Or.inl ⟨h, ((conditions_iff (by omega) N).2 hM).1⟩
  exact tendsto_prob_of_varianceRatio hk h19 h20 (varianceRatio_pos hk (by positivity)) h1 x

end Erdos1960
