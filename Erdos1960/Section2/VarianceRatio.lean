module

public import Erdos1960.Section2.MeanDifferences

/-! # Section 2: the factor `s_k²` of the variance

The factor `s_k(t)²` is positive for `t > 0`. It tends to `1` when `t` tends to infinity, and for
`k ≥ 3` when `t` tends to `0`; for `k = 1` and `k = 2` it is of the order `t²` and `t` when `t`
tends to `0`. So the variance tends to infinity in the range of Theorem 2b, and the bounds of the
finite differences of the mean value are small enough for the convergence of the central moments. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset Metric
open scoped fwdDiff

variable {k : ℕ}

/-- The factor for the isolated points: `s_1(t)² = 1 - (1 + t) e^{-t}`. -/
theorem varianceRatio_one (t : ℝ) (ht : t ≠ 0) :
    varianceRatio 1 t = 1 - (1 + t) * Real.exp (-t) := by
  simp only [varianceRatio, m]
  norm_num
  field_simp
  ring

/-- The factor `s_k(t)²` for `k ≥ 2`, in terms of `s = kt`. -/
theorem varianceRatio_add_two (d : ℕ) (t : ℝ) (ht : t ≠ 0) :
    varianceRatio (d + 2) t = 1 - ((d + 2 : ℕ) * t) ^ d * Real.exp (-((d + 2 : ℕ) * t)) *
      (((d + 2 : ℕ) * t) ^ 2 - (3 * d + 2) * ((d + 2 : ℕ) * t) + 2 * (d + 1) ^ 2) /
        (d + 2).factorial := by
  have hf : (((d + 2).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  rw [varianceRatio, m, show d + 2 - 2 = d by omega, show d + 2 - 1 = d + 1 by omega, mul_pow]
  push_cast
  field_simp
  ring

/-- The factor `s_k(t)²` is positive for `t > 0`. -/
theorem varianceRatio_pos_of_pos (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) : 0 < varianceRatio k t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  rcases k with _ | k
  · rw [Nat.add_zero, varianceRatio_one t ht.ne', sub_pos, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_one (Real.exp_pos t)]
    linarith [Real.add_one_lt_exp ht.ne']
  rw [show 1 + (k + 1) = k + 2 by ring, varianceRatio_add_two k t ht.ne']
  set s : ℝ := ((k + 2 : ℕ) : ℝ) * t with hs
  have hs0 : 0 < s := by positivity
  have hf : (0 : ℝ) < ((k + 2).factorial : ℕ) := by positivity
  rw [sub_pos, div_lt_one hf, Real.exp_neg, mul_assoc, mul_comm (Real.exp s)⁻¹, ← mul_assoc,
    ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos s)]
  rcases k with _ | d
  · have h1 := Real.quadratic_le_exp_of_nonneg hs0.le
    simp only [Nat.factorial]
    push_cast
    nlinarith
  · have h1 := Real.sum_le_exp_of_nonneg hs0.le (d + 4)
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ] at h1
    have h2 : 0 ≤ ∑ i ∈ range d, s ^ i / (i.factorial : ℝ) :=
      sum_nonneg fun i _ => by positivity
    have h3 : (((d + 1 + 2).factorial : ℕ) : ℝ) * (s ^ d / d.factorial +
        s ^ (d + 1) / (d + 1).factorial + s ^ (d + 2) / (d + 2).factorial +
          s ^ (d + 3) / (d + 3).factorial) =
        s ^ d * ((d + 3) * (d + 2) * (d + 1) + (d + 3) * (d + 2) * s + (d + 3) * s ^ 2 +
          s ^ 3) := by
      have h4 : ((d.factorial : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [show d + 1 + 2 = d + 3 by ring, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    have h5 : (((d + 1 + 2).factorial : ℕ) : ℝ) * (s ^ d / d.factorial +
        s ^ (d + 1) / (d + 1).factorial + s ^ (d + 2) / (d + 2).factorial +
          s ^ (d + 3) / (d + 3).factorial) ≤ ((d + 1 + 2).factorial : ℕ) * Real.exp s := by
      gcongr
      linarith
    refine lt_of_lt_of_le ?_ h5
    rw [h3, pow_succ, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    push_cast
    have h6 : 0 < 4 * s ^ 2 - (d + 1) * s + (d + 3) * (d + 1) := by
      nlinarith [sq_nonneg (2 * s - (d + 1) / 4)]
    have h7 : 0 < (d + 2) * (4 * s ^ 2 - (d + 1) * s + (d + 3) * (d + 1)) := by positivity
    nlinarith

/-- `s_k(t)²` is continuous for `t ≠ 0`. -/
theorem continuousAt_varianceRatio {t : ℝ} (ht : t ≠ 0) : ContinuousAt (varianceRatio k) t := by
  unfold varianceRatio m
  fun_prop (disch := assumption)

/-- `s_k(t)²` tends to `1` when `t` tends to infinity. -/
theorem tendsto_varianceRatio_atTop (hk : 1 ≤ k) : Tendsto (varianceRatio k) atTop (𝓝 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hexp : ∀ a : ℕ, Tendsto (fun s : ℝ => s ^ a * Real.exp (-s)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero
  rcases k with _ | k
  · have h1 := ((hexp 0).add (hexp 1)).const_sub 1
    rw [add_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [varianceRatio_one t ht.ne']
    ring
  · have h1 : Tendsto (fun t : ℝ => ((k + 2 : ℕ) : ℝ) * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    have h2 := ((((hexp (k + 2)).sub ((hexp (k + 1)).const_mul (3 * k + 2 : ℝ))).add
      ((hexp k).const_mul (2 * (k + 1 : ℝ) ^ 2))).div_const ((k + 2).factorial : ℝ)).const_sub 1
    simp only [mul_zero, sub_zero, add_zero, zero_div] at h2
    refine (h2.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [show 1 + (k + 1) = k + 2 by ring, varianceRatio_add_two k t ht.ne']
    simp only [Function.comp_apply]
    ring

/-- For `k ≥ 3`, `s_k(t)²` tends to `1` when `t` tends to `0`. -/
theorem tendsto_varianceRatio_zero (hk : 3 ≤ k) :
    Tendsto (varianceRatio k) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : ContinuousAt (fun t : ℝ => 1 - (((d + 1) + 2 : ℕ) * t) ^ (d + 1) *
      Real.exp (-(((d + 1) + 2 : ℕ) * t)) * ((((d + 1) + 2 : ℕ) * t) ^ 2 -
        (3 * (d + 1 : ℕ) + 2) * (((d + 1) + 2 : ℕ) * t) + 2 * ((d + 1 : ℕ) + 1) ^ 2) /
          ((d + 1) + 2).factorial) 0 := by fun_prop
  have h2 := h1.tendsto
  simp only [mul_zero, zero_pow (Nat.succ_ne_zero d), zero_mul, zero_div, sub_zero] at h2
  refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [show 3 + d = (d + 1) + 2 by ring, varianceRatio_add_two (d + 1) t (ne_of_gt ht)]

/-- `s_2(t)²` is at least of the order `t`, for small `t`. -/
theorem le_varianceRatio_two {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    t / 2 ≤ varianceRatio 2 t := by
  rw [show 2 = 0 + 2 by rfl, varianceRatio_add_two 0 t ht.ne']
  have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * t by linarith)
  have h2 : Real.exp (-(2 * t)) * (1 + 2 * t + (2 * t) ^ 2 / 2) ≤ 1 := by
    calc _ ≤ Real.exp (-(2 * t)) * Real.exp (2 * t) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-(2 * t)) := Real.exp_pos _
  have h4 : Real.exp (-(2 * t)) * (2 * t ^ 2 - 2 * t + 1) ≤ 1 - t / 2 := by
    have h5 : 2 * t ^ 2 - 2 * t + 1 ≤ (1 - t / 2) * (1 + 2 * t + (2 * t) ^ 2 / 2) := by nlinarith
    calc _ ≤ Real.exp (-(2 * t)) * ((1 - t / 2) * (1 + 2 * t + (2 * t) ^ 2 / 2)) := by gcongr
      _ = (1 - t / 2) * (Real.exp (-(2 * t)) * (1 + 2 * t + (2 * t) ^ 2 / 2)) := by ring
      _ ≤ (1 - t / 2) * 1 := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = _ := mul_one _
  simp only [Nat.factorial]
  push_cast
  norm_num
  linarith

/-- `s_1(t)²` is at least of the order `t²`, for small `t`. -/
theorem le_varianceRatio_one {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    t ^ 2 / 5 ≤ varianceRatio 1 t := by
  rw [varianceRatio_one t ht.ne']
  have h1 := Real.quadratic_le_exp_of_nonneg ht.le
  have h2 : Real.exp (-t) * (1 + t + t ^ 2 / 2) ≤ 1 := by
    calc _ ≤ Real.exp (-t) * Real.exp t := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-t) := Real.exp_pos _
  have h4 : Real.exp (-t) * (1 + t) ≤ 1 - t ^ 2 / 5 := by
    have h5 : 1 + t ≤ (1 - t ^ 2 / 5) * (1 + t + t ^ 2 / 2) := by
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.2 ht1))
        (show 0 ≤ 3 + t by linarith)]
    calc _ ≤ Real.exp (-t) * ((1 - t ^ 2 / 5) * (1 + t + t ^ 2 / 2)) := by gcongr
      _ = (1 - t ^ 2 / 5) * (Real.exp (-t) * (1 + t + t ^ 2 / 2)) := by ring
      _ ≤ (1 - t ^ 2 / 5) * 1 := mul_le_mul_of_nonneg_left h2 (by nlinarith)
      _ = _ := mul_one _
  linarith

/-! ### The range of Theorem 2b -/

variable {N : ℕ → ℕ} {l : Filter ℕ}

/-- `M_{n,N}` is at most a multiple of `N` for the trees that have edges. -/
theorem exists_treeMean_le_mul (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ n N : ℕ, 0 < n → treeMean k n N ≤ C * N := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  refine ⟨2 * ((k : ℝ) ^ (k - 2) / k.factorial * (k - 1 - 1).factorial), by positivity,
    fun n N hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := pow_mul_exp_neg_le (k - 1 - 1) hk' (show (0 : ℝ) ≤ 2 * N / n by positivity)
  have h2 : (2 * N / n : ℝ) ^ (k - 1) = (2 * N / n : ℝ) ^ (k - 1 - 1) * (2 * N / n) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  calc treeMean k n N = 2 * ((k : ℝ) ^ (k - 2) / k.factorial * ((2 * N / n : ℝ) ^ (k - 1 - 1) *
        Real.exp (-(k * (2 * N / n))))) * N := by
        rw [treeMean, m, h2]; field_simp
    _ ≤ _ := by gcongr

/-- When `M_{n,N}` tends to infinity, the points and the edges are in the range of the
approximation. -/
theorem regime_of_tendsto (hk : 1 ≤ k) (hl : l ≤ atTop)
    (hM : Tendsto (fun n => treeMean k n (N n)) l atTop) : TreeRegime k N l := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.mono_left hl
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨hk, hn, fun h => ?_, ?_⟩
  · obtain ⟨C, hC0, hC⟩ := exists_treeMean_le_mul (k := k) (by omega)
    refine tendsto_atTop_mono' l ?_ (hM.atTop_div_const hC0)
    filter_upwards [hn.eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀' hC0]
    exact hC n (N n) (by exact_mod_cast hn)
  · -- `t⁴ ≤ C n`, where `t = 2N / n`
    set κ : ℝ := (k : ℝ) ^ (k - 2) / k.factorial with hκ
    have hκ0 : 0 < κ := by positivity
    set C : ℝ := κ * (2 ^ (k - 1) * (k - 1).factorial) * (2 ^ 4 * Nat.factorial 4) with hC
    have hC0 : 0 < C := by positivity
    have h1 : ∀ᶠ n in l, ((N n : ℝ) ^ 2 / (n : ℝ) ^ 3) ^ 2 ≤ C / 16 * (1 / n) := by
      filter_upwards [hM.eventually_ge_atTop 1, hn.eventually_gt_atTop 0] with n h1 hn
      set t : ℝ := 2 * N n / n with ht
      have ht0 : 0 ≤ t := by positivity
      have hNt : (N n : ℝ) = t * n / 2 := by rw [ht]; field_simp
      have h2 : treeMean k n (N n) = n * (κ * (t ^ (k - 1) * Real.exp (-(k * t)))) := by
        rw [treeMean, m, ← ht, hκ]; ring
      have h3 := pow_mul_exp_neg_le (k - 1) le_rfl (show 0 ≤ t / 2 by linarith)
      have h4 := Real.pow_div_factorial_le_exp (t / 2) (by linarith) 4
      have h5 : t ^ (k - 1) * Real.exp (-(k * t)) ≤
          2 ^ (k - 1) * (k - 1).factorial * Real.exp (-(t / 2)) := by
        have h6 : Real.exp (-(k * t)) ≤ Real.exp (-(1 * (t / 2))) * Real.exp (-(t / 2)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith)
        calc t ^ (k - 1) * Real.exp (-(k * t))
            ≤ t ^ (k - 1) * (Real.exp (-(1 * (t / 2))) * Real.exp (-(t / 2))) := by gcongr
          _ = 2 ^ (k - 1) * ((t / 2) ^ (k - 1) * Real.exp (-(1 * (t / 2)))) *
              Real.exp (-(t / 2)) := by
              have h10 : (2 : ℝ) ^ (k - 1) * (t / 2) ^ (k - 1) = t ^ (k - 1) := by
                rw [← mul_pow]; congr 1; ring
              rw [← h10]; ring
          _ ≤ _ := by gcongr
      have h7 : Real.exp (t / 2) ≤ n * (κ * (2 ^ (k - 1) * (k - 1).factorial)) := by
        have h8 : 1 ≤ n * (κ * (2 ^ (k - 1) * (k - 1).factorial * Real.exp (-(t / 2)))) := by
          rw [h2] at h1
          refine h1.trans ?_
          gcongr
        calc Real.exp (t / 2) = 1 * Real.exp (t / 2) := (one_mul _).symm
          _ ≤ n * (κ * (2 ^ (k - 1) * (k - 1).factorial * Real.exp (-(t / 2)))) *
              Real.exp (t / 2) := by gcongr
          _ = n * (κ * (2 ^ (k - 1) * (k - 1).factorial)) *
              (Real.exp (-(t / 2)) * Real.exp (t / 2)) := by ring
          _ = _ := by rw [← Real.exp_add]; simp
      have h9 : t ^ 4 ≤ C * n := by
        have h10 := h4.trans h7
        rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h10
        calc t ^ 4 ≤ _ := h10
          _ = C * n := by rw [hC]; ring
      rw [hNt]
      calc ((t * n / 2) ^ 2 / (n : ℝ) ^ 3) ^ 2 = t ^ 4 / (16 * (n : ℝ) ^ 2) := by
            field_simp; ring
        _ ≤ C * n / (16 * (n : ℝ) ^ 2) := by gcongr
        _ = _ := by field_simp
    have h2 : Tendsto (fun n : ℕ => C / 16 * (1 / (n : ℝ))) l (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp hn).const_mul (C / 16)
      rw [mul_zero] at this
      exact this.congr fun n => by simp
    have h3 := squeeze_zero' (Eventually.of_forall fun n => sq_nonneg _) h1 h2
    have h4 := h3.sqrt
    rw [Real.sqrt_zero] at h4
    exact h4.congr fun n => Real.sqrt_sq (by positivity)

end Erdos1960
