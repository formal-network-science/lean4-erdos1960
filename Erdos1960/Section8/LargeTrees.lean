module

public import Erdos1960.Section7.Theorem7c

/-! # Section 8: the number of isolated trees of order at least `h` near `n/2`

For `N = n/2 + O(n^{2/3})` and `h = o(n^{2/3})` there are, with probability tending to `1`, at least
`A n / h^{3/2}` isolated trees of order at least `h`. This is the inequality of Chebyshev with the
mean value and the variance of Theorem 7c. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

variable {N : ℕ → ℕ}

/-- For `N = n/2 + O(n^{2/3})` and `1 ≤ h = o(n^{2/3})` the number of isolated trees of order at
least `h` is at least `A n / h^{3/2}` with probability tending to `1`. -/
theorem tendsto_prob_treeCountFrom_lt
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) {h : ℕ → ℕ}
    (h1 : ∀ᶠ n in atTop, 1 ≤ h n)
    (h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) / h n) atTop atTop) :
    ∃ A : ℝ, 0 < A ∧ Tendsto (fun n => prob n (N n) fun G =>
      (treeCountFrom (h n) G : ℝ) < A * (n / (h n : ℝ) ^ (3 / 2 : ℝ))) atTop (𝓝 0) := by
  have hω' : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (2 / 3 : ℝ) / h n ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    filter_upwards [h1] with n hn
    exact div_le_self (by positivity) (by exact_mod_cast hn)
  obtain ⟨⟨A, hA, hmean⟩, hvar⟩ := mean_variance_treeCountFrom hN h2 hω'
  obtain ⟨C, hC, hvar⟩ := hvar.exists_pos
  replace hvar := hvar.bound
  refine ⟨A / 2, by positivity, ?_⟩
  have hlim : Tendsto (fun n : ℕ => C / (A / 2) ^ 2 *
      (((n : ℝ) ^ (2 / 3 : ℝ) / h n) ^ (3 / 2 : ℝ))⁻¹) atTop (𝓝 0) := by
    have := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
      h2).inv_tendsto_atTop.const_mul (C / (A / 2) ^ 2)
    rwa [mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ hlim
  filter_upwards [h1, eventually_gt_atTop 0, hmean, hvar] with n hn hn0 hmean hvar
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hh0 : (0 : ℝ) < h n := by exact_mod_cast hn
  have hh : ⌈(n : ℝ) ^ (2 / 3 : ℝ) / ((n : ℝ) ^ (2 / 3 : ℝ) / h n)⌉₊ = h n := by
    rw [div_div_cancel₀ (by positivity), Nat.ceil_natCast]
  have hω : ((n : ℝ) ^ (2 / 3 : ℝ) / h n) ^ (3 / 2 : ℝ) = n / (h n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow (by positivity) hh0.le, ← Real.rpow_mul hn0'.le]
    norm_num
  rw [hh] at hmean hvar
  rw [hω] at hmean hvar ⊢
  set W := (n : ℝ) / (h n : ℝ) ^ (3 / 2 : ℝ) with hW
  have hW0 : 0 < W := by positivity
  rw [Real.norm_of_nonneg (variance_nonneg _), Real.norm_of_nonneg hW0.le] at hvar
  have hAW : 0 < A / 2 * W := by positivity
  calc prob n (N n) (fun G => (treeCountFrom (h n) G : ℝ) < A / 2 * W)
      ≤ prob n (N n) (fun G => A / 2 * W ≤ |(treeCountFrom (h n) G : ℝ) -
          mean n (N n) fun G => (treeCountFrom (h n) G : ℝ)|) := prob_mono fun G _ hG => by
        rw [abs_sub_comm]
        exact (by linarith : A / 2 * W ≤ _).trans (le_abs_self _)
    _ ≤ variance n (N n) (fun G => (treeCountFrom (h n) G : ℝ)) / (A / 2 * W) ^ 2 :=
        prob_abs_sub_mean_le _ hAW
    _ ≤ C * W / (A / 2 * W) ^ 2 := by gcongr
    _ = C / (A / 2) ^ 2 * W⁻¹ := by field_simp

/-- For `N = n/2 + O(n^{2/3})` and `1 ≤ h = o(n^{2/3})` there are at least `r` isolated trees of
order at least `h` with probability tending to `1`. -/
theorem tendsto_prob_le_treeCountFrom (hN' : Admissible N)
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) {h : ℕ → ℕ}
    (h1 : ∀ᶠ n in atTop, 1 ≤ h n)
    (h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) / h n) atTop atTop) (r : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => r ≤ treeCountFrom (h n) G) atTop (𝓝 1) := by
  obtain ⟨A, hA, hlim⟩ := tendsto_prob_treeCountFrom_lt hN h1 h2
  have hω : Tendsto (fun n : ℕ => A * ((n : ℝ) / (h n : ℝ) ^ (3 / 2 : ℝ))) atTop atTop := by
    refine (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp h2).const_mul_atTop
      hA).congr' ?_
    filter_upwards [h1, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hh0 : (0 : ℝ) < h n := by exact_mod_cast hn
    simp only [Function.comp_apply]
    rw [Real.div_rpow (by positivity) hh0.le, ← Real.rpow_mul hn0'.le]
    norm_num
  have hlim' := hlim.const_sub 1
  rw [sub_zero] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim' tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one _)
  filter_upwards [hN', hω.eventually_ge_atTop (r : ℝ)] with n hn hr
  rw [← prob_not hn]
  refine prob_mono fun G _ hG => ?_
  exact_mod_cast hr.trans (not_lt.1 hG)

/-- For `N = n/2 + O(n^{2/3})` and any sequence `ω_n` tending to infinity there are at least `r`
isolated trees of order at least `n^{2/3} / ω_n` with probability tending to `1`. -/
theorem tendsto_prob_le_treeCountFrom_ceil (hN' : Admissible N)
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) (r : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => r ≤ treeCountFrom ⌈(n : ℝ) ^ (2 / 3 : ℝ) / ω n⌉₊ G)
      atTop (𝓝 1) := by
  have hn23 : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hm1 : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌈(n : ℝ) ^ (2 / 3 : ℝ) / ω n⌉₊ := by
    filter_upwards [hn23.eventually_ge_atTop 1, hω.eventually_ge_atTop 1] with n h1 h2
    exact Nat.one_le_ceil_iff.2 (by positivity)
  refine tendsto_prob_le_treeCountFrom hN' hN hm1 ?_ r
  have h1 : Tendsto (fun n : ℕ => (ω n)⁻¹ + ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using hω.inv_tendsto_atTop.add hn23.inv_tendsto_atTop
    · filter_upwards [hn23.eventually_ge_atTop 1, hω.eventually_ge_atTop 1] with n h1 h2
      rw [Set.mem_Ioi]; positivity
  refine tendsto_atTop_mono' _ ?_ h1.inv_tendsto_nhdsGT_zero
  filter_upwards [hn23.eventually_ge_atTop 1, hω.eventually_ge_atTop 1, hm1] with n h1 h2 h3
  have h3' : (0 : ℝ) < ⌈(n : ℝ) ^ (2 / 3 : ℝ) / ω n⌉₊ := by exact_mod_cast h3
  have h4 : (⌈(n : ℝ) ^ (2 / 3 : ℝ) / ω n⌉₊ : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) / ω n + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  simp only [Pi.inv_apply]
  rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ (by positivity)]
  refine h4.le.trans (le_of_eq ?_)
  field_simp

end Erdos1960
