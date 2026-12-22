module

public import Erdos1960.Section2.VarianceRatio

/-! # Section 2: the central moments of the number of isolated trees

In the range of Theorem 2b the variance `s_k(2N / n)² M_{n,N}` tends to infinity, and the normalized
central moments of the number of isolated trees of order `k` tend to the moments of the normal
distribution. The quotient `N / n` has a limit in `[0, ∞]` along every ultrafilter. For `k ≥ 3`, or
when the limit is not `0`, the factor `s_k²` has a positive limit. For `k = 1` and `k = 2` and the
limit `0`, the factor `s_k²` tends to `0`, and so do the differences of the mean value plus `1`, by
the expansions `n e^{-2N/n} = n - 2N + O(N²/n)` and `N e^{-4N/n} = N + O(N²/n)`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset Metric
open scoped fwdDiff

variable {k : ℕ} {N : ℕ → ℕ} {l : Filter ℕ}

/-! ### Trees of the orders `1` and `2` when `N = o(n)` -/

/-- In the disc, the mean degree is `O(N/n)`. -/
theorem TreeRegime.isBigO_two_mul_edges_div (H : TreeRegime k N l) :
    (fun p : ℕ × ℂ => 2 * edgesExt k (N p.1) p.2 / pointsExt k p.1 p.2)
      =O[treeDisc k N l] fun p => (N p.1 : ℝ) / p.1 := by
  refine ((H.isBigO_edges.mul H.isBigO_inv_points).const_mul_left 2).congr (fun p => ?_) fun p => ?_
  · ring
  · ring

/-- In the disc, the mean degree tends to `0` when `N/n` does. -/
theorem TreeRegime.tendsto_two_mul_edges_div (H : TreeRegime k N l)
    (h0 : Tendsto (fun n => (N n : ℝ) / n) l (𝓝 0)) :
    Tendsto (fun p : ℕ × ℂ => 2 * edgesExt k (N p.1) p.2 / pointsExt k p.1 p.2)
      (treeDisc k N l) (𝓝 0) :=
  H.isBigO_two_mul_edges_div.trans_tendsto (h0.comp H.tendsto_fst)

/-- For the trees of order `2`, the mean value decreases by `1 - O(N / n)` when one is taken
away. -/
theorem TreeRegime.diffOrder_step_two (H : TreeRegime 2 N l) (hN : ∀ᶠ n in l, 0 < N n)
    (h0 : Tendsto (fun n => (N n : ℝ) / n) l (𝓝 0)) :
    DiffOrder l (treeScale 2 N) (fun n => (N n : ℝ) / n)
      fun n j => 1 + treeMeanSeq 2 n (N n) (j + 1) - treeMeanSeq 2 n (N n) j := by
  have h1 : DiffOrder l (treeScale 2 N) (fun n => (N n : ℝ) * (N n / n))
      fun n j => treeMeanSeq 2 n (N n) j + j - N n := by
    refine H.diffOrder_of_disc fun _ => ⟨fun n z => treeMeanExt 2 n (N n) z + z - N n, ?_, ?_,
      fun j _ => ?_⟩
    · filter_upwards [H.differentiableOn_treeMeanExt] with n h1
      exact (h1.add differentiableOn_id).sub_const _
    · have h5 := (H.tendsto_two_mul_edges_div h0).const_mul (-2)
      rw [mul_zero] at h5
      have h2 := ((Complex.hasDerivAt_exp 0).isBigO_sub.comp_tendsto h5).trans
        ((H.isBigO_two_mul_edges_div.const_mul_left (-2)).congr_left fun p => (sub_zero _).symm)
      refine (H.isBigO_edges.mul h2).congr' ?_ EventuallyEq.rfl
      filter_upwards [H.points_ne_zero] with p hP
      have h3 : edgesExt 2 (N p.1) p.2 = N p.1 - p.2 := by simp [edgesExt]
      have h4 : treeMeanExt 2 p.1 (N p.1) p.2 = edgesExt 2 (N p.1) p.2 *
          Complex.exp (-2 * (2 * edgesExt 2 (N p.1) p.2 / pointsExt 2 p.1 p.2)) := by
        rw [treeMeanExt]
        simp only [Nat.factorial]
        push_cast
        norm_num
        field_simp
      simp only [Function.comp_apply, Complex.exp_zero]
      rw [h4]
      linear_combination (-1 : ℂ) * h3
    · filter_upwards [H.treeMeanExt_eq j] with n h2
      rw [h2]; push_cast; rfl
  refine (h1.fwdDiff.mono (IsBigO.of_bound 3 ?_)).congr fun j => Eventually.of_forall fun n => ?_
  · filter_upwards [hN, H.eventually_pos, h0.eventually_le_const one_pos] with n hN hn h2
    have hN' : (0 : ℝ) < N n := by exact_mod_cast hN
    have h3 : (N n : ℝ) * treeScale 2 N n = 1 + N n / n + (N n / n) ^ 2 := by
      unfold treeScale
      norm_num
      field_simp
    have h4 : (N n / n : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h2
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (treeScale_nonneg _ _ _)),
      Real.norm_of_nonneg (by positivity)]
    calc (N n : ℝ) * (N n / n) * treeScale 2 N n = (N n : ℝ) * treeScale 2 N n * (N n / n) := by
          ring
      _ ≤ 3 * (N n / n) := by rw [h3]; gcongr; linarith
  · simp only [fwdDiff]; push_cast; ring

/-- For the trees of order `1`, the mean value decreases by `1 - O(N² / n²)` when one is taken
away. -/
theorem TreeRegime.diffOrder_step_one (H : TreeRegime 1 N l) (hN : ∀ᶠ n in l, 0 < N n)
    (h0 : Tendsto (fun n => (N n : ℝ) / n) l (𝓝 0)) :
    DiffOrder l (treeScale 1 N) (fun n => ((N n : ℝ) / n) ^ 2)
      fun n j => 1 + treeMeanSeq 1 n (N n) (j + 1) - treeMeanSeq 1 n (N n) j := by
  have h1 : DiffOrder l (treeScale 1 N) (fun n => (n : ℝ) * (N n / n) ^ 2)
      fun n j => treeMeanSeq 1 n (N n) j + j - n + 2 * N n := by
    refine H.diffOrder_of_disc fun _ => ⟨fun n z => treeMeanExt 1 n (N n) z + z - n + 2 * N n,
      ?_, ?_, fun j _ => ?_⟩
    · filter_upwards [H.differentiableOn_treeMeanExt] with n h1
      exact ((h1.add differentiableOn_id).sub_const _).add_const _
    · have h2 := ((Complex.exp_sub_sum_range_isBigO_pow 2).comp_tendsto (by
        simpa using (H.tendsto_two_mul_edges_div h0).neg)).trans
          ((H.isBigO_two_mul_edges_div.neg_left).pow 2)
      refine (H.isBigO_points.mul h2).congr' ?_ EventuallyEq.rfl
      filter_upwards [H.points_ne_zero] with p hP
      have h3 : edgesExt 1 (N p.1) p.2 = N p.1 := by simp [edgesExt]
      have h5 : pointsExt 1 p.1 p.2 = p.1 - p.2 := by simp [pointsExt]
      have h4 : treeMeanExt 1 p.1 (N p.1) p.2 = pointsExt 1 p.1 p.2 *
          Complex.exp (-(2 * edgesExt 1 (N p.1) p.2 / pointsExt 1 p.1 p.2)) := by
        rw [treeMeanExt]
        simp
      simp only [Function.comp_apply, sum_range_succ, range_zero, sum_empty, Nat.factorial]
      rw [h4, h3, mul_sub]
      have h6 : pointsExt 1 p.1 p.2 * (0 + (-(2 * (N p.1 : ℂ) / pointsExt 1 p.1 p.2)) ^ 0 /
          ((1 : ℕ) : ℂ) + (-(2 * (N p.1 : ℂ) / pointsExt 1 p.1 p.2)) ^ 1 /
            (((0 + 1) * 1 : ℕ) : ℂ)) = pointsExt 1 p.1 p.2 - 2 * N p.1 := by
        push_cast
        field_simp
        ring
      rw [h6]
      linear_combination (-1 : ℂ) * h5
    · filter_upwards [H.treeMeanExt_eq j] with n h2
      rw [h2]; push_cast; rfl
  refine (h1.fwdDiff.mono (IsBigO.of_bound 2 ?_)).congr fun j => Eventually.of_forall fun n => ?_
  · filter_upwards [hN, H.eventually_pos, h0.eventually_le_const one_pos] with n hN hn h2
    have hN' : (0 : ℝ) < N n := by exact_mod_cast hN
    have h3 : (n : ℝ) * treeScale 1 N n = 1 + N n / n := by
      unfold treeScale
      norm_num
      field_simp
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (treeScale_nonneg _ _ _)),
      Real.norm_of_nonneg (by positivity)]
    calc (n : ℝ) * ((N n : ℝ) / n) ^ 2 * treeScale 1 N n =
          (n : ℝ) * treeScale 1 N n * ((N n : ℝ) / n) ^ 2 := by ring
      _ ≤ 2 * ((N n : ℝ) / n) ^ 2 := by rw [h3]; gcongr; linarith
  · simp only [fwdDiff]; push_cast; ring

/-! ### The range of Theorem 2b -/

/-- The conditions of `Erdos1960.TreeRegime.tendsto_treeCentralMoment`: the variance tends to
infinity, and the differences of the mean value are small against `s_k²`. -/
structure VarianceRegime (k : ℕ) (N : ℕ → ℕ) (l : Filter ℕ) : Prop where
  /-- The variance tends to infinity. -/
  variance : Tendsto (fun n => varianceRatio k (2 * N n / n) * treeMean k n (N n)) l atTop
  /-- The scale is small against the factor `s_k²`. -/
  scale : treeScale k N =o[l] fun n => varianceRatio k (2 * N n / n)
  /-- The differences of the mean value, plus `1`, are of the order of the factor `s_k²`. -/
  diff : DiffOrder l (Erdos1960.treeScale k N) (fun n => varianceRatio k (2 * N n / n))
    fun n j => 1 + treeMeanSeq k n (N n) (j + 1) - treeMeanSeq k n (N n) j

/-- The conditions hold when the factor `s_k²` has a positive limit. -/
theorem TreeRegime.varianceRegime_of_tendsto (H : TreeRegime k N l)
    (hM : Tendsto (fun n => treeMean k n (N n)) l atTop) {L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun n => varianceRatio k (2 * N n / n)) l (𝓝 L)) : VarianceRegime k N l := by
  have h1 : (fun _ : ℕ => (1 : ℝ)) =O[l] fun n => varianceRatio k (2 * N n / n) := by
    refine IsBigO.of_bound (2 / L) ?_
    filter_upwards [h.eventually_const_lt (show L / 2 < L by linarith)] with n hn
    rw [norm_one, Real.norm_of_nonneg (by linarith), div_mul_eq_mul_div, le_div_iff₀ hL]
    linarith
  refine ⟨h.pos_mul_atTop hL hM, ((isLittleO_one_iff ℝ).2 H.tendsto_treeScale).trans_isBigO h1, ?_⟩
  have h2 : DiffOrder l (treeScale k N) (fun _ => (1 : ℝ)) fun n => Δ_[1] (treeMeanSeq k n (N n)) :=
    H.diffOrder_treeMeanSeq.fwdDiff.mono H.isBigO_treeMean_mul_treeScale
  refine (((DiffOrder.const (isBigO_refl _ _)).add h2).mono h1).congr fun j =>
    Eventually.of_forall fun n => ?_
  simp only [fwdDiff]; ring

/-- The bounds for the trees of order `2`, when `N/n` tends to `0` and `N²/n` tends to infinity. -/
theorem TreeRegime.varianceRegime_two (H : TreeRegime 2 N l) (hN : ∀ᶠ n in l, 0 < N n)
    (h0 : Tendsto (fun n => (N n : ℝ) / n) l (𝓝 0))
    (hs : Tendsto (fun n => (N n : ℝ) ^ 2 / n) l atTop) : VarianceRegime 2 N l := by
  have h1 : ∀ᶠ n in l, (N n : ℝ) / n ≤ varianceRatio 2 (2 * N n / n) := by
    filter_upwards [hN, H.eventually_pos, h0.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)]
      with n hN hn h2
    have hN' : (0 : ℝ) < N n := by exact_mod_cast hN
    refine (le_of_eq ?_).trans (le_varianceRatio_two (t := 2 * N n / n) (by positivity) ?_)
    · ring
    · rw [mul_div_assoc]; linarith
  have h2 : (fun n => (N n : ℝ) / n) =O[l] fun n => varianceRatio 2 (2 * N n / n) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [h1] with n hn
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact hn.trans (le_abs_self _)
  refine ⟨?_, IsLittleO.trans_isBigO ?_ h2, (H.diffOrder_step_two hN h0).mono h2⟩
  · refine tendsto_atTop_mono' l ?_ (hs.atTop_div_const two_pos)
    filter_upwards [hN, H.eventually_pos, h1,
      h0.eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num)] with n hN hn h3 h4
    have hN' : (0 : ℝ) < N n := by exact_mod_cast hN
    have h5 : treeMean 2 n (N n) = N n * Real.exp (-(4 * (N n / n))) := by
      rw [treeMean, m]
      simp only [Nat.factorial]
      norm_num
      rw [show (2 : ℝ) * (2 * N n / n) = 4 * (N n / n) by ring]
      field_simp
    have h6 : (1 : ℝ) / 2 ≤ Real.exp (-(4 * (N n / n))) := by
      have := Real.add_one_le_exp (-(4 * ((N n : ℝ) / n)))
      linarith
    calc (N n : ℝ) ^ 2 / n / 2 = N n / n * (N n * (1 / 2)) := by ring
      _ ≤ varianceRatio 2 (2 * N n / n) * treeMean 2 n (N n) := by
          rw [h5]
          gcongr
          exact (by positivity : (0 : ℝ) ≤ N n / n).trans h3
  · refine (isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [hN, H.eventually_pos] with n hN hn h
      have hN' : (0 : ℝ) < N n := by exact_mod_cast hN
      exact absurd h (by positivity)
    · have h3 := ((tendsto_inv_atTop_zero.comp hs).add (tendsto_inv_atTop_zero.comp
        (H.edges (by norm_num)))).add H.tendsto_inv
      rw [add_zero, add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [hN, H.eventually_pos] with n hN hn
      have hN' : (0 : ℝ) < N n := by exact_mod_cast hN
      simp only [Function.comp_apply, Erdos1960.treeScale]
      norm_num
      field_simp

/-- The bounds for the isolated points, when `N/n` tends to `0` and `N²/n` tends to infinity. -/
theorem TreeRegime.varianceRegime_one (H : TreeRegime 1 N l) (hN : ∀ᶠ n in l, 0 < N n)
    (h0 : Tendsto (fun n => (N n : ℝ) / n) l (𝓝 0))
    (hs : Tendsto (fun n => (N n : ℝ) ^ 2 / n) l atTop) : VarianceRegime 1 N l := by
  have h1 : ∀ᶠ n in l, 4 / 5 * ((N n : ℝ) / n) ^ 2 ≤ varianceRatio 1 (2 * N n / n) := by
    filter_upwards [hN, H.eventually_pos, h0.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)]
      with n hN hn h2
    have hN' : (0 : ℝ) < N n := by exact_mod_cast hN
    refine (le_of_eq ?_).trans (le_varianceRatio_one (t := 2 * N n / n) (by positivity) ?_)
    · ring
    · rw [mul_div_assoc]; linarith
  have h2 : (fun n => ((N n : ℝ) / n) ^ 2) =O[l] fun n => varianceRatio 1 (2 * N n / n) := by
    refine IsBigO.of_bound (5 / 4) ?_
    filter_upwards [h1] with n hn
    rw [Real.norm_of_nonneg (by positivity)]
    have := hn.trans (le_abs_self _)
    rw [← Real.norm_eq_abs] at this
    linarith
  have hN2 : Tendsto (fun n => (N n : ℝ)) l atTop := by
    have h3 : Tendsto (fun n => √((N n : ℝ) ^ 2)) l atTop := by
      refine Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono' l ?_ hs)
      filter_upwards [H.points.eventually_ge_atTop 1] with n hn
      exact div_le_self (sq_nonneg _) hn
    exact h3.congr fun n => Real.sqrt_sq (Nat.cast_nonneg _)
  refine ⟨?_, IsLittleO.trans_isBigO ?_ h2, (H.diffOrder_step_one hN h0).mono h2⟩
  · refine tendsto_atTop_mono' l ?_ (hs.const_mul_atTop (show (0 : ℝ) < 2 / 5 by norm_num))
    filter_upwards [hN, H.eventually_pos, h1,
      h0.eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num)] with n hN hn h3 h4
    have hN' : (0 : ℝ) < N n := by exact_mod_cast hN
    have h5 : treeMean 1 n (N n) = n * Real.exp (-(2 * (N n / n))) := by
      rw [treeMean, m]
      simp only [Nat.factorial]
      norm_num
      exact Or.inl (mul_div_assoc _ _ _)
    have h6 : (1 : ℝ) / 2 ≤ Real.exp (-(2 * (N n / n))) := by
      have := Real.add_one_le_exp (-(2 * ((N n : ℝ) / n)))
      linarith
    calc 2 / 5 * ((N n : ℝ) ^ 2 / n) = 4 / 5 * ((N n : ℝ) / n) ^ 2 * (n * (1 / 2)) := by
          field_simp; norm_num
      _ ≤ varianceRatio 1 (2 * N n / n) * treeMean 1 n (N n) := by
          rw [h5]
          gcongr
          exact (by positivity : (0 : ℝ) ≤ 4 / 5 * ((N n : ℝ) / n) ^ 2).trans h3
  · refine (isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [hN, H.eventually_pos] with n hN hn h
      have hN' : (0 : ℝ) < N n := by exact_mod_cast hN
      exact absurd h (by positivity)
    · have h3 := (tendsto_inv_atTop_zero.comp hs).add (tendsto_inv_atTop_zero.comp hN2)
      rw [add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [hN, H.eventually_pos] with n hN hn
      have hN' : (0 : ℝ) < N n := by exact_mod_cast hN
      simp only [Function.comp_apply, Erdos1960.treeScale]
      norm_num
      field_simp

/-- Along an ultrafilter the quotient `N / n` has a limit in `[0, ∞]`, and the conditions hold in
each case. -/
theorem varianceRegime_ultrafilter (hk : 1 ≤ k) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hM : Tendsto (fun n => treeMean k n (N n)) U atTop)
    (hs : k ≤ 2 → Tendsto (fun n => (N n : ℝ) ^ 2 / n) U atTop) :
    TreeRegime k N U ∧ (∀ᶠ n in (U : Filter ℕ), 0 < N n) ∧ VarianceRegime k N U := by
  have H := regime_of_tendsto hk hU hM
  have hN : ∀ᶠ n in (U : Filter ℕ), 0 < N n := by
    rcases Nat.lt_or_ge 2 k with h | h
    · filter_upwards [(H.edges (by omega)).eventually_gt_atTop 0] with n hn
      exact_mod_cast hn
    · filter_upwards [(hs h).eventually_gt_atTop 0] with n hn
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0] at hn
      simp at hn
  refine ⟨H, hN, ?_⟩
  by_cases h : Tendsto (fun n => 2 * (N n : ℝ) / n) U atTop
  · exact H.varianceRegime_of_tendsto hM one_pos ((tendsto_varianceRatio_atTop hk).comp h)
  · rw [Filter.tendsto_atTop] at h
    push Not at h
    obtain ⟨A, hA⟩ := h
    have h1 : ∀ᶠ n in (U : Filter ℕ), 2 * (N n : ℝ) / n ∈ Set.Icc 0 A := by
      filter_upwards [hA] with n hn
      exact ⟨by positivity, hn.le⟩
    obtain ⟨c, hc, h2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A)).ultrafilter_le_nhds'
      (U.map fun n => 2 * (N n : ℝ) / n) h1
    have h3 : Tendsto (fun n => 2 * (N n : ℝ) / n) U (𝓝 c) := h2
    rcases eq_or_lt_of_le hc.1 with h4 | h4
    · rw [← h4] at h3
      have h5 : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 0) := by
        have := h3.div_const 2
        rw [zero_div] at this
        exact this.congr fun n => by ring
      rcases Nat.lt_or_ge 2 k with h6 | h6
      · refine H.varianceRegime_of_tendsto hM one_pos ((tendsto_varianceRatio_zero h6).comp
          (tendsto_nhdsWithin_iff.2 ⟨h3, ?_⟩))
        filter_upwards [hN, H.eventually_pos] with n hN hn
        have hN' : (0 : ℝ) < N n := by exact_mod_cast hN
        exact Set.mem_Ioi.2 (by positivity)
      · obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
        · exact H.varianceRegime_one hN h5 (hs h6)
        · exact H.varianceRegime_two hN h5 (hs h6)
    · exact H.varianceRegime_of_tendsto hM (varianceRatio_pos_of_pos hk h4)
        ((continuousAt_varianceRatio h4.ne').tendsto.comp h3)

/-- The variance tends to infinity in the range of Theorem 2b. -/
theorem tendsto_varianceRatio_mul_treeMean (hk : 1 ≤ k)
    (hM : Tendsto (fun n => treeMean k n (N n)) atTop atTop)
    (hs : k ≤ 2 → Tendsto (fun n => (N n : ℝ) ^ 2 / n) atTop atTop) :
    Tendsto (fun n => varianceRatio k (2 * N n / n) * treeMean k n (N n)) atTop atTop :=
  (tendsto_iff_ultrafilter _ _ _).2 fun U hU =>
    (varianceRegime_ultrafilter hk U hU (hM.mono_left hU) fun h => (hs h).mono_left hU).2.2.variance

/-- The normalized central moments of the number of isolated trees of order `k` tend to the moments
of the normal distribution in the range of Theorem 2b. -/
theorem tendsto_treeCentralMoment (hk : 1 ≤ k)
    (hM : Tendsto (fun n => treeMean k n (N n)) atTop atTop)
    (hs : k ≤ 2 → Tendsto (fun n => (N n : ℝ) ^ 2 / n) atTop atTop) (r : ℕ) :
    Tendsto (fun n => treeCentralMoment k n (N n) r 0 /
      √(varianceRatio k (2 * N n / n) * treeMean k n (N n)) ^ r) atTop (𝓝 (normalMoment r)) :=
  (tendsto_iff_ultrafilter _ _ _).2 fun U hU => by
    obtain ⟨H, hN, hV⟩ := varianceRegime_ultrafilter hk U hU (hM.mono_left hU)
      fun h => (hs h).mono_left hU
    exact H.tendsto_treeCentralMoment hN (hM.mono_left hU) hV.variance hV.scale hV.diff r

end Erdos1960
