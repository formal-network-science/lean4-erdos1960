module

public import Erdos1960.Model.Exploration

/-! # Section 6: the sizes of the components a little above `n/2` edges

For `N ≤ n/2 + O(n^{2/3} (log n)^{1/3})` the mean value of `∑_v |C(v)|`, the sum of the squares of
the sizes of the components, is `O(n^{4/3} (log n)^{2/3})`. The bound is not in the paper. It is the
bound of the exploration of a component, for an excess `λ n / 4` of the number of edges over `n/2`,
where `λ` is not small against `n^{-1/3}`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset

/-- For `N ≤ n/2 + λ n / 4`, where `4 n^{-1/3} ≤ λ ≤ 1/16`, the mean value of `∑_v |C(v)|` is at
most `2 n (256 λ² n + 1 / (2λ))`. -/
theorem mean_sum_componentSize_le_window {n N : ℕ} {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1 / 16)
    (hln : 64 ≤ l ^ 3 * n) (hN : (N : ℝ) ≤ n / 2 + l * n / 4) :
    mean n N (fun G => ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ)) ≤
      2 * (n * (256 * l ^ 2 * n + 1 / (2 * l))) := by
  -- `n` is large
  have hl3 : l ^ 3 ≤ 1 / 4096 := by
    calc l ^ 3 ≤ (1 / 16) ^ 3 := pow_le_pow_left₀ hl.le hl1 3
      _ = 1 / 4096 := by norm_num
  have hn1 : (262144 : ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hn0 : (0 : ℝ) < n := by linarith
  have hn : 48 ≤ n := by exact_mod_cast (by linarith : (48 : ℝ) ≤ n)
  have hl2 : 1024 ≤ l ^ 2 * n := by
    have h1 : l ^ 3 * n = l * (l ^ 2 * n) := by ring
    have h2 : 0 ≤ l ^ 2 * n := by positivity
    nlinarith
  have hpn : (1 + l) / n * n = 1 + l := by field_simp
  have hM : ((n.choose 2 : ℕ) : ℝ) * ((1 + l) / n) = (n - 1) / 2 * (1 + l) := by
    rw [Nat.cast_choose_two ℝ]; field_simp
  have hs : √(2 * n : ℝ) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
  have hs1 : √(2 * n : ℝ) ≤ l * n / 8 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : (l * n / 8) ^ 2 = l ^ 2 * n * n / 64 := by ring
    rw [h1]
    nlinarith
  have hln1 : 16384 ≤ l * n := by nlinarith
  have h1 := mean_sum_component_le (n := n) (N := N) (p := (1 + l) / n) (d := √(2 * n : ℝ))
    (by omega) (by positivity) (by rw [div_le_one hn0]; linarith) (by positivity)
    (by rw [hM, hs]; nlinarith) (by rw [hM]; nlinarith) (g := fun t => (t : ℝ))
    (fun t => Nat.cast_nonneg t) Nat.mono_cast
  refine h1.trans ?_
  gcongr
  exact exploreMean_id_le_critical hn hl hl1 hpn (by linarith)

/-- For `N ≤ n/2 + O(n^{2/3} (log n)^{1/3})` the mean value of `∑_v |C(v)|` is
`O(n^{4/3} (log n)^{2/3})`. -/
theorem mean_sum_componentSize_le_log (a : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ N : ℕ,
    (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log n ^ (1 / 3 : ℝ) →
      mean n N (fun G => ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ)) ≤
        C * ((n : ℝ) ^ (2 / 3 : ℝ) * Real.log n ^ (1 / 3 : ℝ)) ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 4 * (|a| + 1) := ⟨_, rfl⟩
  have hc4 : 4 ≤ c := by rw [hc]; linarith [abs_nonneg a]
  have hc0 : 0 < c := by linarith
  refine ⟨2 * (256 * c ^ 2 + 1), by positivity, ?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hlogn : ∀ᶠ n : ℕ in atTop, (16 * c) ^ 3 * Real.log n ≤ n := by
    have h1 := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).def
      (by positivity : 0 < ((16 * c) ^ 3)⁻¹)
    filter_upwards [h1, hlog] with n h1 h2
    simp only [Function.comp_apply, id] at h1
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Nat.cast_nonneg _),
      inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [hlog, hlogn, eventually_gt_atTop 0] with n hlog hlogn hn N hN
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog0 : 0 < Real.log n := by linarith
  -- the cube roots of `n` and of `log n`
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (n : ℝ) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.log n ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hw1 : 1 ≤ w := by rw [hw]; exact Real.one_le_rpow hlog (by norm_num)
  have hw0 : 0 < w := by linarith
  have hr3 : r ^ 3 = n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hr2 : (n : ℝ) ^ (2 / 3 : ℝ) = r ^ 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hw3 : w ^ 3 = Real.log n := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hlog0.le]; norm_num
  rw [← hw, hr2] at hN ⊢
  have hcw : 16 * c * w ≤ r := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hr0.le ?_
    rw [mul_pow, hw3, hr3]
    exact hlogn
  have h1 := mean_sum_componentSize_le_window (n := n) (N := N) (l := c * w / r) (by positivity)
    (by rw [div_le_iff₀ hr0]; linarith) (by
      have h2 : (c * w / r) ^ 3 * n = c ^ 3 * w ^ 3 := by rw [← hr3]; field_simp
      have h3 : (4 : ℝ) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by norm_num) hc4 3
      have h4 : 1 ≤ w ^ 3 := one_le_pow₀ hw1
      rw [h2]
      nlinarith) (by
      refine hN.trans ?_
      have h2 : c * w / r * n / 4 = (|a| + 1) * r ^ 2 * w := by rw [← hr3, hc]; field_simp
      rw [h2]
      have h3 : a * r ^ 2 * w ≤ |a| * r ^ 2 * w := by gcongr; exact le_abs_self a
      have h4 : 0 ≤ r ^ 2 * w := by positivity
      linarith)
  refine h1.trans ?_
  have h2 : 2 * (n * (256 * (c * w / r) ^ 2 * n + 1 / (2 * (c * w / r)))) =
      2 * (256 * c ^ 2 + 1 / (2 * c * w ^ 3)) * (r ^ 2 * w) ^ 2 := by
    rw [← hr3]; field_simp
  rw [h2]
  have h3 : 1 / (2 * c * w ^ 3) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : 1 ≤ w ^ 3 := one_le_pow₀ hw1
    nlinarith
  gcongr

end Erdos1960
