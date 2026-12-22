module

public import Erdos1960.Section3.Bounds
public import Erdos1960.Section5.ComplexComponents
public import Erdos1960.Section5.CriticalSum
public import Erdos1960.Section5.CyclePoints
public import Erdos1960.Section5.SeriesLimit
public import Erdos1960.Section5.Theorem5a
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Section 5: Theorems 5c, 5d and 5e

The mean number of the points that belong to cycles, and of those that belong to components with
exactly one cycle. When `N ~ cn` with `c < 1/2`, all components are, with probability tending to
`1`, trees or components with exactly one cycle. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

variable {c : ℝ} {N : ℕ → ℕ}

/-- The limit of a sum over `3 ≤ k ≤ n` whose terms have limits and a summable bound. -/
private theorem tendsto_sum_of_dominated {f : ℕ → ℕ → ℝ} {g bound : ℕ → ℝ}
    (h0 : ∀ᶠ n in atTop, ∀ k, n < k → f n k = 0) (hb : Summable bound)
    (hlim : ∀ k, 3 ≤ k → Tendsto (fun n => f n k) atTop (𝓝 (g k)))
    (hbd : ∀ᶠ n in atTop, ∀ k, 3 ≤ k → |f n k| ≤ bound k) :
    Tendsto (fun n => ∑ k ∈ Icc 3 n, f n k) atTop (𝓝 (∑' k, g (k + 3))) := by
  have h1 : Tendsto (fun n => ∑' k, f n (k + 3)) atTop (𝓝 (∑' k, g (k + 3))) :=
    tendsto_tsum_of_dominated_convergence ((summable_nat_add_iff 3).2 hb)
      (fun k => hlim _ (by omega)) (hbd.mono fun n h k => h _ (by omega))
  exact h1.congr' (h0.mono fun n h => (sum_Icc_three_eq_tsum h).symm)

/-- The step `∑ k M(γ_k) → (2c)³ / 2(1 - 2c)` in the proof of Theorem 5c. -/
theorem tendsto_sum_mul_mean_cycleCount (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => ∑ k ∈ Icc 3 n, k * mean n (N n) fun G => (cycleCount k G : ℝ)) atTop
      (𝓝 (4 * c ^ 3 / (1 - 2 * c))) := by
  have hsum : ∑' k : ℕ, (2 * c) ^ (k + 3) / 2 = 4 * c ^ 3 / (1 - 2 * c) := by
    have h1 := (hasSum_geometric_of_lt_one (r := 2 * c) (by linarith) (by linarith)).mul_left
      ((2 * c) ^ 3 / 2)
    rw [← h1.tsum_eq.trans (?_ : _ = 4 * c ^ 3 / (1 - 2 * c))]
    · exact tsum_congr fun k => by ring
    · have : 1 - 2 * c ≠ 0 := by linarith
      field_simp
      ring
  rw [← hsum]
  obtain ⟨ϱ, hϱ, hϱ1⟩ := exists_between (show 2 * c < 1 by linarith)
  have hϱ0 : 0 < ϱ := by linarith
  refine tendsto_sum_of_dominated (g := fun k : ℕ => (2 * c) ^ k / 2) (bound := fun k => ϱ ^ k)
    ?_ (summable_geometric_of_lt_one hϱ0.le hϱ1) (fun k hk => ?_) ?_
  · filter_upwards [admissible_of_tendsto_div hN, eventually_ge_atTop 2] with n h1 h2 k hk
    rw [mean_cycleCount_eq_zero (by omega) h1 hk, mul_zero]
  · have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have h1 := (tendsto_mean_cycleCount hc hN hk).const_mul (k : ℝ)
    rwa [show (k : ℝ) * ((2 * c) ^ k / (2 * k)) = (2 * c) ^ k / 2 by field_simp] at h1
  · filter_upwards [eventually_ge_atTop 2, admissible_of_tendsto_div hN,
      (tendsto_two_mul_div hN).eventually_le_const hϱ] with n h1 h2 h3 k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h4 : 0 ≤ mean n (N n) fun G => (cycleCount k G : ℝ) :=
      mean_nonneg fun _ _ => Nat.cast_nonneg _
    rw [abs_of_nonneg (by positivity)]
    calc (k : ℝ) * mean n (N n) (fun G => (cycleCount k G : ℝ))
        ≤ k * ((2 * N n / n : ℝ) ^ k / k) := by gcongr; exact mean_cycleCount_le_two hk h1 h2
      _ = (2 * N n / n : ℝ) ^ k := by field_simp
      _ ≤ ϱ ^ k := by gcongr

/-- **Theorem 5c** (`thm:5c`). If `N(n) ~ cn` with `0 < c < 1/2`, then the mean number of points
which belong to some cycle tends to `4c³ / (1 - 2c)`.

Departure from the paper: the paper compares the mean value with `∑ k M(γ_k)` because two cycles
have a common point with a probability that tends to `0`, by Theorem 1. A small probability gives no
bound for the difference of the mean values. Here the sum is an upper bound, and for the cycles of
bounded order it is also a lower bound up to `o(1)`, because the mean number of the pairs of such
cycles with a common point tends to `0`. The bounded orders give the limit up to any `ε > 0`. -/
theorem theorem5c (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => mean n (N n) fun G => (cyclePoints G : ℝ)) atTop
      (𝓝 (4 * c ^ 3 / (1 - 2 * c))) := by
  classical
  have hup := tendsto_sum_mul_mean_cycleCount hc hc' hN
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- the cycles of bounded order give almost all of the limit
    have hsum : HasSum (fun k : ℕ => (2 * c) ^ (k + 3) / 2) (4 * c ^ 3 / (1 - 2 * c)) := by
      have h1 := (hasSum_geometric_of_lt_one (r := 2 * c) (by linarith) (by linarith)).mul_left
        ((2 * c) ^ 3 / 2)
      convert h1 using 1
      · funext k; ring
      · have : 1 - 2 * c ≠ 0 := by linarith
        field_simp
        ring
    obtain ⟨m, hm⟩ := (hsum.tendsto_sum_nat.eventually_const_lt ha).exists
    have hK : a < ∑ k ∈ Icc 3 (m + 2), (2 * c) ^ k / 2 := by
      refine hm.trans_eq (sum_nbij' (fun k => k + 3) (fun k => k - 3) ?_ ?_ ?_ ?_ ?_)
      · intro k hk; simp only [mem_range] at hk; simp only [mem_Icc]; omega
      · intro k hk; simp only [mem_Icc] at hk; simp only [mem_range]; omega
      · intro k _; simp
      · intro k hk; simp only [mem_Icc] at hk; omega
      · intro k _; rfl
    have h1 : Tendsto (fun n => ∑ k ∈ Icc 3 (m + 2),
        k * mean n (N n) fun G => (cycleCount k G : ℝ)) atTop
          (𝓝 (∑ k ∈ Icc 3 (m + 2), (2 * c) ^ k / 2)) := by
      refine tendsto_finsetSum _ fun k hk => ?_
      rw [mem_Icc] at hk
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have h1 := (tendsto_mean_cycleCount hc hN hk.1).const_mul (k : ℝ)
      rwa [show (k : ℝ) * ((2 * c) ^ k / (2 * k)) = (2 * c) ^ k / 2 by field_simp] at h1
    have h2 := h1.sub ((tendsto_mean_meetingPairs hN (m + 2)).const_mul ((m + 2 : ℕ) : ℝ))
    rw [mul_zero, sub_zero] at h2
    filter_upwards [h2.eventually_const_lt hK, eventually_ge_atTop (m + 2)] with n h3 h4
    refine h3.trans_le ?_
    rw [sub_le_iff_le_add, ← mean_const_mul, ← mean_add]
    simp_rw [← mean_const_mul]
    rw [← mean_sum]
    refine mean_mono fun G _ => ?_
    exact_mod_cast sum_mul_cycleCount_le h4 G
  · filter_upwards [hup.eventually_lt_const hb] with n h1
    refine lt_of_le_of_lt ?_ h1
    simp_rw [← mean_const_mul]
    rw [← mean_sum]
    refine mean_mono fun G _ => ?_
    exact_mod_cast cyclePoints_le G

/-- A connected graph has as many edges as points if and only if it contains exactly one cycle. -/
theorem connected_edges_eq_iff {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    G.edgeSet.ncard = Nat.card V ↔ allCycles G = 1 :=
  ncard_edgeSet_eq_card_iff hG

/-- The components with as many edges as points are those that contain exactly one cycle. -/
theorem edgesOf_eq_iff {n : ℕ} {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent) :
    edgesOf C = C.supp.ncard ↔ allCycles (G.induce C.supp) = 1 := by
  have h1 : (G.induce C.supp).Connected := C.connected_toSimpleGraph
  rw [← connected_edges_eq_iff h1, Nat.card_coe_set_eq, edgesOf]

/-- **Theorem 5d** (`thm:5d`), (5.9). If `N(n) ~ cn` with `c > 0`, `c ≠ 1/2`, then the mean number
of those points which belong to components containing exactly one cycle tends to
`(1/2) ∑_{k ≥ 3} (2c e^{-2c})^k (1 + k/1! + k²/2! + … + k^{k-3} / (k-3)!)`.

The limits of the terms are those of (3.11). The limit of the sum follows because `k M(δ_k)` has a
bound that decreases exponentially with `k` and does not depend on `n`. -/
theorem theorem5d (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => mean n (N n) fun G => (unicyclicPoints G : ℝ)) atTop
      (𝓝 (unicyclicSeries c)) := by
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : ℝ, (b < 1 / 2 ∨ 1 / 2 < a) ∧ a < c ∧ c < b := by
    rcases lt_or_gt_of_ne hc' with h | h
    · exact ⟨0, (c + 1 / 2) / 2, Or.inl (by linarith), hc, by linarith⟩
    · exact ⟨(c + 1 / 2) / 2, c + 1, Or.inr (by linarith), by linarith, by linarith⟩
  obtain ⟨C, ϱ, hC0, hϱ0, hϱ1, hC⟩ := mean_componentCount_le_pow hab
  have hs : unicyclicSeries c = ∑' k : ℕ, ((k + 3 : ℕ) : ℝ) * unicyclicParameter (k + 3) c := by
    rw [unicyclicSeries, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hk0 : ((k + 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k + 3 ≠ 0)
    rw [unicyclicParameter, show k + 3 - 2 = k + 1 by omega]
    field_simp
  rw [hs]
  simp_rw [mean_unicyclicPoints_eq]
  refine tendsto_sum_of_dominated (g := fun k : ℕ => k * unicyclicParameter k c)
    (bound := fun k => C * ϱ ^ k) (.of_forall fun n k hk => ?_)
    ((summable_geometric_of_lt_one hϱ0.le hϱ1).mul_left C)
    (fun k hk => (tendsto_mean_componentCount hc hN hk).const_mul _) ?_
  · rw [mean_componentCount_eq_zero hk, mul_zero]
  · filter_upwards [eventually_gt_atTop 0, admissible_of_tendsto_div hN, hN.eventually_const_le ha,
      hN.eventually_le_const hb] with n h1 h2 h3 h4 k hk
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h5 : 0 ≤ mean n (N n) fun G => (componentCount k k G : ℝ) :=
      mean_nonneg fun _ _ => Nat.cast_nonneg _
    rw [abs_of_nonneg (by positivity)]
    calc (k : ℝ) * mean n (N n) (fun G => (componentCount k k G : ℝ))
        ≤ k * (C / k * ϱ ^ k) := by
          gcongr
          exact hC n (N n) k hk h2 ((le_div_iff₀ hn0).1 h3) ((div_le_iff₀ hn0).1 h4)
      _ = C * ϱ ^ k := by field_simp

/-- The series in (5.9) converges for `c ≠ 1/2`. -/
theorem summable_unicyclicSeries (hc : 0 < c) (hc' : c ≠ 1 / 2) :
    Summable fun k : ℕ => (2 * c * Real.exp (-(2 * c))) ^ (k + 3) *
      ∑ j ∈ range (k + 1), ((k + 3 : ℕ) : ℝ) ^ j / j.factorial := by
  have h1 : 2 * c * Real.exp (1 - 2 * c) < 1 := by
    have h2 := Real.add_one_lt_exp (x := 2 * c - 1) (fun h => hc' (by linarith))
    calc 2 * c * Real.exp (1 - 2 * c) < Real.exp (2 * c - 1) * Real.exp (1 - 2 * c) := by
          gcongr; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_nat_add_iff 3).2 (summable_geometric_of_lt_one (by positivity) h1))
  calc (2 * c * Real.exp (-(2 * c))) ^ (k + 3) *
        ∑ j ∈ range (k + 1), ((k + 3 : ℕ) : ℝ) ^ j / j.factorial
      ≤ (2 * c * Real.exp (-(2 * c))) ^ (k + 3) * Real.exp ((k + 3 : ℕ) : ℝ) := by
        gcongr
        exact Real.sum_le_exp_of_nonneg (Nat.cast_nonneg _) _
    _ = (2 * c * Real.exp (1 - 2 * c)) ^ (k + 3) := by
        rw [sub_eq_neg_add, Real.exp_add, ← mul_assoc, mul_pow _ (Real.exp 1),
          ← Real.exp_natCast_mul, mul_one]

/-- **Section 5** (`thm:5d:critical:sum`), a step of the proof of (5.10). For
`N = n/2 + o(n^{2/3})`, `M(ϑ_{n,N}) ~ (1/4) ∑ e^{-k³/6n²}`, by (3.14). The paper prints
`e^{-k³/n²}`. -/
theorem mean_unicyclicPoints_isEquivalent
    (hN : (fun n => (N n : ℝ) - n / 2) =o[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) :
    (fun n => mean n (N n) fun G => (unicyclicPoints G : ℝ)) ~[atTop] fun n : ℕ =>
      1 / 4 * ∑ k ∈ Icc 3 n, Real.exp (-(k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2)) := by
  refine IsEquivalent.trans ?_ sum_exp_cube_isEquivalent.symm
  simp_rw [mean_unicyclicPoints_eq]
  -- `N = n/2 + δ n^{2/3}`, where `δ` tends to `0`
  set δ : ℕ → ℝ := fun n => ((N n : ℝ) - n / 2) / (n : ℝ) ^ (2 / 3 : ℝ) with hδ
  have hδ0 : Tendsto δ atTop (𝓝 0) := hN.tendsto_div_nhds_zero
  have hs0 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) :=
    tendsto_rpow_two_thirds.eventually_gt_atTop 0
  have hn0 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n := by
    filter_upwards [eventually_gt_atTop 0] with n hn using by exact_mod_cast hn
  have hNδ : ∀ᶠ n : ℕ in atTop, (N n : ℝ) = n / 2 + δ n * (n : ℝ) ^ (2 / 3 : ℝ) := by
    filter_upwards [hs0] with n h1
    simp only [hδ]
    field_simp
    ring
  have hN2 : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2)) := by
    have h1 := (hδ0.mul tendsto_rpow_two_thirds_div).const_add (1 / 2)
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hn0, hNδ] with n h2 h3
    rw [h3]
    field_simp
  obtain ⟨C, ϱ, hC0, hϱ0, hC⟩ := mean_componentCount_le_critical 1
  refine sum_isEquivalent_of_critical hC0 hϱ0 ?_ fun y hy => ?_
  · filter_upwards [admissible_of_tendsto_div hN2, hNδ, hδ0.eventually_le_const one_pos, hs0]
      with n h1 h2 h3 h4 k hk _
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h5 : 0 ≤ mean n (N n) fun G => (componentCount k k G : ℝ) :=
      mean_nonneg fun _ _ => Nat.cast_nonneg _
    have h6 : (N n : ℝ) ≤ n / 2 + 1 * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [h2]; gcongr
    rw [abs_of_nonneg (by positivity)]
    calc (k : ℝ) * mean n (N n) (fun G => (componentCount k k G : ℝ))
        ≤ k * (C / k * Real.exp (-(ϱ * (k : ℝ) ^ 3 / (n : ℝ) ^ 2))) := by
          gcongr; exact hC n (N n) k hk h1 h6
      _ = _ := by field_simp
  · set κ : ℕ → ℕ := fun n => ⌈y * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ with hκ
    have h1 : Tendsto (fun n : ℕ => (κ n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 y) :=
      tendsto_ceil_div hy.le
    have hκi : Tendsto κ atTop atTop :=
      tendsto_nat_ceil_atTop.comp (tendsto_rpow_two_thirds.const_mul_atTop hy)
    have hκo : (fun n => (κ n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ) := by
      refine (isLittleO_iff_tendsto' (hn0.mono fun n h h' =>
        absurd h' (Real.rpow_pos_of_pos h _).ne')).2 ?_
      have h2 := h1.mul ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [hn0] with n hn
      rw [Function.comp_apply, show (-(1 / 12) : ℝ) = 2 / 3 - 3 / 4 by norm_num, Real.rpow_sub hn]
      have := Real.rpow_pos_of_pos hn (2 / 3)
      field_simp
    have hκε : Tendsto (fun n => (2 * N n / n - 1 : ℝ) * (2 * N n / n - 1 - κ n / n) * κ n) atTop
        (𝓝 0) := by
      have h2 := ((hδ0.const_mul 2).mul ((hδ0.const_mul 2).sub h1)).mul h1
      rw [mul_zero, zero_mul, zero_mul] at h2
      refine h2.congr' ?_
      filter_upwards [hn0, hNδ, hs0] with n h3 h4 h5
      have h6 := rpow_two_thirds_pow_three n
      have h7 : (2 * N n / n - 1 : ℝ) = 2 * δ n * (n : ℝ) ^ (2 / 3 : ℝ) / n := by
        rw [h4]; field_simp; ring
      rw [h7]
      generalize (n : ℝ) ^ (2 / 3 : ℝ) = S at h5 h6
      generalize δ n = D
      have h8 : S / (n : ℝ) ^ 2 = 1 / S ^ 2 := by rw [← h6]; field_simp
      calc 2 * D * (2 * D - κ n / S) * (κ n / S)
          = 2 * D * (2 * D * S - κ n) * κ n * (1 / S ^ 2) := by field_simp
        _ = 2 * D * (2 * D * S - κ n) * κ n * (S / (n : ℝ) ^ 2) := by rw [h8]
        _ = _ := by field_simp
    have h2 := (IsEquivalent.refl (u := fun n => (κ n : ℝ))).mul (equation3_14 hκi hκo hN2 hκε)
    have h3 : Tendsto (fun n : ℕ =>
        1 / 4 * Real.exp (-(((κ n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 / 6))) atTop
          (𝓝 (1 / 4 * Real.exp (-(y ^ 3 / 6)))) :=
      ((Real.continuous_exp.tendsto _).comp ((h1.pow 3).div_const 6).neg).const_mul _
    refine h2.symm.tendsto_nhds (h3.congr' ?_)
    filter_upwards [hκi.eventually_gt_atTop 0] with n h3
    have h4 : (κ n : ℝ) ≠ 0 := by exact_mod_cast h3.ne'
    simp only [Pi.mul_apply]
    rw [div_pow, rpow_two_thirds_pow_three, show -(κ n : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2) =
      -((κ n : ℝ) ^ 3 / (n : ℝ) ^ 2 / 6) by ring]
    field_simp

/-- **Theorem 5d** (`thm:5d:critical`), (5.10). For `N = n/2 + o(n^{2/3})` the mean number of those
points which belong to components containing exactly one cycle is asymptotically
`(6^{1/3} Γ(1/3) / 12) n^{2/3}`. The paper prints `Γ(1/3) / 12`, without the factor `6^{1/3}`, and
assumes only `N ~ n/2`, which is not enough: the mean number is of smaller order when `n/2 - N` is
of greater order than `n^{2/3}`. -/
theorem theorem5d_critical
    (hN : (fun n => (N n : ℝ) - n / 2) =o[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) :
    (fun n => mean n (N n) fun G => (unicyclicPoints G : ℝ)) ~[atTop] fun n : ℕ =>
      (6 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3) / 12 * (n : ℝ) ^ (2 / 3 : ℝ) :=
  (mean_unicyclicPoints_isEquivalent hN).trans sum_exp_cube_isEquivalent

/-- **Section 5** (`s5:remark`). The series in (5.9) is asymptotically `1 / (2 (1 - 2c)²)` when `c`
tends to `1/2`. The paper prints `1 / (4 (1 - 2c)²)`. -/
theorem unicyclicSeries_isEquivalent :
    unicyclicSeries ~[𝓝[≠] (1 / 2)] fun c => 1 / (2 * (1 - 2 * c) ^ 2) := by
  set b : ℕ → ℝ := fun k => Real.exp (-((k + 3 : ℕ) : ℝ)) *
    ∑ j ∈ range (k + 1), ((k + 3 : ℕ) : ℝ) ^ j / j.factorial with hb
  set z : ℝ → ℝ := fun c => 2 * c * Real.exp (1 - 2 * c) with hz
  have hs : ∀ c, unicyclicSeries c = 1 / 2 * (z c ^ 3 * ∑' k, b k * z c ^ k) := by
    intro c
    rw [unicyclicSeries, ← tsum_mul_left (a := z c ^ 3)]
    congr 1
    refine tsum_congr fun k => ?_
    have h1 : z c = 2 * c * Real.exp (-(2 * c)) * Real.exp 1 := by
      simp only [hz]
      rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
      ring_nf
    have h2 : Real.exp 1 ^ (k + 3) * Real.exp (-((k + 3 : ℕ) : ℝ)) = 1 := by
      rw [← Real.exp_natCast_mul, mul_one, ← Real.exp_add]; simp
    simp only [hb]
    rw [show ∀ S : ℝ, z c ^ 3 * (Real.exp (-((k + 3 : ℕ) : ℝ)) * S * z c ^ k) =
      z c ^ (k + 3) * Real.exp (-((k + 3 : ℕ) : ℝ)) * S from fun S => by ring, h1,
      mul_pow _ (Real.exp 1), mul_assoc _ (Real.exp 1 ^ _), h2, mul_one]
  have hz1 : Tendsto z (𝓝[≠] (1 / 2)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto z (𝓝 (1 / 2)) (𝓝 (z (1 / 2))) :=
        ((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp
          (continuous_const.sub (continuous_const.mul continuous_id)))).tendsto _
      have h2 : z (1 / 2) = 1 := by simp [hz]
      rw [h2] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with c hc
      have h2 := Real.add_one_lt_exp (x := 2 * c - 1) (fun h => hc (by
        rw [Set.mem_singleton_iff]; linarith))
      calc 2 * c * Real.exp (1 - 2 * c) < Real.exp (2 * c - 1) * Real.exp (1 - 2 * c) := by
            gcongr; linarith
        _ = 1 := by rw [← Real.exp_add]; simp
  have h1 := (tendsto_one_sub_mul_tsum tendsto_exp_mul_sum).comp hz1
  have h2 := ((hz1.mono_right nhdsWithin_le_nhds).pow 3).mul (h1.div tendsto_one_sub_div_sq
    (by norm_num))
  rw [one_pow, one_mul, div_self (by norm_num)] at h2
  refine (isEquivalent_iff_tendsto_one ?_).2 (h2.congr' ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    have hu : 1 - 2 * c ≠ 0 := fun h => hc (by rw [Set.mem_singleton_iff]; linarith)
    positivity
  · filter_upwards [self_mem_nhdsWithin, hz1.eventually self_mem_nhdsWithin] with c hc hc1
    have hu : 1 - 2 * c ≠ 0 := fun h => hc (by rw [Set.mem_singleton_iff]; linarith)
    have hc1 : z c < 1 := hc1
    have hv : 1 - z c ≠ 0 := by linarith
    simp only [Pi.div_apply, Function.comp_apply]
    rw [hs]
    change z c ^ 3 * ((1 - z c) * (∑' k, b k * z c ^ k) / ((1 - z c) / (1 - 2 * c) ^ 2)) = _
    field_simp

/-- `ψ_{n,N}`: the number of points of `G` that belong to components with more edges than points and
with less than `s` points. -/
noncomputable def complexPoints {V : Type*} (s : ℝ) (G : SimpleGraph V) : ℕ :=
  {v : V | (G.connectedComponentMk v).supp.ncard < edgesOf (G.connectedComponentMk v) ∧
    ((G.connectedComponentMk v).supp.ncard : ℝ) < s}.ncard

/-- **Theorem 5e** (`thm:5e:mean`), the estimate of its proof. If `N(n) ~ cn` with `0 < c < 1/2`,
the mean number of points that belong to components with more edges than points and with less than
`√(log n)` points is `O(n^{(log 2)/2 - 1})`. -/
theorem mean_complexPoints_isBigO (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (fun n => mean n (N n) fun G => (complexPoints √(Real.log n) G : ℝ)) =O[atTop] fun n : ℕ =>
      (n : ℝ) ^ (Real.log 2 / 2 - 1) := by
  refine IsBigO.of_bound (Real.exp 1) ?_
  filter_upwards [eventually_gt_atTop 0, admissible_of_tendsto_div hN,
    (tendsto_mul_edgeDensity hN).eventually_le_const (show 2 * c < 1 by linarith)] with n h1 h2 h3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  set p : ℝ := (N n : ℝ) / n.choose 2 with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ (n : ℝ)⁻¹ := by
    rw [← one_div, le_div_iff₀ hn0]; linarith
  set A : ℝ := (n : ℝ) ^ (Real.log 2 / 2) with hA
  have hA0 : 0 < A := Real.rpow_pos_of_pos hn0 _
  -- the points of the components with `k` points
  have h4 : ∀ k ∈ Icc 1 n, mean n (N n) (fun G => ((k * {C : G.ConnectedComponent |
      C.supp.ncard = k ∧ (C.supp.ncard < edgesOf C ∧ (C.supp.ncard : ℝ) < √(Real.log n))}.ncard :
        ℕ) : ℝ)) ≤ 1 / ((k - 1).factorial : ℝ) * (A * (n : ℝ)⁻¹) := by
    intro k hk
    rw [mem_Icc] at hk
    by_cases hkl : (k : ℝ) < √(Real.log n)
    · have h5 : mean n (N n) (fun G => ((k * {C : G.ConnectedComponent |
          C.supp.ncard = k ∧ (C.supp.ncard < edgesOf C ∧
            (C.supp.ncard : ℝ) < √(Real.log n))}.ncard : ℕ) : ℝ)) ≤
          k * ∑ l ∈ Icc (k + 1) (k.choose 2),
            mean n (N n) fun G => (componentCount k l G : ℝ) := by
        rw [← mean_sum, ← mean_const_mul]
        refine mean_mono fun G _ => ?_
        exact_mod_cast Nat.mul_le_mul_left k (ncard_complex_le G
          (fun C => C.supp.ncard < edgesOf C ∧ (C.supp.ncard : ℝ) < √(Real.log n))
            fun C hC => hC.1)
      have h6 : (2 : ℝ) ^ k.choose 2 ≤ A := by
        have hl0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
        have h7 : (k : ℝ) ^ 2 ≤ Real.log n := by
          rw [← Real.sq_sqrt hl0]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hkl.le 2
        have h8 : ((k.choose 2 : ℕ) : ℝ) ≤ Real.log n / 2 := by
          rw [Nat.cast_choose_two]
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have h9 := Real.log_pos one_lt_two
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, hA, Real.rpow_def_of_pos hn0]
        refine Real.exp_le_exp.2 ?_
        nlinarith
      have h7 : (n : ℝ) ^ k * p ^ (k + 1) ≤ (n : ℝ)⁻¹ := by
        rw [pow_succ, ← mul_assoc, ← mul_pow]
        calc _ ≤ 1 * p := by
              gcongr
              exact pow_le_one₀ (by positivity) h3
          _ ≤ _ := by rwa [one_mul]
      have h8 : (k.factorial : ℝ) = k * (k - 1).factorial := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
      calc _ ≤ (k : ℝ) * (2 ^ k.choose 2 / k.factorial * ((n : ℝ) ^ k * p ^ (k + 1))) :=
            h5.trans (mul_le_mul_of_nonneg_left (sum_mean_componentCount_le h2 hk.2) hk0.le)
        _ ≤ k * (A / k.factorial * (n : ℝ)⁻¹) := by gcongr
        _ = _ := by rw [h8]; field_simp
    · have h5 : ∀ G : SimpleGraph (Fin n), {C : G.ConnectedComponent | C.supp.ncard = k ∧
          (C.supp.ncard < edgesOf C ∧ (C.supp.ncard : ℝ) < √(Real.log n))}.ncard = 0 := by
        intro G
        rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
        rintro C ⟨h5, -, h6⟩
        exact hkl (h5 ▸ h6)
      simp_rw [h5]
      rw [mul_zero, Nat.cast_zero, mean_const h2]
      positivity
  have h5 : mean n (N n) (fun G => (complexPoints √(Real.log n) G : ℝ)) ≤
      ∑ k ∈ Icc 1 n, 1 / ((k - 1).factorial : ℝ) * (A * (n : ℝ)⁻¹) := by
    refine le_trans (le_of_eq ?_) (sum_le_sum h4)
    rw [← mean_sum]
    refine mean_congr fun G _ => ?_
    rw [complexPoints, ncard_points_eq_sum G fun C => C.supp.ncard < edgesOf C ∧
      (C.supp.ncard : ℝ) < √(Real.log n)]
    push_cast
    rfl
  have h6 : ∑ k ∈ Icc 1 n, 1 / ((k - 1).factorial : ℝ) ≤ Real.exp 1 := by
    refine le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg zero_le_one n)
    refine sum_nbij' (fun k => k - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk; simp only [mem_range]; omega
    · intro k hk; simp only [mem_range] at hk; simp only [mem_Icc]; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k _; simp
    · intro k _; rw [one_pow]
  rw [Real.norm_of_nonneg (mean_nonneg fun _ _ => Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity), Real.rpow_sub_one hn0.ne', div_eq_mul_inv]
  rw [← sum_mul] at h5
  exact h5.trans (mul_le_mul_of_nonneg_right h6 (by positivity))

/-- By Theorem 4c the probability that some component with more than `ω_n` points is not a tree
tends to `0`, when `ω_n` tends to infinity. -/
private theorem tendsto_prob_not_isTree (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => ∃ C : G.ConnectedComponent,
      ω n < C.supp.ncard ∧ ¬ (G.induce C.supp).IsTree) atTop (𝓝 0) := by
  have h1 := (theorem4c hc hc' hN hω).const_sub 1
  rw [sub_self] at h1
  refine squeeze_zero' (.of_forall fun n => prob_nonneg _) ?_ h1
  filter_upwards [admissible_of_tendsto_div hN] with n h2
  rw [← prob_not h2]
  refine prob_mono fun G _ => ?_
  rintro ⟨C, h3, h4⟩ h5
  have h6 : (treePoints G : ℝ) + C.supp.ncard ≤ n := by
    exact_mod_cast treePoints_add_ncard_supp_le h4
  linarith

private theorem tendsto_sqrt_log : Tendsto (fun n : ℕ => √(Real.log n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_log_natCast

/-- **Theorem 5e** (`thm:5e:large`), a step of its proof, by Theorem 4c. If `N(n) ~ cn` with
`0 < c < 1/2`, the probability that a component with more than `√(log n)` points is not a tree tends
to `0`. -/
theorem tendsto_prob_large_not_isTree (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => ∃ C : G.ConnectedComponent,
      √(Real.log n) < C.supp.ncard ∧ ¬ (G.induce C.supp).IsTree) atTop (𝓝 0) :=
  tendsto_prob_not_isTree hc hc' hN tendsto_sqrt_log

/-- **Theorem 5e** (`thm:5e`). For `N(n) ~ cn` with `0 < c < 1/2` all components of `Γ_{n,N(n)}`
are, with probability tending to `1`, either trees or components containing exactly one cycle. -/
theorem theorem5e (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => ∀ C : G.ConnectedComponent,
      (G.induce C.supp).IsTree ∨ edgesOf C = C.supp.ncard) atTop (𝓝 1) := by
  -- the mean number of the points of the smaller components with more edges than points
  have h1 : Tendsto (fun n => mean n (N n) fun G => (complexPoints √(Real.log n) G : ℝ)) atTop
      (𝓝 0) := by
    refine (mean_complexPoints_isBigO hc hc' hN).trans_tendsto ?_
    have h2 : 0 < 1 - Real.log 2 / 2 := by
      linarith [Real.log_lt_sub_one_of_pos two_pos (by norm_num)]
    refine ((tendsto_rpow_neg_atTop h2).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    rw [Function.comp_apply, neg_sub]
  -- the larger components, and those with exactly `√(log n)` points
  have h2 := (tendsto_prob_large_not_isTree hc hc' hN).add
    (tendsto_prob_not_isTree hc hc' hN (tendsto_atTop_add_const_right _ (-1) tendsto_sqrt_log))
  have h3 : Tendsto (fun n => prob n (N n) fun G => ¬ ∀ C : G.ConnectedComponent,
      (G.induce C.supp).IsTree ∨ edgesOf C = C.supp.ncard) atTop (𝓝 0) := by
    have h3 := h1.add h2
    rw [add_zero, add_zero] at h3
    refine squeeze_zero (fun n => prob_nonneg _) (fun n => ?_) h3
    refine (prob_mono fun G _ hG => ?_).trans ((prob_or_le _ _).trans
      (add_le_add (prob_pos_le_mean _) (prob_or_le _ _)))
    push Not at hG
    obtain ⟨C, h4, h5⟩ := hG
    have h6 : C.supp.ncard < edgesOf C := lt_of_le_of_ne (ncard_supp_le_edgesOf h4) h5.symm
    rcases lt_trichotomy (C.supp.ncard : ℝ) √(Real.log n) with h7 | h7 | h7
    · left
      obtain ⟨v, hv⟩ := C.nonempty_supp
      rw [complexPoints, Set.ncard_pos (Set.toFinite _)]
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv
      subst hv
      exact ⟨v, h6, h7⟩
    · right; right
      have h8 : √(Real.log n) + -1 < C.supp.ncard := by linarith
      exact ⟨C, h8, h4⟩
    · right; left
      exact ⟨C, h7, h4⟩
  have h4 := h3.const_sub 1
  rw [sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [admissible_of_tendsto_div hN] with n h5
  rw [prob_not h5, sub_sub_cancel]

end Erdos1960
