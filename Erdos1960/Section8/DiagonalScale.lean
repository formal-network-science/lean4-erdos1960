module

public import Erdos1960.Section8.CrossingCycle
public import Erdos1960.Section8.ExtraEdges
public import Erdos1960.Section8.GadgetParts
public import Erdos1960.Section8.LargeTrees
public import Erdos1960.Section8.LongPaths
public import Erdos1960.Section8.ScaleSizes

/-! # Section 8: cycles with prescribed diagonals just above `n/2`

For `N = n/2 + ω n^{3/4}` with `ω → ∞` and `N = O(n)`, the random graph contains, with probability
tending to `1`, a cycle with exactly `d` diagonals, any two of which cross. The order `n^{3/4}`
cannot be replaced by a smaller one: for `N - n/2 = o(n^{3/4})` no cycle has a diagonal, with
probability tending to `1` (T. Łuczak, "Cycles in a random graph near the critical point", Random
Structures and Algorithms 2 (1991), Theorem 5; not proved here).

At `N = n/2 - n^{2/3}` there are isolated trees which consist of an edge `u v` and of four branches
with about `√n / √ω` points, two of them at `u` and two at `v`; and there are families of isolated
trees with `ω √n` points. Among the next `ω n^{3/4} / 2` edges those between the trees of a family
join more than half of them to a large part, and others lead from every branch to a large part, so
that a cycle passes through every `u` and then through every `v`: the edges `u v` are its diagonals.
The cycle has at most about `n^{7/12} log n` points, and with probability tending to `1` no other
edge joins two of them. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

/-- The bound of the probability that there is no cycle with crossing diagonals after
`N₁ + s + s'` edges. -/
theorem prob_not_hasCrossingCycle_le_cycleParts {n N₁ d M b q l m s s' : ℕ} [NeZero d]
    (hM : 1 ≤ M) (hm : 2 * d * (M * q) ^ 2 + N₁ + m ≤ n.choose 2) (hs : s + s' ≤ m) :
    prob n (N₁ + (s + s')) (fun G =>
        ¬ HasCrossingCycle d (2 * d * 4 * (M * (l + 1) + 1)) G) ≤
      prob n N₁ (fun G => ¬ (Nonempty (CycleParts G d M b q) ∧
        ∀ H ≤ G, ∀ u v, H.dist u v ≤ l)) +
        (2 * d * 2 ^ M * Real.exp (-(s * ((M * q : ℝ) ^ 2 / 16) / n.choose 2)) +
          4 * d * Real.exp (-(s' * (b * (M / 2 * q)) / n.choose 2)) +
          (b * (M * q) : ℝ) ^ (4 * d) * (8 * d * (M * (l + 1) + 1)) ^ 2 *
            (((s + s' : ℕ) : ℝ) / m) ^ (4 * d + 1)) := by
  classical
  set ε := 2 * d * 2 ^ M * Real.exp (-(s * ((M * q : ℝ) ^ 2 / 16) / n.choose 2)) +
    4 * d * Real.exp (-(s' * (b * (M / 2 * q)) / n.choose 2)) +
    (b * (M * q) : ℝ) ^ (4 * d) * (8 * d * (M * (l + 1) + 1)) ^ 2 *
      (((s + s' : ℕ) : ℝ) / m) ^ (4 * d + 1) with hε
  have hN₁ : N₁ + (s + s') ≤ n.choose 2 := by omega
  have hN₁' : N₁ ≤ n.choose 2 := by omega
  have hε0 : 0 ≤ ε := by positivity
  rw [← process hN₁, probOrder_two_steps (Nat.le_add_right _ _) hN₁
    (fun _ H => ¬ HasCrossingCycle d (2 * d * 4 * (M * (l + 1) + 1)) H), prob_eq_mean,
    ← mean_const hN₁' ε, ← mean_add, Nat.add_sub_cancel_left]
  refine mean_mono fun G hG => ?_
  by_cases h : Nonempty (CycleParts G d M b q) ∧ ∀ H ≤ G, ∀ u v, H.dist u v ≤ l
  · rw [ite_eq_right (not_not.2 h), zero_add]
    obtain ⟨⟨P⟩, hl⟩ := h
    have hPG : P.H ≤ G := le_sup_left.trans P.sup_eq.ge
    exact P.probNew_not_hasCrossingCycle_le hG hM (hl P.H hPG) hm hs
  · rw [ite_eq_left h]
    exact (probNew_le_one _ _ _).trans (le_add_of_nonneg_right hε0)

/-- The parts of the cycle are present after `n/2 - n^{2/3}` edges with probability tending to
`1`. -/
theorem exists_tendsto_prob_cycleParts {d : ℕ} (hd : 1 ≤ d) {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop atTop)
    (hρt : ∀ᶠ n : ℕ in atTop, (ρ n ^ (4 * d)) ^ 2 ≤ (n : ℝ) ^ (1 / 12 : ℝ)) : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n => prob n (startEdges n) fun G =>
      ¬ (Nonempty (CycleParts G d (familySize c (ρ n ^ (4 * d)) ((n : ℝ) ^ (1 / 12 : ℝ)))
          (branchOrder (ρ n) (ρ n ^ (4 * d)) ((n : ℝ) ^ (1 / 12 : ℝ)))
          (largeOrder (ρ n ^ (4 * d)) ((n : ℝ) ^ (1 / 12 : ℝ)))) ∧
        ∀ H ≤ G, ∀ u v, H.dist u v ≤ pathBound n)) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  have hρr : ∀ {n}, 1 ≤ ρ n → ρ n ^ 2 ≤ ρ n ^ (4 * d) := fun h =>
    pow_le_pow_right₀ h (by omega)
  -- the trees for the families
  have hO : (fun n => (startEdges n : ℝ) - n / 2) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_abs_startEdges_sub_le] with n hn
    rwa [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ)), Real.norm_eq_abs]
  obtain ⟨A₂, hA₂, hlim₂⟩ := tendsto_prob_treeCountFrom_lt hO
    (h := fun n => largeOrder (ρ n ^ (4 * d)) ((n : ℝ) ^ (1 / 12 : ℝ))) (by
      filter_upwards [hρ.eventually_ge_atTop 1, hρt] with n h1 h2
      have hr1 : 1 ≤ ρ n ^ (4 * d) := one_le_pow₀ h1
      have h3 := (largeOrder_bounds hr1 h2).1
      have h4 : (1 : ℝ) ≤ largeOrder (ρ n ^ (4 * d)) ((n : ℝ) ^ (1 / 12 : ℝ)) :=
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr1)
          (one_le_pow₀ ((one_le_pow₀ hr1).trans h2))).trans h3
      exact_mod_cast h4) (by
      refine tendsto_atTop_mono' _ ?_ (tendsto_twelfth.atTop_div_const (by norm_num :
        (0 : ℝ) < 2))
      filter_upwards [hρ.eventually_ge_atTop 1, hρt, eventually_ge_atTop 1] with n h1 h2 hn
      obtain ⟨t, htn, ht1, -, -, h8, -⟩ := rpow_twelfth hn
      rw [← htn] at h2 ⊢
      have hr1 : 1 ≤ ρ n ^ (4 * d) := one_le_pow₀ h1
      obtain ⟨h3, h4⟩ := largeOrder_bounds hr1 h2
      have h5 : (0 : ℝ) < largeOrder (ρ n ^ (4 * d)) t := lt_of_lt_of_le (by positivity) h3
      rw [h8, div_le_div_iff₀ (by norm_num) h5]
      calc t * largeOrder (ρ n ^ (4 * d)) t ≤ t * (2 * (t * t ^ 6)) := by
            refine mul_le_mul_of_nonneg_left (h4.trans ?_) (by positivity)
            gcongr
        _ = t ^ 8 * 2 := by ring)
  -- the trees for the diagonals
  obtain ⟨A, C, hA, hC, n₀, hgad⟩ := prob_gadgetCount_lt_le (K := 2) (by norm_num)
  have hlim₁ : Tendsto (fun n => 4 * C / ρ n ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hρ).const_div_atTop (4 * C)
  refine ⟨A₂ / (16 * d), by positivity, ?_⟩
  have hlim := (hlim₁.add hlim₂).add tendsto_prob_lt_dist
  simp only [add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ hlim
  filter_upwards [hρ.eventually_ge_atTop 14, hρ.eventually_ge_atTop (4 * d / A), hρt,
    eventually_ge_atTop n₀, eventually_ge_atTop 1, eventually_abs_startEdges_sub_le]
    with n h1 h1' h2 hn₀ hn hN₁
  obtain ⟨t, htn, ht1, hn12, -, -, -⟩ := rpow_twelfth hn
  rw [← htn] at h2 ⊢
  set r := ρ n ^ (4 * d) with hr
  have h1'' : 1 ≤ ρ n := by linarith
  have hρ0 : 0 < ρ n := by linarith
  have hr1 : 1 ≤ r := one_le_pow₀ h1''
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by linarith
  have hr2 : ρ n ^ 2 ≤ r := hρr h1''
  have hrρ : ρ n ≤ r := (le_self_pow₀ h1'' (by norm_num)).trans hr2
  set b := branchOrder (ρ n) r t with hb
  set q := largeOrder r t with hq
  set M := familySize (A₂ / (16 * d)) r t with hM
  have hb1 : 1 ≤ b := by
    have h3 := (branchOrder_bounds h1'' hrρ h2).1
    have h4 : 0 < (b : ℝ) := lt_of_lt_of_le (by positivity) h3
    exact_mod_cast h4
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  have hn0 : (0 : ℝ) < n := by rw [hn12]; positivity
  have hbsq : (b : ℝ) ^ 2 ≤ 4 / ρ n ^ 2 * n := by
    rw [hn12]; exact branchOrder_sq_le h1'' hr2 h2
  have hbn : (7 * b : ℝ) ^ 2 ≤ n := by
    calc (7 * b : ℝ) ^ 2 = 49 * (b : ℝ) ^ 2 := by ring
      _ ≤ 49 * (4 / ρ n ^ 2 * n) := by gcongr
      _ = 196 / ρ n ^ 2 * n := by ring
      _ ≤ 1 * n := by
          gcongr
          rw [div_le_one (by positivity)]
          nlinarith
      _ = n := one_mul _
  -- the two kinds of trees are present, except with a small probability
  have h3 := hgad n (startEdges n) b hn₀ hb1 hN₁ hbn
  have h4 : C * ((b : ℝ) ^ 2 / n) ≤ 4 * C / ρ n ^ 2 := by
    calc C * ((b : ℝ) ^ 2 / n) ≤ C * (4 / ρ n ^ 2 * n / n) := by gcongr
      _ = _ := by field_simp
  have h5 : (d : ℝ) ≤ A * (n / (b : ℝ) ^ 2) := by
    have h6 : ρ n / 4 ≤ n / (b : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc ρ n / 4 * (b : ℝ) ^ 2 ≤ ρ n ^ 2 / 4 * (4 / ρ n ^ 2 * (n : ℝ)) := by
            refine mul_le_mul ?_ hbsq (by positivity) (by positivity)
            gcongr
            exact le_self_pow₀ h1'' (by norm_num)
        _ = (n : ℝ) := by field_simp
    calc (d : ℝ) = A * (4 * d / A / 4) := by field_simp
      _ ≤ A * (ρ n / 4) := by gcongr
      _ ≤ _ := by gcongr
  have h7 : (2 * d * M : ℝ) ≤ A₂ * (n / (q : ℝ) ^ (3 / 2 : ℝ)) := by
    obtain ⟨hq1, hq2⟩ := largeOrder_bounds hr1 h2
    have hq0 : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq1
    have h8 : (q : ℝ) ≤ (2 * r * t ^ 3 : ℝ) ^ (2 : ℕ) := by
      have h9 : 0 ≤ r ^ 2 * t ^ 6 := by positivity
      calc (q : ℝ) ≤ 2 * (r ^ 2 * t ^ 6) := hq2
        _ ≤ 4 * (r ^ 2 * t ^ 6) := by linarith
        _ = _ := by ring
    have h9 : (q : ℝ) ^ (3 / 2 : ℝ) ≤ 8 * (r ^ 3 * t ^ 9) := by
      calc (q : ℝ) ^ (3 / 2 : ℝ) ≤ ((2 * r * t ^ 3 : ℝ) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by gcongr
        _ = (2 * r * t ^ 3) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
            norm_num
        _ = _ := by ring
    have h10 : (M : ℝ) ≤ A₂ / (16 * d) * t ^ 3 / r ^ 3 := Nat.floor_le (by positivity)
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    calc (2 * d * M : ℝ) ≤ 2 * d * (A₂ / (16 * d) * t ^ 3 / r ^ 3) := by gcongr
      _ = A₂ * (n / (8 * (r ^ 3 * t ^ 9))) := by rw [hn12]; field_simp; norm_num
      _ ≤ _ := by gcongr
  refine le_trans (prob_mono fun G _ hG => ?_) ((prob_or_le _ _).trans (add_le_add_left
    ((prob_or_le _ _).trans (add_le_add_left (h3.trans h4) _)) _))
  by_contra hne
  push Not at hne
  obtain ⟨⟨h8, h9⟩, h10⟩ := hne
  refine hG ⟨nonempty_cycleParts ?_ ?_ (branchOrder_lt_largeOrder (by linarith) hrρ h2), h10⟩
  · exact_mod_cast h5.trans h8
  · exact_mod_cast h7.trans h9

/-- `log² n / n^{1/12} → 0`. -/
private theorem tendsto_log_sq_div :
    Tendsto (fun n : ℕ => Real.log n ^ 2 / (n : ℝ) ^ (1 / 12 : ℝ)) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop 2
    (by norm_num : (0 : ℝ) < 1 / 12)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  norm_num

/-- **A cycle with `d` crossing diagonals just above `n/2`.** Let `(N(n) - n/2) / n^{3/4} → ∞` and
`N(n) = O(n)`, and let `d ≥ 1`. With probability tending to `1` the random graph contains a cycle
with exactly `d` diagonals, any two of which cross: `i 0 < … < i (2d - 1)` are `2d` points of the
cycle in cyclic order, and the diagonals join `i j` to `i (d + j)`. -/
theorem tendsto_prob_crossing_cycle_of_scale {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ => ((N n : ℝ) - n / 2) / (n : ℝ) ^ (3 / 4 : ℝ)) atTop atTop)
    (hN' : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)) {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n => prob n (N n) fun G =>
      ∃ (k : ℕ) (g : SimpleGraph.cycleGraph k →g G) (i : Fin (2 * d) → Fin k), 3 ≤ k ∧
        Function.Injective g ∧ StrictMono i ∧
        (∀ j : Fin d, ¬ (SimpleGraph.cycleGraph k).Adj (i ⟨j, by omega⟩) (i ⟨d + j, by omega⟩)) ∧
        ∀ a b : Fin k, a < b →
          (G.Adj (g a) (g b) ↔ (SimpleGraph.cycleGraph k).Adj a b ∨
            ∃ j : Fin d, a = i ⟨j, by omega⟩ ∧ b = i ⟨d + j, by omega⟩)) atTop (𝓝 1) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨ρ, hρ, hscale⟩ := exists_scale hN hd
  obtain ⟨c, hc, hparts⟩ := exists_tendsto_prob_cycleParts hd hρ (hscale.mono fun _ h => h.1)
  obtain ⟨K₀, hK₀, hNK⟩ := hN'.exists_nonneg
  set E₁ : ℝ := (16 * c) ^ (4 * d) * (40 * d * c) ^ 2 * 4 with hE₁
  set E₂ : ℝ := (40 * d * c) ^ 2 * 8 * (K₀ + 3) with hE₂
  -- the probability of the exceptions tends to `0`
  have hlim₁ : ∀ C : ℝ, Tendsto (fun n => C / (c * ρ n)) atTop (𝓝 0) := fun C =>
    (hρ.const_mul_atTop hc).const_div_atTop C
  have hlim := ((hparts.add (((hlim₁ (4 * d)).add (hlim₁ (64 * d))).add
    (tendsto_log_sq_div.const_mul E₁))).add (tendsto_log_sq_div.const_mul E₂)).const_sub 1
  simp only [mul_zero, add_zero, sub_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one _)
  filter_upwards [hscale, hNK.bound, hρ.eventually_ge_atTop 4, hρ.eventually_ge_atTop (256 / c),
    tendsto_twelfth.eventually_ge_atTop 8, tendsto_twelfth.eventually_ge_atTop (64 * d * c ^ 2),
    tendsto_twelfth.eventually_ge_atTop (4 * K₀), eventually_ge_atTop 6,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_abs_startEdges_sub_le]
    with n hsc hNn hρ4 hρc ht8 htc htK hn hΛ hN₁
  obtain ⟨t, htn, ht1, hn12, h4, h8, h9⟩ := rpow_twelfth (show 1 ≤ n by omega)
  simp only [Function.comp_apply] at hΛ
  rw [h9, ← htn] at hsc
  rw [← htn] at ht8 htc htK ⊢
  rw [h8] at hN₁
  set r := ρ n ^ (4 * d) with hr
  set Λ := Real.log n with hΛ'
  obtain ⟨hrt, hrx, hrc⟩ := hsc
  have hρ1 : 1 ≤ ρ n := by linarith
  have hr1 : 1 ≤ r := one_le_pow₀ hρ1
  have hrρ : ρ n ≤ r := le_self_pow₀ hρ1 (by omega)
  have ht0 : 0 < t := by linarith
  have hr0 : 0 < r := by linarith
  have hcρ : 256 ≤ c * ρ n := by rwa [div_le_iff₀' hc] at hρc
  have hcρ2 : 2 ≤ c * ρ n := by linarith
  set b := branchOrder (ρ n) r t with hb
  set q := largeOrder r t with hq
  set M := familySize c r t with hM
  set s := stageEdges r t with hs
  set l := pathBound n with hl
  obtain ⟨hC1, hC2⟩ := choose_two_bounds hn
  have hn2 : (n : ℝ) ^ 2 = t ^ 24 := by rw [hn12]; ring
  rw [hn2] at hC1 hC2
  have hn0 : (0 : ℝ) < n := by rw [hn12]; positivity
  have hC0 : (0 : ℝ) < n.choose 2 := lt_of_lt_of_le (by positivity) hC1
  obtain ⟨-, hM2, -, hM1⟩ := familySize_bounds hc hρ1 hrρ hrt hcρ2
  have hq2 := (largeOrder_bounds hr1 hrt).2
  have hs2 := (stageEdges_bounds hr1 ht8).2
  have hstart := startEdges_le n
  have ht24 : r ^ 2 * t ^ 9 ≤ t ^ 24 / 8 := by
    calc r ^ 2 * t ^ 9 ≤ t * t ^ 9 := by gcongr
      _ = 8 * t ^ 10 / 8 := by ring
      _ ≤ t * t ^ 10 / 8 := by gcongr
      _ = t ^ 11 / 8 := by ring
      _ ≤ t ^ 24 / 8 := by gcongr; norm_num
  -- the number of pairs that are left for the new edges
  have hMq : (2 * d * (M * q) ^ 2 : ℝ) ≤ t ^ 24 / 8 := by
    calc (2 * d * (M * q) ^ 2 : ℝ) ≤
          2 * d * (c * t ^ 3 / r ^ 3 * (2 * (r ^ 2 * t ^ 6))) ^ 2 := by gcongr
      _ = 64 * d * c ^ 2 * t ^ 18 / 8 / r ^ 2 := by field_simp; ring
      _ ≤ 64 * d * c ^ 2 * t ^ 18 / 8 := div_le_self (by positivity) (one_le_pow₀ hr1)
      _ ≤ t * t ^ 18 / 8 := by gcongr
      _ = t ^ 19 / 8 := by ring
      _ ≤ t ^ 24 / 8 := by gcongr; norm_num
  have hused : 2 * d * (M * q) ^ 2 + startEdges n ≤ n.choose 2 := by
    have h1 : (2 * d * (M * q) ^ 2 + startEdges n : ℝ) ≤ n.choose 2 := by linarith
    exact_mod_cast h1
  obtain ⟨m, hm⟩ : ∃ m, 2 * d * (M * q) ^ 2 + startEdges n + m = n.choose 2 :=
    ⟨_, Nat.add_sub_cancel' hused⟩
  have hm' : t ^ 24 / 8 ≤ (m : ℝ) := by
    have h1 : (2 * d * (M * q) ^ 2 + startEdges n + m : ℝ) = n.choose 2 := by exact_mod_cast hm
    linarith
  have hsm : s + s ≤ m := by
    have h1 : (s + s : ℝ) ≤ m := by linarith [show 0 ≤ r ^ 2 * t ^ 9 by positivity]
    exact_mod_cast h1
  -- the later edges
  have hNx : r ^ 2 * t ^ 9 ≤ N n - n / 2 := by rwa [le_div_iff₀ (by positivity)] at hrx
  have hle : startEdges n + (s + s) ≤ N n := by
    have h1 : (startEdges n + (s + s) : ℝ) ≤ N n := by
      linarith [show 0 ≤ r ^ 2 * t ^ 9 by positivity]
    exact_mod_cast h1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hNn
  have hNc : N n ≤ n.choose 2 := by
    have h1 : (N n : ℝ) ≤ n.choose 2 := by
      calc (N n : ℝ) ≤ K₀ * n := hNn
        _ = 4 * K₀ * t ^ 12 / 4 := by rw [hn12]; ring
        _ ≤ t * t ^ 12 / 4 := by gcongr
        _ = t ^ 13 / 4 := by ring
        _ ≤ t ^ 24 / 4 := by gcongr; norm_num
        _ ≤ _ := by linarith
    exact_mod_cast h1
  have hw : ((N n - (startEdges n + (s + s)) : ℕ) : ℝ) ≤ (K₀ + 3) * (r ^ 6 * t ^ 9) := by
    have h1 : ((N n - (startEdges n + (s + s)) : ℕ) : ℝ) ≤ N n - startEdges n := by
      rw [Nat.cast_sub hle]; push_cast; linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
    refine h1.trans ?_
    rcases hrc with h2 | h2
    · calc (N n - startEdges n : ℝ) ≤ N n := sub_le_self _ (Nat.cast_nonneg _)
        _ ≤ K₀ * n := hNn
        _ ≤ (K₀ + 3) * n := by gcongr; linarith
        _ = (K₀ + 3) * ((r ^ 2) ^ 3 * t ^ 9) := by rw [h2, hn12]; ring
        _ = _ := by ring
    · have h3 : r ^ 2 * t ^ 9 = N n - n / 2 := by rw [h2]; field_simp
      have h5 : r ^ 2 * t ^ 9 ≤ r ^ 6 * t ^ 9 := by gcongr; norm_num
      have h6 : t ^ 8 ≤ r ^ 6 * t ^ 9 := by
        calc t ^ 8 ≤ t ^ 9 := by gcongr; norm_num
          _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr1)
      have h7 : 0 ≤ K₀ * (r ^ 6 * t ^ 9) := by positivity
      linarith [(abs_le.1 hN₁).1]
  have hrest : t ^ 24 / 8 ≤ (n.choose 2 : ℝ) - (startEdges n + (s + s) : ℕ) := by
    push_cast; linarith [show 0 ≤ r ^ 2 * t ^ 9 by positivity]
  -- the length of the cycle
  have hl2 : (l : ℝ) ≤ 2 * t ^ 4 * Λ + 1 := by
    rw [hl, pathBound, h4]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hL := cycleLength_le (d := d) hc hρ1 hrρ hrt hcρ2 hΛ (Nat.cast_nonneg l) hl2
  have hL0 : (0 : ℝ) ≤ 8 * d * (M * (l + 1) + 1) := by positivity
  -- the four errors
  have h1 := prob_not_hasCrossingCycle_le_cycleParts (d := d) (b := b) (l := l) hM1 hm.le hsm
  have h2 := prob_not_hasCrossingCycle_le_of_le (d := d)
    (L := 2 * d * 4 * (M * (l + 1) + 1)) hle hNc
  have e1 := familyError_le hc hρ1 hrρ hrt ht8 hcρ hC0 hC2 d
  have e2 := linkError_le hc hρ1 hrρ hrt ht8 hcρ2 hC0 hC2 d
  have e3 := extraError_le hc hρ1 hrρ hr.symm hrt ht8 hcρ2 hΛ hL0 hL hm'
  have e4 := laterError_le hr1 ht1 hL0 hL hrest (Nat.cast_nonneg _) (by positivity) hw
  have hcast : ((2 * d * 4 * (M * (l + 1) + 1) : ℕ) : ℝ) = 8 * d * (M * (l + 1) + 1) := by
    push_cast; ring
  rw [hcast] at h2
  rw [Nat.cast_add s s] at h1
  have h3 := h2.trans (add_le_add (h1.trans (add_le_add_right
    (add_le_add (add_le_add e1 e2) e3) _)) e4)
  rw [prob_not hNc] at h3
  refine (sub_le_comm.1 h3).trans (prob_mono fun G _ hG => ?_)
  obtain ⟨k, g, i, -, h⟩ := hG
  exact ⟨k, g, i, h⟩

end Erdos1960
