module

public import Erdos1960.Section8.CrossingCycle
public import Erdos1960.Section8.GadgetSizes
public import Erdos1960.Section8.LargeTrees
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 8: cycles with prescribed diagonals above `n/2`

For `N ~ cn` with `c > 1/2` the random graph contains, with probability tending to `1`, a cycle with
exactly `d` diagonals, any two of which cross. At `N = n/2 - n^{2/3}` there are, by the mean value
and the variance of Theorem 7c, many isolated trees of order at least `2`, of order at least
`n^{2/5}`, and of an order close to `n^{2/3}`, and no two points of a component have a distance much
larger than `n^{1/3}`. Among the next `O(n^{49/50})` edges some edges `u v` of the first trees are
joined by both endpoints to two trees of the second kind, and these trees are joined to trees of the
third kind, so that a cycle passes through every `u` and then through every `v`: the edges `u v` are
its diagonals. The cycle has only about `n^{1/3} log n` points, and with probability tending to `1`
no other edge joins two of them. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

/-- The number of edges after which the parts of the cycle are chosen. -/
private noncomputable def firstEdges (n : ℕ) : ℕ := n / 2 - ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊

private theorem tendsto_base : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 150 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

private theorem tendsto_const_div_base (C : ℝ) :
    Tendsto (fun n : ℕ => C / (n : ℝ) ^ (1 / 150 : ℝ)) atTop (𝓝 0) :=
  tendsto_base.const_div_atTop C

/-- `n/2 - n^{2/3} - 1 ≤ N₁ ≤ n/2 - n^{2/3} + 1` from some point on. -/
private theorem eventually_firstEdges : ∀ᶠ n : ℕ in atTop,
    (n / 2 - (n : ℝ) ^ (2 / 3 : ℝ) - 1 ≤ firstEdges n ∧
      (firstEdges n : ℝ) ≤ n / 2 - (n : ℝ) ^ (2 / 3 : ℝ) + 1) := by
  filter_upwards [eventually_sizes 1 3, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨u, -, ⟨hM, hu, -, -, -, h150, h100⟩, -⟩ := hn
  have h1 : ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊ ≤ n / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h2 : ((⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊ * 2 : ℕ) : ℝ) ≤ n := by
      push_cast
      calc (⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊ * 2 : ℝ) ≤ u ^ 100 * u := by
            gcongr
            · rw [← h100]; exact Nat.floor_le (by positivity)
            · linarith
        _ = u ^ 101 := by ring
        _ ≤ u ^ 150 := pow_le_pow_right₀ hu (by norm_num)
        _ = n := h150.symm
    exact_mod_cast h2
  have h3 := Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ))
  have h4 := (Nat.lt_floor_add_one ((n : ℝ) ^ (2 / 3 : ℝ))).le
  have h5 : n ≤ 2 * (n / 2) + 1 := by omega
  have h5' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h5
  have h6 : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
  rw [firstEdges, Nat.cast_sub h1]
  constructor <;> linarith

private theorem firstEdges_isBigO : (fun n => (firstEdges n : ℝ) - n / 2) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_firstEdges, eventually_sizes 1 3] with n hn hn'
  obtain ⟨u, -, ⟨-, hu, -, -, -, -, h100⟩, -⟩ := hn'
  have h1 : 1 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by rw [h100]; exact one_le_pow₀ hu
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ)), Real.norm_eq_abs,
    abs_le]
  constructor <;> linarith [hn.1, hn.2]

private theorem cast_choose_two_bounds {n : ℕ} (hn : 6 ≤ n) :
    (n : ℝ) ^ 2 / 4 + n ≤ n.choose 2 ∧ (n.choose 2 : ℝ) ≤ n ^ 2 / 2 := by
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_choose_two]
  constructor <;> nlinarith

private theorem admissible_firstEdges : Admissible firstEdges := by
  filter_upwards [eventually_ge_atTop 6] with n hn
  have h1 : (firstEdges n : ℝ) ≤ n := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.div_le_self n 2)
  have h2 := (cast_choose_two_bounds hn).1
  have h3 : (firstEdges n : ℝ) ≤ n.choose 2 := by nlinarith
  exact_mod_cast h3

/-- With probability tending to `1` no two points of a component of `Γ_{n,N₁}` have a distance
larger than `l`. -/
private theorem tendsto_prob_dist : Tendsto (fun n => prob n (firstEdges n) fun G =>
    ∃ u v, sizeL n < G.dist u v) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_
    (tendsto_const_div_base 1)
  filter_upwards [eventually_sizes 1 3, eventually_firstEdges, admissible_firstEdges,
    eventually_ge_atTop 6] with n hs hN hNa hn
  obtain ⟨u, hun, ⟨hM, hu, hl, -, -, h150, h100⟩, -, -, -, -, hL, -⟩ := hs
  have hu0 : 0 < u := by linarith
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  refine (prob_lt_dist_le hNa (sizeL n)).trans ?_
  -- `n N₁ / binom(n, 2) ≤ 1 - u^{-50} ≤ exp(-u^{-50})`
  have h1 : (n : ℝ) * ((firstEdges n : ℝ) / n.choose 2) ≤ Real.exp (-(1 / u ^ 50)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h2 : (n : ℝ) * ((firstEdges n : ℝ) / n.choose 2) = 2 * firstEdges n / (n - 1) := by
      rw [Nat.cast_choose_two]
      have : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [h2, div_le_iff₀ (by linarith)]
    have h3 : 1 / u ^ 50 * n = u ^ 100 := by rw [h150]; field_simp
    have h4 : 3 ≤ u ^ 100 := hM.trans (le_self_pow₀ hu (by norm_num))
    have h5 : (0 : ℝ) < 1 / u ^ 50 := by positivity
    have h6 := hN.2
    rw [h100] at h6
    nlinarith
  have h7 : Real.exp (-(1 / u ^ 50)) ^ sizeL n ≤ Real.exp (-(2 * Real.log n)) := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have : 2 * Real.log n ≤ sizeL n * (1 / u ^ 50) := by
      calc 2 * Real.log n = 2 * u ^ 50 * Real.log n * (1 / u ^ 50) := by field_simp
        _ ≤ _ := by gcongr
    linarith
  calc (n : ℝ) ^ (sizeL n + 1) * ((firstEdges n : ℝ) / n.choose 2) ^ sizeL n
      = n * ((n : ℝ) * ((firstEdges n : ℝ) / n.choose 2)) ^ sizeL n := by ring
    _ ≤ n * Real.exp (-(1 / u ^ 50)) ^ sizeL n := by gcongr
    _ ≤ n * Real.exp (-(2 * Real.log n)) := by gcongr
    _ = 1 / n := by
        rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hn0]; field_simp
    _ ≤ 1 / (n : ℝ) ^ (1 / 150 : ℝ) := by
        rw [← hun]
        gcongr
        rw [h150]
        exact le_self_pow₀ hu (by norm_num)

/-- The parts of the cycle are present after `N₁` edges with probability tending to `1`. -/
private theorem exists_tendsto_prob_supply {d : ℕ} (hd : 1 ≤ d) : ∃ A : ℝ, 0 < A ∧
    Tendsto (fun n => prob n (firstEdges n) fun G =>
      ¬ (Nonempty (Supply G d (sizeG A d n) (sizeM A d n) (sizeB n) (sizeQ n)) ∧
        ∀ u v, G.dist u v ≤ sizeL n)) atTop (𝓝 0) := by
  -- `n^{2/3}` is of larger order than each of the three orders of trees
  have hsize : ∀ {h : ℕ → ℕ}, (∀ᶠ n : ℕ in atTop, ∀ u : ℝ, u = (n : ℝ) ^ (1 / 150 : ℝ) → 1 ≤ u →
      1 ≤ h n ∧ (h n : ℝ) ≤ 6 * u ^ 94) → (∀ᶠ n in atTop, 1 ≤ h n) ∧
        Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) / h n) atTop atTop := by
    intro h hh
    refine ⟨?_, tendsto_atTop_mono' _ ?_ (tendsto_base.atTop_div_const (by norm_num :
      (0 : ℝ) < 6))⟩
    · filter_upwards [hh, eventually_sizes 1 3] with n hn hs
      obtain ⟨u, hun, ⟨-, hu, -⟩, -⟩ := hs
      exact (hn u hun hu).1
    · filter_upwards [hh, eventually_sizes 1 3] with n hn hs
      obtain ⟨u, hun, ⟨-, hu, -, -, -, -, h100⟩, -⟩ := hs
      obtain ⟨h1, h2⟩ := hn u hun hu
      have h1' : (0 : ℝ) < h n := by exact_mod_cast h1
      have hu0 : 0 < u := by linarith
      rw [← hun, h100, div_le_div_iff₀ (by norm_num) h1']
      calc u * h n ≤ u * (6 * u ^ 94) := by gcongr
        _ = u ^ 95 * 6 := by ring
        _ ≤ u ^ 100 * 6 := by gcongr; norm_num
  obtain ⟨h21, h22⟩ := hsize (h := fun _ => 2) (Eventually.of_forall fun n u _ hu =>
    ⟨by norm_num, by push_cast; linarith [one_le_pow₀ hu (n := 94)]⟩)
  obtain ⟨hb1, hb2⟩ := hsize (h := sizeB) (by
    filter_upwards [eventually_sizes 1 3] with n hs u hun hu
    obtain ⟨u', hun', -, ⟨h1, h2⟩, -⟩ := hs
    rw [← hun] at hun'
    subst hun'
    have h3 : u' ^ 60 ≤ u' ^ 94 := pow_le_pow_right₀ hu (by norm_num)
    have h4 : (1 : ℝ) ≤ sizeB n := (one_le_pow₀ hu).trans h1
    exact ⟨by exact_mod_cast h4, by linarith [one_le_pow₀ hu (n := 94)]⟩)
  obtain ⟨hq1, hq2⟩ := hsize (h := sizeQ) (by
    filter_upwards [eventually_sizes 1 3] with n hs u hun hu
    obtain ⟨u', hun', -, -, -, -, h, -⟩ := hs
    rw [← hun] at hun'
    subst hun'
    exact h)
  obtain ⟨A₂, hA₂, hlim₂⟩ := tendsto_prob_treeCountFrom_lt firstEdges_isBigO h21 h22
  obtain ⟨A, hA, hlimb⟩ := tendsto_prob_treeCountFrom_lt firstEdges_isBigO hb1 hb2
  have hlimq := (tendsto_prob_le_treeCountFrom admissible_firstEdges firstEdges_isBigO hq1 hq2
    (2 * d)).const_sub 1
  rw [sub_self] at hlimq
  refine ⟨A, hA, ?_⟩
  have hlim := ((hlim₂.add hlimb).add hlimq).add tendsto_prob_dist
  simp only [add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ hlim
  have hA' : 0 < A₂ / (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  filter_upwards [admissible_firstEdges, eventually_sizes' hA hA' hd] with n hNa hs
  obtain ⟨-, -, h1, h2⟩ := hs
  rw [← prob_not hNa]
  refine le_trans (prob_mono fun G _ hG => ?_) ((prob_or_le _ _).trans (add_le_add_left
    ((prob_or_le _ _).trans (add_le_add_left (prob_or_le _ _) _)) _))
  by_contra hne
  push Not at hne
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := hne
  refine hG ⟨nonempty_supply ?_ ?_ h5, h6⟩
  · have h7 := h2.trans (le_trans (le_of_eq (by push_cast; ring)) h3)
    exact_mod_cast h7
  · have h7 := h1.trans h4
    exact_mod_cast h7

/-- The bound of the probability of the exceptions tends to `0`. -/
private theorem eventually_errors {A : ℝ} (hA : 0 < A) {d : ℕ} (hd : 1 ≤ d) : ∃ C : ℝ,
    ∀ᶠ n : ℕ in atTop,
      4 * (d * (sizeG A d n : ℝ) ^ 4 *
          Real.exp (-(sizeS n * (sizeG A d n * (sizeM A d n * sizeB n)) / n.choose 2))) +
        4 * d * Real.exp (-(sizeS n * (sizeB n * sizeQ n) / n.choose 2)) +
        ((sizeG A d n : ℝ) ^ 4) ^ d * (sizeM A d n * sizeB n * sizeB n * sizeQ n) ^ (4 * d) *
          (8 * d * (sizeL n + 1)) ^ 2 *
          (((5 * sizeS n : ℕ) : ℝ) / (n.choose 2 - firstEdges n)) ^ (8 * d + 1) ≤
      C / (n : ℝ) ^ (1 / 150 : ℝ) := by
  refine ⟨4 + 4 * d + 60 ^ (8 * d) * (32 * d) ^ 2 * 20, ?_⟩
  filter_upwards [eventually_sizes (8 * d + 2) 3, eventually_sizes' hA one_pos hd,
    eventually_ge_atTop 6] with n hs hs' hn
  obtain ⟨u, hun, ⟨hM, hu, hl, hlK, -, h150, -⟩, -, ⟨-, hS2⟩, ⟨hq1, hq2⟩, -, -, hL⟩ := hs
  obtain ⟨⟨-, hg4⟩, ⟨hg1, hg2⟩, -, -⟩ := hs'
  have hu0 : 0 < u := by linarith
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl0 : 0 < Real.log n := by linarith
  obtain ⟨hC1, hC2⟩ := cast_choose_two_bounds hn
  have hC0 : (0 : ℝ) < n.choose 2 := by nlinarith
  rw [← hun]
  -- the exponents are at least `2 log n`
  have hexp : ∀ {z : ℝ}, 2 * ((n : ℝ) ^ 2 * Real.log n) ≤ z →
      Real.exp (-(z / n.choose 2)) ≤ 1 / n ^ 2 := by
    intro z hz
    have h1 : 2 * Real.log n ≤ z / n.choose 2 := by
      rw [le_div_iff₀ hC0]
      calc 2 * Real.log n * n.choose 2 ≤ 2 * Real.log n * (n ^ 2 / 2) := by gcongr
        _ ≤ 2 * ((n : ℝ) ^ 2 * Real.log n) := by nlinarith [mul_pos (pow_pos hn0 2) hl0]
        _ ≤ z := hz
    calc Real.exp (-(z / n.choose 2)) ≤ Real.exp (-(2 * Real.log n)) := by gcongr
      _ = 1 / n ^ 2 := by
          rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hn0]; field_simp
  have hun1 : 1 / (n : ℝ) ≤ 1 / u := by
    gcongr
    rw [h150]
    exact le_self_pow₀ hu (by norm_num)
  have h1 : 4 * (d * (sizeG A d n : ℝ) ^ 4 *
      Real.exp (-(sizeS n * (sizeG A d n * (sizeM A d n * sizeB n)) / n.choose 2))) ≤ 4 / u := by
    calc _ ≤ 4 * ((n : ℝ) * (1 / n ^ 2)) := by gcongr; exact hexp hg1
      _ = 4 * (1 / n) := by field_simp
      _ ≤ 4 * (1 / u) := by gcongr
      _ = 4 / u := by ring
  have h2 : 4 * d * Real.exp (-(sizeS n * (sizeB n * sizeQ n) / n.choose 2)) ≤ 4 * d / u := by
    calc _ ≤ 4 * d * (1 / (n : ℝ) ^ 2) := by gcongr; exact hexp (by linarith)
      _ ≤ 4 * d * (1 / (n : ℝ)) := by gcongr; exact le_self_pow₀ (by linarith) (by norm_num)
      _ ≤ 4 * d * (1 / u) := by gcongr
      _ = 4 * d / u := by ring
  have h3 : ((sizeG A d n : ℝ) ^ 4) ^ d * (sizeM A d n * sizeB n * sizeB n * sizeQ n) ^ (4 * d) *
      (8 * d * (sizeL n + 1)) ^ 2 *
      (((5 * sizeS n : ℕ) : ℝ) / (n.choose 2 - firstEdges n)) ^ (8 * d + 1) ≤
        60 ^ (8 * d) * (32 * d) ^ 2 * 20 / u := by
    have h4 : (firstEdges n : ℝ) ≤ n := by
      exact_mod_cast (Nat.sub_le _ _).trans (Nat.div_le_self n 2)
    have h5 : (n : ℝ) ^ 2 / 4 ≤ n.choose 2 - firstEdges n := by linarith
    set σ := ((5 * sizeS n : ℕ) : ℝ) / (n.choose 2 - firstEdges n) with hσ
    have hσ0 : 0 ≤ σ := div_nonneg (Nat.cast_nonneg _) (by nlinarith)
    have hσ1 : σ ≤ 20 * sizeS n / n ^ 2 := by
      calc σ ≤ ((5 * sizeS n : ℕ) : ℝ) / ((n : ℝ) ^ 2 / 4) := by rw [hσ]; gcongr
        _ = 20 * sizeS n / n ^ 2 := by push_cast; field_simp; ring
    have h6 : sizeG A d n * (sizeM A d n * sizeB n) * σ ≤ 60 * Real.log n := by
      calc _ ≤ sizeG A d n * (sizeM A d n * sizeB n) * (20 * sizeS n / (n : ℝ) ^ 2) := by gcongr
        _ = 20 / (n : ℝ) ^ 2 * (sizeS n * (sizeG A d n * (sizeM A d n * sizeB n))) := by ring
        _ ≤ 20 / (n : ℝ) ^ 2 * (3 * ((n : ℝ) ^ 2 * Real.log n)) := by gcongr
        _ = 60 * Real.log n := by field_simp; ring
    have h7 : sizeB n * sizeQ n * σ ≤ 60 * Real.log n := by
      calc _ ≤ sizeB n * sizeQ n * (20 * sizeS n / (n : ℝ) ^ 2) := by gcongr
        _ = 20 / (n : ℝ) ^ 2 * (sizeS n * sizeB n * sizeQ n) := by ring
        _ ≤ 20 / (n : ℝ) ^ 2 * (3 * ((n : ℝ) ^ 2 * Real.log n)) := by gcongr
        _ = 60 * Real.log n := by field_simp; ring
    have h8 : σ ≤ 20 * u ^ 147 / u ^ 300 := by
      calc σ ≤ 20 * sizeS n / (n : ℝ) ^ 2 := hσ1
        _ ≤ 20 * u ^ 147 / (n : ℝ) ^ 2 := by gcongr
        _ = _ := by rw [h150]; ring
    calc _ = (sizeG A d n * (sizeM A d n * sizeB n) * σ) ^ (4 * d) *
          (sizeB n * sizeQ n * σ) ^ (4 * d) * (8 * d * (sizeL n + 1)) ^ 2 * σ := by ring
      _ ≤ (60 * Real.log n) ^ (4 * d) * (60 * Real.log n) ^ (4 * d) *
          (8 * d * (4 * u ^ 50 * Real.log n)) ^ 2 * (20 * u ^ 147 / u ^ 300) := by gcongr
      _ = 60 ^ (8 * d) * (32 * d) ^ 2 * 20 * Real.log n ^ (8 * d + 2) *
          (u ^ 247 / u ^ 300) := by ring
      _ ≤ 60 ^ (8 * d) * (32 * d) ^ 2 * 20 * u * (u ^ 247 / u ^ 300) := by gcongr
      _ = 60 ^ (8 * d) * (32 * d) ^ 2 * 20 / u ^ 52 := by field_simp
      _ ≤ 60 ^ (8 * d) * (32 * d) ^ 2 * 20 / u := by
          gcongr
          exact le_self_pow₀ hu (by norm_num)
  calc _ ≤ 4 / u + 4 * d / u + 60 ^ (8 * d) * (32 * d) ^ 2 * 20 / u := by
        exact add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

/-- For `N(n) ~ cn`, `c > 1/2`, there is with probability tending to `1` a cycle of order `k` with
exactly `d` diagonals, which join the points `i 0, …, i (d - 1)` of the cycle to the points
`i d, …, i (2d - 1)` that follow them, in the same order. -/
theorem tendsto_prob_crossing_cycle {c : ℝ} (hc : 1 / 2 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n => prob n (N n) fun G =>
      ∃ (k : ℕ) (g : SimpleGraph.cycleGraph k →g G) (i : Fin (2 * d) → Fin k), 3 ≤ k ∧
        Function.Injective g ∧ StrictMono i ∧
        (∀ j : Fin d, ¬ (SimpleGraph.cycleGraph k).Adj (i ⟨j, by omega⟩) (i ⟨d + j, by omega⟩)) ∧
        ∀ a b : Fin k, a < b →
          (G.Adj (g a) (g b) ↔ (SimpleGraph.cycleGraph k).Adj a b ∨
            ∃ j : Fin d, a = i ⟨j, by omega⟩ ∧ b = i ⟨d + j, by omega⟩)) atTop (𝓝 1) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨A, hA, hlim₁⟩ := exists_tendsto_prob_supply hd
  obtain ⟨C, hlim₂⟩ := eventually_errors hA hd
  set L : ℕ → ℕ := fun n => 2 * d * 4 * (sizeL n + 1) with hL
  set C' : ℝ := (32 * d) ^ 2 * (4 * (c + 1)) with hC'
  set η : ℝ := (c - 1 / 2) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hc1 : 0 < c + 1 := by linarith
  have hC'0 : 0 ≤ C' := by rw [hC']; positivity
  -- the probability of the exceptions tends to `0`
  have hlim : Tendsto (fun n => prob n (firstEdges n) (fun G =>
      ¬ (Nonempty (Supply G d (sizeG A d n) (sizeM A d n) (sizeB n) (sizeQ n)) ∧
        ∀ u v, G.dist u v ≤ sizeL n)) + C / (n : ℝ) ^ (1 / 150 : ℝ) +
          C' / (n : ℝ) ^ (1 / 150 : ℝ)) atTop (𝓝 0) := by
    simpa using (hlim₁.add (tendsto_const_div_base C)).add (tendsto_const_div_base C')
  have hlow := hlim.const_sub 1
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one _)
  filter_upwards [hlim₂, eventually_sizes 2 (max 3 (5 / η)), eventually_sizes' hA one_pos hd,
    eventually_ge_atTop 6, eventually_ge_atTop ⌈2 * (c + 1) + 2⌉₊,
    hN.eventually (lt_mem_nhds (show 1 / 2 + η < c by rw [hη]; linarith)),
    hN.eventually (gt_mem_nhds (show c < c + 1 by linarith))]
    with n herr hs hs' hn hnc hN1 hN2
  obtain ⟨u, hun, ⟨hM, hu, hl, hl2, -, h150, -⟩, -, ⟨-, hS2⟩, -, -, -, hL2⟩ := hs
  have hu0 : 0 < u := by linarith
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl0 : 0 < Real.log n := by linarith
  have hnc' : 2 * (c + 1) + 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnc)
  obtain ⟨hC1, -⟩ := cast_choose_two_bounds hn
  rw [lt_div_iff₀ hn0] at hN1
  rw [div_lt_iff₀ hn0] at hN2
  have hNn : N n ≤ n.choose 2 := by
    have h1 : (N n : ℝ) ≤ n.choose 2 := by
      rw [Nat.cast_choose_two]; nlinarith
    exact_mod_cast h1
  have hs5 : (5 * sizeS n : ℝ) ≤ η * n := by
    calc (5 * sizeS n : ℝ) ≤ 5 * u ^ 147 := by gcongr
      _ = η * (5 / η) * u ^ 147 := by field_simp
      _ ≤ η * u * u ^ 147 := by gcongr; exact (le_max_right _ _).trans hM
      _ = η * u ^ 148 := by ring
      _ ≤ η * u ^ 150 := by gcongr; norm_num
      _ = η * n := by rw [h150]
  have hfirst : (firstEdges n : ℝ) ≤ n / 2 := by
    have h1 : (firstEdges n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    exact h1.trans Nat.cast_div_le
  have hle : firstEdges n + 5 * sizeS n ≤ N n := by
    have h1 : (firstEdges n + 5 * sizeS n : ℝ) ≤ N n := by linarith
    exact_mod_cast h1
  have h1 := prob_not_hasCrossingCycle_le (d := d) (m := sizeM A d n) (b := sizeB n)
    (q := sizeQ n) (l := sizeL n) hs'.1.1 (hle.trans hNn)
  have h2 := prob_not_hasCrossingCycle_le_of_le (d := d) (L := L n) hle hNn
  have h3 : (L n : ℝ) ^ 2 * (((N n - (firstEdges n + 5 * sizeS n) : ℕ) : ℝ) /
      (n.choose 2 - (firstEdges n + 5 * sizeS n : ℕ))) ≤ C' / u := by
    have h4 : (L n : ℝ) ≤ 32 * d * u ^ 50 * Real.log n := by
      calc (L n : ℝ) = 8 * d * (sizeL n + 1) := by simp only [hL]; push_cast; ring
        _ ≤ 8 * d * (4 * u ^ 50 * Real.log n) := by gcongr
        _ = _ := by ring
    have h5 : ((N n - (firstEdges n + 5 * sizeS n) : ℕ) : ℝ) ≤ (c + 1) * n := by
      have : ((N n - (firstEdges n + 5 * sizeS n) : ℕ) : ℝ) ≤ N n := by
        exact_mod_cast Nat.sub_le _ _
      linarith
    have h6 : (n : ℝ) ^ 2 / 4 ≤ n.choose 2 - (firstEdges n + 5 * sizeS n : ℕ) := by
      have h7 : ((firstEdges n + 5 * sizeS n : ℕ) : ℝ) ≤ (1 / 2 + η) * n := by
        push_cast; linarith
      rw [Nat.cast_choose_two]
      nlinarith
    have h8 : (0 : ℝ) ≤ n.choose 2 - (firstEdges n + 5 * sizeS n : ℕ) :=
      le_trans (by positivity) h6
    calc _ ≤ (32 * d * u ^ 50 * Real.log n) ^ 2 * ((c + 1) * n / ((n : ℝ) ^ 2 / 4)) := by
          gcongr
      _ = C' * Real.log n ^ 2 * (u ^ 100 / n) := by rw [hC']; field_simp
      _ ≤ C' * u * (u ^ 100 / n) := by gcongr
      _ = C' / u ^ 49 := by rw [h150]; field_simp
      _ ≤ C' / u := by gcongr; exact le_self_pow₀ hu (by norm_num)
  rw [← hun] at herr ⊢
  have h4 : prob n (N n) (fun G => ¬ HasCrossingCycle d (L n) G) ≤
      prob n (firstEdges n) (fun G =>
        ¬ (Nonempty (Supply G d (sizeG A d n) (sizeM A d n) (sizeB n) (sizeQ n)) ∧
          ∀ u v, G.dist u v ≤ sizeL n)) + C / u + C' / u :=
    h2.trans (add_le_add (h1.trans (add_le_add_right herr _)) h3)
  rw [prob_not hNn] at h4
  refine (sub_le_comm.1 h4).trans (prob_mono fun G _ hG => ?_)
  obtain ⟨k, g, i, -, h⟩ := hG
  exact ⟨k, g, i, h⟩

end Erdos1960
