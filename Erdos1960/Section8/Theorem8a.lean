module

public import Erdos1960.Basic.BalancedGraphs
public import Erdos1960.Section1.Corollaries
public import Erdos1960.Section1.Theorem1
public import Erdos1960.Section5.Cycles
public import Erdos1960.Section8.DiagonalMean
public import Erdos1960.Section8.DiagonalScale
public import Erdos1960.Section8.ShortCycles
public import Erdos1960.Section8.Window
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Section 8: cycles with diagonals

The threshold for a subgraph with `k` points and `k + d` edges is `n^{2 - k/(k+d)}`. For `d ≥ 1` it
is of greater order than `n`, so that no such subgraph of a given order appears when `N ~ cn`. For
the cycles of arbitrary order, the mean number of those with exactly `d ≥ 1` diagonals tends to a
positive limit when `N = (n + λ√n)/2 + o(√n)`. The limit is carried by rare events: with
probability tending to `1` no cycle of the random graph has a diagonal, as long as
`N ≤ n/2 + O(n^{2/3})`. When `(N - n/2) / n^{3/4}` tends to infinity and `N = O(n)` there are, with
probability tending to `1`, cycles with any prescribed number of diagonals. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset MeasureTheory Diagonal

variable {N : ℕ → ℕ}

/-- For `k ≥ 3` and `k ≤ l ≤ binom(k, 2)` there is a connected balanced graph with `k` points and
`l` edges. -/
theorem exists_connected_isBalanced {k l : ℕ} (hk : 3 ≤ k) (h : k ≤ l) (h' : l ≤ k.choose 2) :
    ∃ H : SimpleGraph (Fin k), H.Connected ∧ IsBalanced H ∧ H.edgeSet.ncard = l := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨H, h1, h2, h3⟩ := SimpleGraph.exists_connected_balanced hk h h'
  refine ⟨H, h1, isBalanced_iff_mul_le.2 fun S _ => ?_, h2⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, h2]
  exact h3 S

/-- **Section 8** (`s8:intro:threshold`). Let `k ≥ 4` and `k + d ≤ binom(k, 2)`, so that there are
graphs with `k` points and `k + d` edges. The threshold for a subgraph containing `k` points and
`k + d` edges is `n^{2 - k/(k+d)}`.

The paper refers to Theorem 1. Above the threshold it is applied to the connected balanced graphs
with `k` points and `k + d` edges; that there are such graphs, which the paper does not mention, is
`exists_connected_isBalanced`. Below the threshold the subgraph need not be balanced, but the mean
number (1.1) tends to `0` for every graph with `k` points and `k + d` edges
(`tendsto_prob_isContained_zero`). -/
theorem threshold_excess {k d : ℕ} (hk : 4 ≤ k) (h : k + d ≤ k.choose 2) :
    IsThreshold (fun _ G => ∃ H : SimpleGraph (Fin k), H.edgeSet.ncard = k + d ∧ H.IsContained G)
      fun n => (n : ℝ) ^ (2 - (k : ℝ) / (k + d)) := by
  have hcast : (k : ℝ) + d = (k + d : ℕ) := by push_cast; rfl
  let B : Set (SimpleGraph (Fin k)) := {H | H.Connected ∧ IsBalanced H ∧ H.edgeSet.ncard = k + d}
  have hB : IsBalancedClass (k + d) B :=
    ⟨exists_connected_isBalanced (by omega) (by omega) h, fun H hH => hH.1, fun H hH => hH.2.1,
      fun H hH => hH.2.2⟩
  have h1 := theorem1_isThreshold (by omega : 3 ≤ k) hB
  rw [hcast]
  refine ⟨⟨fun N hN hlim => tendsto_prob_isContained_zero (by omega) hN hlim, fun N hN hlim => ?_⟩,
    h1.monotone, h1.tendsto_atTop⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h1.one N hN hlim) tendsto_const_nhds
    (fun n => prob_mono fun G _ hG => ?_) fun n => prob_le_one _
  obtain ⟨H, hH, hc⟩ := hG
  exact ⟨H, hH.2.2, hc⟩

/-- **Section 8** (`s8:intro`). If `N ~ cn`, the probability of the presence of a subgraph having
`k` points and `k + d` edges tends to `0`, for each pair of numbers `k ≥ 4`, `d ≥ 1`: `n` is of
smaller order than the threshold `n^{2 - k/(k+d)}`. For `k ≤ 3`, and whenever
`k + d > binom(k, 2)`, there are no graphs with `k` points and `k + d` edges. -/
theorem tendsto_prob_excess {c : ℝ} (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (k : ℕ)
    {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n => prob n (N n) fun G => ∃ H : SimpleGraph (Fin k),
      H.edgeSet.ncard = k + d ∧ H.IsContained G) atTop (𝓝 0) := by
  classical
  rcases Nat.lt_or_ge (k.choose 2) (k + d) with h | h
  · -- there is no such graph
    have h1 : ∀ H : SimpleGraph (Fin k), H.edgeSet.ncard ≠ k + d := by
      intro H
      have h2 := SimpleGraph.card_edgeFinset_le_card_choose_two (G := H)
      rw [Fintype.card_fin, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at h2
      omega
    refine tendsto_const_nhds.congr fun n => ?_
    simp [prob, h1]
  have hk : 4 ≤ k := by
    by_contra hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [Nat.choose] at h <;> omega
  refine (threshold_excess hk h).zero N (admissible_of_tendsto_div hN) ?_
  -- `n` is of smaller order than the threshold
  have hkd : (0 : ℝ) < k + d := by positivity
  have h1 : (0 : ℝ) < 1 - (k : ℝ) / (k + d) := by
    rw [sub_pos, div_lt_one hkd, lt_add_iff_pos_right]; exact_mod_cast hd
  have h2 := hN.mul ((tendsto_rpow_neg_atTop h1).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp]
  rw [Real.rpow_neg hn0.le, show (2 : ℝ) - (k : ℝ) / (k + d) = 1 + (1 - (k : ℝ) / (k + d))
    by ring, Real.rpow_add hn0, Real.rpow_one]
  field_simp

/-- **Section 8** (`s8:intro:critical`). For `c = 1/2` the probability of the presence of a subgraph
of arbitrary order having more edges than points does not tend to `0` either, when
`N(n) ≥ n/2 - a n^{2/3}` for some `a`.

The paper asserts this for every `N ~ n/2`. It is false when `n/2 - N` is of greater order than
`n^{2/3}`: then every component is a tree or has exactly one cycle, with probability tending to `1`
(known from the literature, not proved here: T. Łuczak, "Component behavior near the critical point
of the random graph process", Random Structures and Algorithms 1 (1990)).

Departure from the paper: the paper derives this from Theorem 8a, whose limit distribution is false:
for `N = n/2 + O(n^{2/3})` no cycle has a diagonal, with probability tending to `1` (`theorem8a`).
The subgraph with more edges than points is found here, for such `N`, in six groups of points of
order `n^{2/3}` that new edges join with each other (`liminf_prob_isJoined_pos`), and more edges do
not destroy it. -/
theorem liminf_prob_excess_critical (hN : Admissible N) {a : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 - a * (n : ℝ) ^ (2 / 3 : ℝ) ≤ N n) :
    0 < liminf (fun n => prob n (N n) fun G => ∃ H : G.Subgraph,
      H.verts.ncard < H.edgeSet.ncard) atTop := by
  -- the first `n/2` of the edges, if there are more
  have h1 : (fun n => ((min (N n) (n / 2) : ℕ) : ℝ) - n / 2) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) := by
    refine IsBigO.of_bound (|a| + 1) ?_
    filter_upwards [h, eventually_ge_atTop 1] with n h2 hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have h3 : a * (n : ℝ) ^ (2 / 3 : ℝ) ≤ |a| * (n : ℝ) ^ (2 / 3 : ℝ) := by
      gcongr; exact le_abs_self a
    have h4 : 0 ≤ |a| * (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have h5 : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
    have h6 : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
      linarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), Nat.cast_min, abs_le]
    constructor
    · rcases min_choice (N n : ℝ) ((n / 2 : ℕ) : ℝ) with h7 | h7 <;> rw [h7] <;> linarith
    · linarith [min_le_right (N n : ℝ) ((n / 2 : ℕ) : ℝ)]
  refine (liminf_prob_isJoined_pos h1).trans_le (liminf_le_liminf ?_
    (isBoundedUnder_of ⟨0, fun n => prob_nonneg _⟩)
    (isBoundedUnder_of ⟨1, fun n => prob_le_one _⟩).isCoboundedUnder_ge)
  filter_upwards [hN] with n hn
  refine (prob_mono fun G _ hG => ?_).trans
    (prob_mono_edges (min_le_left _ _) hn fun G G' hGG' hG => ?_)
  · obtain ⟨A, B, h⟩ := hG
    exact h.exists_subgraph
  · obtain ⟨H, hH⟩ := hG
    refine ⟨H.map (SimpleGraph.Hom.ofLE hGG'), ?_⟩
    rw [SimpleGraph.Subgraph.map_verts, SimpleGraph.Subgraph.edgeSet_map]
    simpa using hH

/-- **(8.3)** (`eq:8.3`). The mean number of the cycles with exactly `d ≥ 1` diagonals: a `k`-gon
has `k(k-3)/2` diagonals, of which `d` belong to the graph and the others do not.

The paper does not say that `d ≥ 1`. For `d = 0` the sum starts at the triangles, which have no
diagonals, and not at `k = 4`, and when `N = (n + λ√n)/2 + o(√n)` the mean value is not bounded. -/
theorem equation8_3 {n N d : ℕ} (hd : 1 ≤ d) :
    mean n N (fun G => (diagonalCycles d G : ℝ)) =
      ∑ k ∈ Icc 4 n, 1 / 2 * (n.choose k : ℝ) * (k - 1).factorial *
        (k * (k - 3) / 2).choose d * if k + d ≤ N then
          ((n.choose 2 - k.choose 2).choose (N - k - d) : ℝ) / (n.choose 2).choose N else 0 := by
  exact mean_diagonalCycles hd

/-- The limit `ϱ` of (8.5) is positive. -/
theorem diagonalMean_pos (d : ℕ) (l : ℝ) : 0 < diagonalMean d l := by
  refine mul_pos (by positivity) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioi (0 : ℝ)) fun y hy => ⟨?_, hy⟩)
    · simp
    · have hy : 0 < y := hy
      rw [Function.mem_support]
      positivity
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
    have hy : 0 < y := hy
    simp only [Pi.zero_apply]
    positivity
  · exact integrableOn_diagonal _ _

/-- **(8.4)** (`eq:8.4`). The mean number of the cycles with exactly `d ≥ 1` diagonals, for
`N(n) = (n + λ√n)/2 + o(√n)`.

The terms of (8.3) are compared with those of the sum on the right. For `k ~ y√n` their quotient
tends to `1` (`tendsto_chordTerm_div_expTerm`), and the terms of the other orders are negligible, so
that the difference of the two sums tends to `0` (`tendsto_sum_chordTerm_sub`). The sum on the right
has a positive limit (`tendsto_sum_expTerm`), so that the two sums are equivalent. As in (8.3),
`d ≥ 1` is assumed: for `d = 0` the sum of (8.3) starts at the triangles, and the mean value is not
bounded.

Departure from the paper: the paper prints the exponent `3k²/2n`. The condition that the other
diagonals of the cycle do not belong to the graph contributes `k²/2n` more, so that the exponent is
`2k²/n`. -/
theorem equation8_4 {d : ℕ} (hd : 1 ≤ d) {l : ℝ}
    (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2))) :
    (fun n => mean n (N n) fun G => (diagonalCycles d G : ℝ)) ~[atTop] fun n : ℕ =>
      1 / (2 ^ (d + 1) * d.factorial * (n : ℝ) ^ d) *
        ∑ k ∈ Icc 4 n, (k : ℝ) ^ (2 * d - 1) * (1 + l / √n) ^ k *
          Real.exp (-(2 * (k : ℝ) ^ 2 / n)) := by
  have h1 : (fun n => mean n (N n) fun G => (diagonalCycles d G : ℝ)) =ᶠ[atTop]
      fun n => ∑ k ∈ Icc 4 n, chordTerm n (N n) d k := by
    filter_upwards [admissible_of_tendsto_div (tendsto_div_of_window hN)] with n hn
    rw [equation8_3 hd]
    rfl
  have h2 : (fun n => ∑ k ∈ Icc 4 n, chordTerm n (N n) d k) ~[atTop]
      fun n => ∑ k ∈ Icc 4 n, expTerm d l n k := by
    have h3 := (isEquivalent_const_iff_tendsto (diagonalMean_pos d l).ne').2
      (tendsto_sum_expTerm hd l)
    exact (isLittleO_const_iff (diagonalMean_pos d l).ne').2 (tendsto_sum_chordTerm_sub hd hN)
      |>.trans_isBigO h3.isBigO_symm
  refine (h1.trans_isEquivalent h2).congr_right (Eventually.of_forall fun n => ?_)
  simp only [mul_sum, expTerm]

/-- **Theorem 8a** (`thm:8a:mean`), (8.5). If `N(n) = (n + λ√n)/2 + o(√n)`, then the mean number of
cycles with exactly `d ≥ 1` diagonals tends to `ϱ`.

It follows from (8.4), where the sum tends to an integral over `y = k / √n` (`tendsto_sum_expTerm`).
The paper does not say that `d ≥ 1`. For `d = 0` the sum of (8.3) starts at the triangles, the mean
value is not bounded, and the integral of (8.2) diverges.

Departure from the paper: the constants of `ϱ` (`diagonalMean`) differ from those that the paper
prints, `6^d` and `λ/√3` instead of `8^d` and `λ/2`, because the exponent in (8.4) is `2k²/n` and
not `3k²/2n`. -/
theorem theorem8a_mean {d : ℕ} (hd : 1 ≤ d) {l : ℝ}
    (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2))) :
    Tendsto (fun n => mean n (N n) fun G => (diagonalCycles d G : ℝ)) atTop
      (𝓝 (diagonalMean d l)) := by
  refine (equation8_4 hd hN).symm.tendsto_nhds ((tendsto_sum_expTerm hd l).congr fun n => ?_)
  rw [mul_sum]
  rfl

/-- **Theorem 8a** (`thm:8a`), and the second half of the remark that follows it. If
`N ≤ n/2 + O(n^{2/3})`, then with probability tending to `1` no cycle contained in `Γ_{n,N(n)}` has
a diagonal. The paper asserts, for `N(n) = (n + λ√n)/2 + o(√n)`, that the number of cycles with
exactly `d` diagonals has in the limit the Poisson distribution with mean value `ϱ`, which is false
for `d ≥ 1`: the mean value comes from rare events. The second half of the remark, that there are no
such cycles for `N(n) = n/2 - ω_n √n`, holds for `d ≥ 1`. For `d = 0` it fails when `N ~ n/2`: a
cycle of the least order has no diagonal, and there are cycles with probability tending to `1`
(Theorem 5b).

Departure from the paper: the paper refers to the method of the proof of Theorem 2a, in which all
the factorial moments converge to those of the Poisson distribution. This is not possible here, as
the limit distribution is another one. The cycles longer than `ω n^{1/3}`, where `ω` tends slowly to
infinity, do not appear with probability tending to `1` (`tendsto_prob_longCycle`), and the mean
number of the pairs of a shorter cycle and one of its diagonals tends to `0`
(`prob_short_cycle_diagonal_le`). -/
theorem theorem8a {a : ℝ}
    (hN : ∀ᶠ n in atTop, (N n : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ)) :
    Tendsto (fun n => prob n (N n) fun G => ∃ d, 1 ≤ d ∧ 0 < diagonalCycles d G) atTop (𝓝 0) := by
  set ω : ℕ → ℝ := fun n => Real.log (Real.log n) with hω
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hn
  have hω' : Tendsto ω atTop atTop := Real.tendsto_log_atTop.comp hlog
  set A : ℝ := 2 + 4 * |a| with hA
  have hA0 : 0 ≤ A := by positivity
  have hlim : Tendsto (fun n : ℕ => 8 * (Real.log n ^ (A + 1) / (n : ℝ) ^ (1 / 3 : ℝ))) atTop
      (𝓝 0) := by
    have := ((isLittleO_log_rpow_rpow_atTop (A + 1) (by norm_num : (0 : ℝ) < 1 / 3)).comp_tendsto
      hn).tendsto_div_nhds_zero.const_mul 8
    rw [mul_zero] at this
    exact this
  have h1 := (tendsto_prob_longCycle hN hω').add hlim
  rw [add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ h1
  filter_upwards [hN, hω'.eventually_ge_atTop 0, eventually_ge_atTop 2,
    hn.eventually_ge_atTop ((A + 4) ^ 3), hlog.eventually_gt_atTop 0] with n hNn hω0 hn2 hnA hlog0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- `n = t³`
  set t : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with ht
  have ht0 : 0 < t := by positivity
  have ht3 : t ^ 3 = n := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have ht2 : (n : ℝ) ^ (2 / 3 : ℝ) = t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have htA : A + 4 ≤ t := by
    rw [← ht3] at hnA
    exact le_of_pow_le_pow_left₀ (by norm_num) ht0.le hnA
  rw [ht2] at hNn
  have ha : a * t ^ 2 ≤ |a| * t ^ 2 := by gcongr; exact le_abs_self a
  have hNn' : (N n : ℝ) ≤ n := by
    have : |a| * t ^ 2 ≤ t ^ 3 / 2 := by nlinarith [sq_nonneg t, abs_nonneg a]
    rw [ht3] at this
    linarith
  have hadm : N n ≤ n.choose 2 := by
    have h2 : (n : ℝ) ≤ n.choose 2 := by
      rw [Nat.cast_choose_two]
      have : (4 : ℝ) ≤ n := by
        rw [← ht3]
        have : 4 ≤ t := by linarith
        nlinarith [sq_nonneg t]
      nlinarith
    exact_mod_cast hNn'.trans h2
  set K : ℕ := ⌊ω n * t⌋₊ with hK
  have hKt : (K : ℝ) ≤ ω n * t := Nat.floor_le (by positivity)
  set p := (N n : ℝ) / n.choose 2 with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 4 / n := by
    refine (div_choose_two_le hn2 (N n)).trans ?_
    rw [div_le_div_iff₀ (by positivity) hn0]
    nlinarith
  have hp2 : n * p ≤ 1 + A / t := by
    have h2 : n * p = 2 * N n / (n - 1) := by
      rw [hp, Nat.cast_choose_two]; field_simp
    have hn1 : (0 : ℝ) < n - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have h3 : A / t ≤ 1 := (div_le_one ht0).2 (by linarith)
    have h4 : A / t * t ^ 3 = A * t ^ 2 := by field_simp
    have h5 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ (by linarith)
    rw [h2, div_le_iff₀ hn1, ← ht3]
    rw [← ht3] at hNn
    have h6 : (1 + A / t) * (t ^ 3 - 1) = t ^ 3 + A * t ^ 2 - 1 - A / t := by
      linear_combination h4
    rw [h6, hA]
    nlinarith [abs_nonneg a, mul_nonneg (abs_nonneg a) (sq_nonneg t)]
  have h2 : prob n (N n) (fun G => ∃ (k d : ℕ) (H : G.Subgraph), 3 ≤ k ∧ k ≤ K ∧ 1 ≤ d ∧
      Nonempty (SimpleGraph.cycleGraph k ≃g H.coe) ∧ (diagonals H).ncard = d) ≤
      8 * (Real.log n ^ (A + 1) / t) := by
    refine (prob_short_cycle_diagonal_le hadm K).trans ?_
    have h3 : ∀ k ∈ Icc 3 n, (if k ≤ K then (k : ℝ) * (n * p) ^ k * p else 0) ≤
        if k ∈ Icc 1 K then K * Real.exp (A * ω n) * (4 / n) else 0 := by
      intro k hk
      have hk := (mem_Icc.1 hk).1
      by_cases hkK : k ≤ K
      · rw [ite_eq_left hkK, ite_eq_left (mem_Icc.2 ⟨by omega, hkK⟩)]
        have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK
        have h4 : (n * p) ^ k ≤ Real.exp (A * ω n) := by
          calc (n * p) ^ k ≤ Real.exp (A / t) ^ k := by
                gcongr
                exact hp2.trans (by linarith [Real.add_one_le_exp (A / t)])
            _ = Real.exp (A * (k / t)) := by
                rw [← Real.exp_natCast_mul]; congr 1; ring
            _ ≤ Real.exp (A * ω n) := by
                refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hA0)
                rw [div_le_iff₀ ht0]; exact hkK'.trans hKt
        gcongr
      · rw [ite_eq_right hkK, ite_eq_right fun h => hkK (mem_Icc.1 h).2]
    refine (sum_le_sum h3).trans ?_
    rw [← sum_filter]
    have h5 : #((Icc 3 n).filter fun k => k ∈ Icc 1 K) ≤ K := by
      refine (card_le_card (t := Icc 1 K) fun k hk => (mem_filter.1 hk).2).trans ?_
      simp
    rw [sum_const, nsmul_eq_mul]
    have h6 : ω n ^ 2 ≤ 2 * Real.exp (ω n) := by
      have := Real.pow_div_factorial_le_exp (ω n) hω0 2
      rw [Nat.factorial_two, div_le_iff₀ (by norm_num)] at this
      push_cast at this
      linarith
    have h7 : Real.exp (ω n) = Real.log n := Real.exp_log hlog0
    have h8 : Real.exp (A * ω n) * Real.exp (ω n) = Real.log n ^ (A + 1) := by
      rw [← Real.exp_add, Real.rpow_def_of_pos hlog0]; congr 1; rw [hω]; ring
    calc (#((Icc 3 n).filter fun k => k ∈ Icc 1 K) : ℝ) * (K * Real.exp (A * ω n) * (4 / n))
        ≤ K * (K * Real.exp (A * ω n) * (4 / n)) := by
          gcongr
      _ ≤ (ω n * t) * ((ω n * t) * Real.exp (A * ω n) * (4 / n)) := by gcongr
      _ = ω n ^ 2 * Real.exp (A * ω n) * (4 / t) := by rw [← ht3]; field_simp
      _ ≤ 2 * Real.exp (ω n) * Real.exp (A * ω n) * (4 / t) := by gcongr
      _ = _ := by rw [← h8]; ring
  refine le_trans (le_trans (prob_mono fun G _ hG => ?_) (prob_or_le _ _)) (add_le_add_right h2 _)
  obtain ⟨d, hd, hG⟩ := hG
  rw [diagonalCycles, Set.ncard_pos (Set.toFinite _)] at hG
  obtain ⟨H, ⟨k, hk, hH⟩, hdH⟩ := hG
  by_cases hkK : k ≤ K
  · exact Or.inr ⟨k, d, H, hk, hkK, hd, hH, hdH⟩
  · refine Or.inl ⟨k, hk, ?_, ?_⟩
    · exact (Nat.floor_lt (by positivity)).1 (not_le.1 hkK)
    · rw [cycleCount, Set.ncard_pos (Set.toFinite _)]
      exact ⟨H, hH⟩

/-- **Theorem 8a** (`thm:8a:not-poisson`). For `N(n) = (n + λ√n)/2 + o(√n)` the number of cycles
with exactly `d ≥ 1` diagonals does not have in the limit a Poisson distribution with a positive
mean value. -/
theorem theorem8a_not_poisson {d : ℕ} (hd : 1 ≤ d) {l : ℝ}
    (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2))) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ¬ ∀ j : ℕ, Tendsto (fun n => prob n (N n) fun G => diagonalCycles d G = j) atTop
      (𝓝 (ϱ ^ j * Real.exp (-ϱ) / j.factorial)) := by
  intro h
  have h1 : ∀ᶠ n in atTop, (N n : ℝ) ≤ n / 2 + (|l| / 2 + 1) * (n : ℝ) ^ (2 / 3 : ℝ) := by
    filter_upwards [hN.eventually_lt_const (show l / 2 < |l| / 2 + 1 by linarith [le_abs_self l]),
      eventually_ge_atTop 1] with n h1 h2
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast h2
    have h3 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
    rw [div_lt_iff₀ h3] at h1
    have h4 : √(n : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h2 (by norm_num)
    have h5 : (|l| / 2 + 1) * √(n : ℝ) ≤ (|l| / 2 + 1) * (n : ℝ) ^ (2 / 3 : ℝ) := by gcongr
    linarith
  -- with probability tending to `1` there are no such cycles
  have h2 := (theorem8a h1).const_sub 1
  rw [sub_zero] at h2
  have h3 : Tendsto (fun n => prob n (N n) fun G => diagonalCycles d G = 0) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_
      (Eventually.of_forall fun n => prob_le_one _)
    filter_upwards [admissible_of_tendsto_div (tendsto_div_of_window hN)] with n hn
    rw [← prob_not hn]
    refine prob_mono fun G _ hG => ?_
    by_contra h0
    exact hG ⟨d, hd, Nat.pos_of_ne_zero h0⟩
  have h4 := tendsto_nhds_unique h3 (h 0)
  rw [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one] at h4
  have h5 : Real.exp (-ϱ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  linarith

/-- **Section 8** (`s8:remark`), the first half of the remark that follows Theorem 8a. If
`(N(n) - n/2) / n^{3/4}` tends to infinity and `N(n) = O(n)`, the probability that `Γ_{n,N(n)}`
contains cycles with any prescribed number of diagonals tends to `1`.

The paper asserts it for `N(n) = n/2 + ω_n √n` with `ω_n → ∞`. For `d ≥ 1` this is false when `ω_n`
is of smaller order than `n^{1/4}`: then no cycle has a diagonal, with probability tending to `1`.
For
`ω_n = O(n^{1/6})` this is `theorem8a`; the whole range is known from the literature and is not
proved here (T. Łuczak, "Cycles in a random graph near the critical point", Random Structures and
Algorithms 2 (1991), Theorem 5). The paper states no upper bound of `N`, but one is needed: a cycle
of order `k` in the complete graph has `k (k - 3) / 2` diagonals, which is never `1`. Here it is
`N = O(n)`.

Departure from the paper: the paper derives the remark from Theorem 8a, whose limit distribution is
false. For `d ≥ 1` it follows here from the presence of cycles with `d` prescribed diagonals and no
others (`tendsto_prob_crossing_cycle_of_scale`). For `d = 0` a cycle of the least order has no
diagonal, and there are cycles by Theorem 5b. -/
theorem tendsto_prob_diagonalCycles
    (hN : Tendsto (fun n : ℕ => ((N n : ℝ) - n / 2) / (n : ℝ) ^ (3 / 4 : ℝ)) atTop atTop)
    (hN' : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)) (d : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => 0 < diagonalCycles d G) atTop (𝓝 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- a cycle of the least order has no diagonals
    have hadm : Admissible N := by
      refine admissible_of_tendsto_div_sq ?_
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
        refine (tendsto_const_div_atTop_nhds_zero_nat 1).congr fun n => ?_
        rcases eq_or_ne (n : ℝ) 0 with h | h
        · simp [h]
        · field_simp
      exact (hN'.mul (isBigO_refl (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) atTop)).trans_tendsto h1
    let N' : ℕ → ℕ := fun n => ⌊(1 / 2 : ℝ) * n⌋₊
    have hN₀ : Tendsto (fun n => (N' n : ℝ) / n) atTop (𝓝 (1 / 2)) :=
      (tendsto_nat_floor_mul_div_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (theorem5b_critical hN₀) tendsto_const_nhds
      ?_ (Eventually.of_forall fun n => prob_le_one _)
    filter_upwards [hadm, hN.eventually_ge_atTop 0, eventually_gt_atTop 0] with n h1 h2 h3
    have h3 : (0 : ℝ) < n := by exact_mod_cast h3
    have h4 : N' n ≤ N n := by
      have h5 : 0 ≤ (N n : ℝ) - n / 2 := by
        by_contra h6
        exact absurd h2 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h6) (by positivity)))
      have : (N' n : ℝ) ≤ 1 / 2 * n := Nat.floor_le (by positivity)
      exact_mod_cast (show (N' n : ℝ) ≤ N n by linarith)
    refine (prob_mono_edges h4 h1 fun G H hGH hG hH => hG (hH.anti hGH)).trans
      (prob_mono fun G _ hG => diagonalCycles_zero_pos hG)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_prob_crossing_cycle_of_scale hN hN' hd) tendsto_const_nhds
      (fun n => prob_mono fun G _ hG => ?_) fun n => prob_le_one _
    obtain ⟨k, g, i, hk, hg, hi, h1, h2⟩ := hG
    exact diagonalCycles_pos_of_crossing g i hk hg hi h1 h2

/-- If `N(n) ~ cn` with `c > 1/2`, then `(N(n) - n/2) / n^{3/4}` tends to infinity. -/
theorem tendsto_scale_of_supercritical {c : ℝ} (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => ((N n : ℝ) - n / 2) / (n : ℝ) ^ (3 / 4 : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ((hN.sub_const (1 / 2)).pos_mul_atTop (by linarith) h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (n : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hn]; norm_num
  have h3 : (0 : ℝ) < (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have h4 : ((N n : ℝ) / n - 1 / 2) * (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) =
      (N n : ℝ) - n / 2 := by
    rw [mul_assoc, mul_comm ((n : ℝ) ^ (1 / 4 : ℝ)), ← h2]
    field_simp
  rw [eq_div_iff h3.ne', h4]

/-- **Section 8** (`s8:intro:arbitrary`). If `N ~ cn` with `c > 1/2`, the probability of the
presence of a subgraph of arbitrary order having more edges than points tends to `1`.

Departure from the paper: the paper derives this from Theorem 8a, whose limit distribution is false.
A cycle with one diagonal has more edges than points, and there are such cycles by
`tendsto_prob_diagonalCycles`. -/
theorem tendsto_prob_excess_arbitrary {c : ℝ} (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => ∃ H : G.Subgraph,
      H.verts.ncard < H.edgeSet.ncard) atTop (𝓝 1) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_prob_diagonalCycles
      (tendsto_scale_of_supercritical hc hN) (isBigO_of_tendsto_div hN) 1) tendsto_const_nhds
    (fun _ => prob_mono fun _ _ hG => exists_excess_of_diagonalCycles le_rfl hG)
    fun _ => prob_le_one _

end Erdos1960
