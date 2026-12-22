module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Positivity

/-! # Section 8: the sizes of the parts of a cycle just above `n/2`

For `N = n/2 + ω n^{3/4}`, with `ω → ∞`, the parts of a cycle with crossing diagonals are chosen in
terms of `t = n^{1/12}`, of `r = √ω` and of a number `ρ → ∞` which is a small power of `r`: the
branches have about `ρ √n / r` points, the sets of the families about `r² √n` points, a family has
about `n^{1/4} / r³` sets, and two stages of about `r² n^{3/4} / 4` new edges join them. This module
contains the inequalities between these sizes. -/

@[expose] public section

namespace Erdos1960

open Filter Topology

/-- The number of points of the branches. -/
noncomputable def branchOrder (ρ r t : ℝ) : ℕ := ⌈ρ * t ^ 6 / r⌉₊

/-- The number of points of the sets of the families. -/
noncomputable def largeOrder (r t : ℝ) : ℕ := ⌈r ^ 2 * t ^ 6⌉₊

/-- The number of the sets of a family. -/
noncomputable def familySize (c r t : ℝ) : ℕ := ⌊c * t ^ 3 / r ^ 3⌋₊

/-- The number of new edges in each of the two stages. -/
noncomputable def stageEdges (r t : ℝ) : ℕ := ⌊r ^ 2 * t ^ 9 / 4⌋₊

/-- A sequence `ρ → ∞` such that `ω = ρ^{8d}` is the smaller one of `n^{1/12}` and of a given
sequence `x → ∞`. -/
theorem exists_scale {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) {d : ℕ} (hd : 1 ≤ d) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop atTop ∧ ∀ᶠ n : ℕ in atTop,
      (ρ n ^ (4 * d)) ^ 2 ≤ (n : ℝ) ^ (1 / 12 : ℝ) ∧ (ρ n ^ (4 * d)) ^ 2 ≤ x n ∧
        ((ρ n ^ (4 * d)) ^ 2 = (n : ℝ) ^ (1 / 12 : ℝ) ∨ (ρ n ^ (4 * d)) ^ 2 = x n) := by
  have hd0 : (0 : ℝ) < 8 * d := by positivity
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 12 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => min ((n : ℝ) ^ (1 / 12 : ℝ)) (x n)) atTop atTop :=
    tendsto_atTop.2 fun a => by
      filter_upwards [h1.eventually_ge_atTop a, hx.eventually_ge_atTop a] with n h h'
      exact le_min h h'
  refine ⟨fun n => (min ((n : ℝ) ^ (1 / 12 : ℝ)) (x n)) ^ (1 / (8 * d) : ℝ),
    (tendsto_rpow_atTop (by positivity)).comp h2, ?_⟩
  filter_upwards [h2.eventually_ge_atTop 0] with n hn
  have h3 : ((min ((n : ℝ) ^ (1 / 12 : ℝ)) (x n) ^ (1 / (8 * d) : ℝ)) ^ (4 * d)) ^ 2 =
      min ((n : ℝ) ^ (1 / 12 : ℝ)) (x n) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hn]
    have : (1 / (8 * d) : ℝ) * ((4 * d * 2 : ℕ) : ℝ) = 1 := by
      push_cast; field_simp; norm_num
    rw [this, Real.rpow_one]
  rw [h3]
  exact ⟨min_le_left _ _, min_le_right _ _, min_choice _ _⟩

variable {c ρ r t : ℝ}

theorem branchOrder_bounds (hρ : 1 ≤ ρ) (hr : ρ ≤ r) (ht : r ^ 2 ≤ t) :
    ρ * t ^ 6 / r ≤ branchOrder ρ r t ∧ (branchOrder ρ r t : ℝ) ≤ 2 * (ρ * t ^ 6 / r) := by
  have hr1 : 1 ≤ r := hρ.trans hr
  have ht1 : 1 ≤ t := (one_le_pow₀ hr1).trans ht
  have hr0 : 0 < r := by linarith
  have h1 : 1 ≤ ρ * t ^ 6 / r := by
    rw [le_div_iff₀ hr0, one_mul]
    calc r ≤ r ^ 2 := le_self_pow₀ hr1 (by norm_num)
      _ ≤ t := ht
      _ ≤ t ^ 6 := le_self_pow₀ ht1 (by norm_num)
      _ ≤ ρ * t ^ 6 := le_mul_of_one_le_left (by positivity) hρ
  refine ⟨Nat.le_ceil _, ?_⟩
  have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ ρ * t ^ 6 / r)).le
  rw [branchOrder]
  linarith

theorem largeOrder_bounds (hr : 1 ≤ r) (ht : r ^ 2 ≤ t) :
    r ^ 2 * t ^ 6 ≤ largeOrder r t ∧ (largeOrder r t : ℝ) ≤ 2 * (r ^ 2 * t ^ 6) := by
  have ht1 : 1 ≤ t := (one_le_pow₀ hr).trans ht
  have h1 : 1 ≤ r ^ 2 * t ^ 6 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr) (one_le_pow₀ ht1)
  refine ⟨Nat.le_ceil _, ?_⟩
  have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ r ^ 2 * t ^ 6)).le
  rw [largeOrder]
  linarith

theorem familySize_bounds (hc : 0 < c) (hρ : 1 ≤ ρ) (hr : ρ ≤ r) (ht : r ^ 2 ≤ t)
    (hcρ : 2 ≤ c * ρ) : c * t ^ 3 / r ^ 3 / 2 ≤ familySize c r t ∧
      (familySize c r t : ℝ) ≤ c * t ^ 3 / r ^ 3 ∧ c * ρ / 2 ≤ familySize c r t ∧
        1 ≤ familySize c r t := by
  have hr1 : 1 ≤ r := hρ.trans hr
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by linarith [(one_le_pow₀ hr1 : 1 ≤ r ^ 2)]
  have h1 : c * ρ ≤ c * t ^ 3 / r ^ 3 := by
    rw [le_div_iff₀ (by positivity), mul_assoc]
    gcongr
    calc ρ * r ^ 3 ≤ r ^ 3 * r ^ 3 := by
          gcongr
          exact hr.trans (le_self_pow₀ hr1 (by norm_num))
      _ = (r ^ 2) ^ 3 := by ring
      _ ≤ t ^ 3 := by gcongr
  have h2 : c * t ^ 3 / r ^ 3 / 2 ≤ familySize c r t := by
    have := Nat.lt_floor_add_one (c * t ^ 3 / r ^ 3)
    rw [familySize]
    linarith
  refine ⟨h2, Nat.floor_le (by positivity), by linarith, ?_⟩
  have h3 : (1 : ℝ) ≤ familySize c r t := by linarith
  exact_mod_cast h3

theorem stageEdges_bounds (hr : 1 ≤ r) (ht8 : 8 ≤ t) :
    r ^ 2 * t ^ 9 / 8 ≤ stageEdges r t ∧ (stageEdges r t : ℝ) ≤ r ^ 2 * t ^ 9 / 4 := by
  have ht1 : 1 ≤ t := by linarith
  have h1 : 8 ≤ r ^ 2 * t ^ 9 := by
    calc 8 ≤ t := ht8
      _ ≤ t ^ 9 := le_self_pow₀ ht1 (by norm_num)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr)
  have h2 := Nat.lt_floor_add_one (r ^ 2 * t ^ 9 / 4)
  exact ⟨by rw [stageEdges]; linarith, Nat.floor_le (by positivity)⟩

/-- The branches are smaller than the sets of the families. -/
theorem branchOrder_lt_largeOrder (hρ : 4 ≤ ρ) (hr : ρ ≤ r) (ht : r ^ 2 ≤ t) :
    20 * branchOrder ρ r t + 8 < 4 * largeOrder r t := by
  have hr0 : 0 < r := by linarith
  have ht1 : 1 ≤ t := (one_le_pow₀ (by linarith : 1 ≤ r)).trans ht
  have h1 := (branchOrder_bounds (by linarith) hr ht).2
  have h2 := (largeOrder_bounds (by linarith : 1 ≤ r) ht).1
  have h3 : ρ * t ^ 6 / r ≤ t ^ 6 := by
    rw [div_le_iff₀ hr0, mul_comm]; gcongr
  have h4 : 16 * t ^ 6 ≤ r ^ 2 * t ^ 6 := by
    gcongr; nlinarith
  have h5 : 1 ≤ t ^ 6 := one_le_pow₀ ht1
  have h6 : (20 * branchOrder ρ r t + 8 : ℝ) < 4 * largeOrder r t := by linarith
  exact_mod_cast h6

/-- The square of the number of points of the branches is small against `n = t^12`. -/
theorem branchOrder_sq_le (hρ : 1 ≤ ρ) (hr : ρ ^ 2 ≤ r) (ht : r ^ 2 ≤ t) :
    (branchOrder ρ r t : ℝ) ^ 2 ≤ 4 / ρ ^ 2 * t ^ 12 := by
  have hr1 : ρ ≤ r := (le_self_pow₀ hρ (by norm_num)).trans hr
  have hr0 : 0 < r := by linarith
  have hρ0 : 0 < ρ := by linarith
  have h1 := (branchOrder_bounds hρ hr1 ht).2
  calc (branchOrder ρ r t : ℝ) ^ 2 ≤ (2 * (ρ * t ^ 6 / r)) ^ 2 := by gcongr
    _ = 4 * ρ ^ 2 * t ^ 12 / r ^ 2 := by field_simp; ring
    _ ≤ 4 * ρ ^ 2 * t ^ 12 / (ρ ^ 2) ^ 2 := by gcongr
    _ = _ := by field_simp

/-- The bound for the division of the families, `ω^{3/2} → ∞`. -/
theorem familyError_le {C₂ : ℝ} (hc : 0 < c) (hρ : 1 ≤ ρ) (hr : ρ ≤ r) (ht : r ^ 2 ≤ t)
    (ht8 : 8 ≤ t) (hcρ : 256 ≤ c * ρ) (hC0 : 0 < C₂) (hC : C₂ ≤ t ^ 24 / 2) (d : ℕ) :
    2 * d * 2 ^ familySize c r t * Real.exp (-(stageEdges r t *
      ((familySize c r t * largeOrder r t : ℝ) ^ 2 / 16) / C₂)) ≤ 4 * d / (c * ρ) := by
  have hr1 : 1 ≤ r := hρ.trans hr
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by linarith
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨hM1, -, hM3, hM4⟩ := familySize_bounds hc hρ hr ht (by linarith)
  have hq := (largeOrder_bounds hr1 ht).1
  have hs := (stageEdges_bounds hr1 ht8).1
  set M : ℝ := (familySize c r t : ℝ) with hM
  have hM0 : 0 < M := by linarith [show 0 < c * ρ / 2 by positivity]
  have h1 : 2 * M ≤ stageEdges r t * ((M * largeOrder r t : ℝ) ^ 2 / 16) / C₂ := by
    rw [le_div_iff₀ hC0]
    calc 2 * M * C₂ ≤ 2 * M * (t ^ 24 / 2) := by gcongr
      _ = M * t ^ 24 := by ring
      _ ≤ M * t ^ 24 * (c * ρ / 256) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ M * t ^ 24 * (c * r ^ 3 / 256) := by
          gcongr
          exact hr.trans (le_self_pow₀ hr1 (by norm_num))
      _ = r ^ 2 * t ^ 9 / 8 * (M * (c * t ^ 3 / r ^ 3 / 2) * (r ^ 2 * t ^ 6) ^ 2 / 16) := by
          field_simp; ring
      _ ≤ stageEdges r t * (M * M * (largeOrder r t) ^ 2 / 16) := by gcongr
      _ = _ := by ring
  have h2 : (2 : ℝ) ^ familySize c r t ≤ Real.exp M := by
    rw [hM, ← mul_one ((familySize c r t : ℕ) : ℝ), Real.exp_natCast_mul]
    gcongr
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : Real.exp (-M) ≤ 2 / (c * ρ) := by
    calc Real.exp (-M) = 1 / Real.exp M := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / (c * ρ / 2) := by
          gcongr
          linarith [Real.add_one_le_exp M]
      _ = _ := by field_simp
  calc _ ≤ 2 * d * Real.exp M * Real.exp (-(2 * M)) := by gcongr
    _ = 2 * d * Real.exp (-M) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 2 * d * (2 / (c * ρ)) := by gcongr
    _ = _ := by ring

/-- The bound for the edges from the branches to the large parts. -/
theorem linkError_le {C₂ : ℝ} (hc : 0 < c) (hρ : 1 ≤ ρ) (hr : ρ ≤ r) (ht : r ^ 2 ≤ t)
    (ht8 : 8 ≤ t) (hcρ : 2 ≤ c * ρ) (hC0 : 0 < C₂) (hC : C₂ ≤ t ^ 24 / 2) (d : ℕ) :
    4 * d * Real.exp (-(stageEdges r t * (branchOrder ρ r t *
      (familySize c r t / 2 * largeOrder r t)) / C₂)) ≤ 64 * d / (c * ρ) := by
  have hr1 : 1 ≤ r := hρ.trans hr
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by linarith
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨hM1, -, -, -⟩ := familySize_bounds hc hρ hr ht hcρ
  have hq := (largeOrder_bounds hr1 ht).1
  have hb := (branchOrder_bounds hρ hr ht).1
  have hs := (stageEdges_bounds hr1 ht8).1
  have h1 : c * ρ / 16 ≤ stageEdges r t * (branchOrder ρ r t *
      (familySize c r t / 2 * largeOrder r t)) / C₂ := by
    rw [le_div_iff₀ hC0]
    calc c * ρ / 16 * C₂ ≤ c * ρ / 16 * (t ^ 24 / 2) := by gcongr
      _ = r ^ 2 * t ^ 9 / 8 * (ρ * t ^ 6 / r * (c * t ^ 3 / r ^ 3 / 2 / 2 * (r ^ 2 * t ^ 6))) := by
          field_simp; ring
      _ ≤ _ := by gcongr
  calc _ ≤ 4 * d * Real.exp (-(c * ρ / 16)) := by gcongr
    _ = 4 * d * (1 / Real.exp (c * ρ / 16)) := by rw [Real.exp_neg, one_div]
    _ ≤ 4 * d * (1 / (c * ρ / 16)) := by
        gcongr
        linarith [Real.add_one_le_exp (c * ρ / 16)]
    _ = _ := by field_simp; ring

/-- The number of points of the cycle is at most of the order of `n^{7/12} log n / ω^{3/2}`. -/
theorem cycleLength_le {Λ l : ℝ} {d : ℕ} (hc : 0 < c) (hρ : 1 ≤ ρ) (hr : ρ ≤ r) (ht : r ^ 2 ≤ t)
    (hcρ : 2 ≤ c * ρ) (hΛ : 1 ≤ Λ) (hl0 : 0 ≤ l) (hl : l ≤ 2 * t ^ 4 * Λ + 1) :
    8 * d * (familySize c r t * (l + 1) + 1) ≤ 40 * d * c * (t ^ 7 * Λ / r ^ 3) := by
  have hr1 : 1 ≤ r := hρ.trans hr
  have hr0 : 0 < r := by linarith
  have ht1 : 1 ≤ t := (one_le_pow₀ hr1).trans ht
  obtain ⟨-, hM2, -, hM4⟩ := familySize_bounds hc hρ hr ht hcρ
  have hM4' : (1 : ℝ) ≤ familySize c r t := by exact_mod_cast hM4
  have h1 : l + 2 ≤ 5 * (t ^ 4 * Λ) := by
    have : 1 ≤ t ^ 4 * Λ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht1) hΛ
    linarith
  calc 8 * d * (familySize c r t * (l + 1) + 1)
      ≤ 8 * d * (familySize c r t * (l + 1) + familySize c r t) := by gcongr
    _ = 8 * d * (familySize c r t * (l + 2)) := by ring
    _ ≤ 8 * d * (c * t ^ 3 / r ^ 3 * (5 * (t ^ 4 * Λ))) := by gcongr
    _ = _ := by field_simp; ring

/-- The bound for a further new edge that joins two points of the cycle. -/
theorem extraError_le {Λ L m : ℝ} {d : ℕ} (hc : 0 < c) (hρ : 1 ≤ ρ) (hr : ρ ≤ r)
    (hrd : ρ ^ (4 * d) = r) (ht : r ^ 2 ≤ t) (ht8 : 8 ≤ t) (hcρ : 2 ≤ c * ρ) (hΛ : 1 ≤ Λ)
    (hL0 : 0 ≤ L) (hL : L ≤ 40 * d * c * (t ^ 7 * Λ / r ^ 3)) (hm : t ^ 24 / 8 ≤ m) :
    (branchOrder ρ r t * (familySize c r t * largeOrder r t) : ℝ) ^ (4 * d) * L ^ 2 *
      ((stageEdges r t + stageEdges r t) / m) ^ (4 * d + 1) ≤
        (16 * c) ^ (4 * d) * (40 * d * c) ^ 2 * 4 * (Λ ^ 2 / t) := by
  have hr1 : 1 ≤ r := hρ.trans hr
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by linarith
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨-, hM2, -, -⟩ := familySize_bounds hc hρ hr ht hcρ
  have hq := (largeOrder_bounds hr1 ht).2
  have hb := (branchOrder_bounds hρ hr ht).2
  have hs := (stageEdges_bounds hr1 ht8).2
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  set σ : ℝ := (stageEdges r t + stageEdges r t) / m with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hσ1 : σ ≤ 4 * r ^ 2 / t ^ 15 := by
    calc σ ≤ (r ^ 2 * t ^ 9 / 4 + r ^ 2 * t ^ 9 / 4) / (t ^ 24 / 8) := by rw [hσ]; gcongr
      _ = _ := by field_simp; ring
  have h1 : branchOrder ρ r t * (familySize c r t * largeOrder r t) * σ ≤ 16 * c * ρ := by
    calc _ ≤ 2 * (ρ * t ^ 6 / r) * (c * t ^ 3 / r ^ 3 * (2 * (r ^ 2 * t ^ 6))) *
          (4 * r ^ 2 / t ^ 15) := by gcongr
      _ = _ := by field_simp; ring
  calc _ = (branchOrder ρ r t * (familySize c r t * largeOrder r t) * σ) ^ (4 * d) * L ^ 2 * σ := by
        ring
    _ ≤ (16 * c * ρ) ^ (4 * d) * (40 * d * c * (t ^ 7 * Λ / r ^ 3)) ^ 2 * (4 * r ^ 2 / t ^ 15) := by
        gcongr
    _ = (16 * c) ^ (4 * d) * (40 * d * c) ^ 2 * 4 * (Λ ^ 2 / t) * (r / r ^ 4) := by
        rw [mul_pow (16 * c) ρ, hrd]; field_simp
    _ ≤ (16 * c) ^ (4 * d) * (40 * d * c) ^ 2 * 4 * (Λ ^ 2 / t) * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        exact le_self_pow₀ hr1 (by norm_num)
    _ = _ := mul_one _

/-- The bound for the later edges that join two points of the cycle. -/
theorem laterError_le {Λ L m w K : ℝ} {d : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hL0 : 0 ≤ L)
    (hL : L ≤ 40 * d * c * (t ^ 7 * Λ / r ^ 3)) (hm : t ^ 24 / 8 ≤ m) (hw0 : 0 ≤ w)
    (hK : 0 ≤ K) (hw : w ≤ K * (r ^ 6 * t ^ 9)) :
    L ^ 2 * (w / m) ≤ (40 * d * c) ^ 2 * 8 * K * (Λ ^ 2 / t) := by
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  calc L ^ 2 * (w / m) ≤ (40 * d * c * (t ^ 7 * Λ / r ^ 3)) ^ 2 *
        (K * (r ^ 6 * t ^ 9) / (t ^ 24 / 8)) := by gcongr
    _ = _ := by field_simp

end Erdos1960
