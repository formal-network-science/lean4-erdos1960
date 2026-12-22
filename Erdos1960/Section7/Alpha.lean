module

public import Erdos1960.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Section 7: the function `α(c) = 2c - 1 - log 2c`

It is positive for `c ≠ 1/2`, and it stays between two positive numbers on a closed interval of
positive numbers that does not contain `1/2`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology

theorem exp_neg_alpha {c : ℝ} (hc : 0 < c) :
    Real.exp (-alpha c) = 2 * c * Real.exp (1 - 2 * c) := by
  rw [alpha, show -(2 * c - 1 - Real.log (2 * c)) = Real.log (2 * c) + (1 - 2 * c) by ring,
    Real.exp_add, Real.exp_log (by positivity)]

theorem alpha_pos {c : ℝ} (hc : 0 < c) (hc' : c ≠ 1 / 2) : 0 < alpha c := by
  have h1 : 2 * c ≠ 1 := fun h => hc' (by linarith)
  have h2 := Real.log_lt_sub_one_of_pos (by positivity : 0 < 2 * c) h1
  rw [alpha]; linarith

theorem alpha_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ alpha c := by
  have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * c)
  rw [alpha]; linarith

theorem hasDerivAt_alpha {c : ℝ} (hc : 0 < c) : HasDerivAt alpha (2 - 1 / c) c := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 c := by
    simpa using (hasDerivAt_id c).const_mul 2
  have h2 := (h1.sub_const 1).sub (h1.log (by positivity))
  refine h2.congr_deriv ?_
  have : c ≠ 0 := hc.ne'
  field_simp

theorem continuousAt_alpha {c : ℝ} (hc : 0 < c) : ContinuousAt alpha c :=
  (hasDerivAt_alpha hc).continuousAt

/-- On a closed interval of positive numbers without the point `1/2`, the function `α` lies between
two positive numbers. -/
theorem exists_alpha_bounds {a b : ℝ} (ha : 0 < a) (hab : b < 1 / 2 ∨ 1 / 2 < a) :
    ∃ m A : ℝ, 0 < m ∧ 0 < A ∧ ∀ c, a ≤ c → c ≤ b → m ≤ alpha c ∧ alpha c ≤ A := by
  rcases lt_or_ge b a with h | h
  · exact ⟨1, 1, one_pos, one_pos, fun c h1 h2 => absurd (h1.trans h2) (not_le.2 h)⟩
  have hcont : ContinuousOn alpha (Set.Icc a b) := fun c hc =>
    (continuousAt_alpha (ha.trans_le hc.1)).continuousWithinAt
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.2 h
  obtain ⟨x, hx, hx'⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨y, hy, hy'⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hpos : ∀ c ∈ Set.Icc a b, 0 < alpha c := by
    intro c hc
    refine alpha_pos (ha.trans_le hc.1) ?_
    rcases hab with h1 | h1
    · exact (hc.2.trans_lt h1).ne
    · exact (h1.trans_le hc.1).ne'
  exact ⟨alpha x, alpha y, hpos x hx, hpos y hy, fun c h1 h2 =>
    ⟨isMinOn_iff.1 hx' c ⟨h1, h2⟩, isMaxOn_iff.1 hy' c ⟨h1, h2⟩⟩⟩

/-- `α(c)` tends to `0`, with positive values, as `c → 1/2`. -/
theorem tendsto_alpha_half : Tendsto alpha (𝓝[≠] (1 / 2)) (𝓝[>] 0) := by
  have h0 : alpha (1 / 2) = 0 := by simp [alpha]
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (continuousAt_alpha (c := 1 / 2) (by norm_num)).tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have h1 : ∀ᶠ c : ℝ in 𝓝[≠] (1 / 2), 0 < c :=
      nhdsWithin_le_nhds (lt_mem_nhds (by norm_num))
    filter_upwards [h1, self_mem_nhdsWithin] with c h2 h3
    exact alpha_pos h2 h3

end Erdos1960
