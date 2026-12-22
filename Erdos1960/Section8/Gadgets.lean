module

public import Erdos1960.Section8.DiagonalScale

/-! # Section 8: cycles with prescribed diagonals above `n/2`

For `N ~ cn` with `c > 1/2` the random graph contains, with probability tending to `1`, a cycle with
exactly `d` diagonals, any two of which cross: here `(N - n/2) / n^{3/4}` is of the order `n^{1/4}`,
so that this is a case of `tendsto_prob_crossing_cycle_of_scale`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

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
  have hn0 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast (by omega : n ≠ 0)
  refine tendsto_prob_crossing_cycle_of_scale ?_ (isBigO_of_div_tendsto_nhds
    (hn0.mono fun _ h h' => absurd h' h) c hN) hd
  refine ((hN.sub_const (1 / 2)).pos_mul_atTop (sub_pos.2 hc)
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add h0]; norm_num
  have h2 : (0 : ℝ) < (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
  simp only [Function.comp_apply]
  rw [eq_div_iff h2.ne', mul_assoc, ← h1]
  field_simp

end Erdos1960
