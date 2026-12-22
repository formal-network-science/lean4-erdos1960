module

public import Erdos1960.Model.Evolution
public import Erdos1960.Section2.Bounds

/-! # Section 8: cycles with prescribed diagonals above `n/2`

For `N ~ cn` with `c > 1/2` the random graph contains, with probability tending to `1`, a cycle with
exactly `d` diagonals, any two of which cross. At `N = n/2` there are isolated trees with an edge
`uv` such that two large branches are attached to `u` and two to `v`, and larger isolated trees.
New edges join these branches through the larger trees to a cycle that passes through every `u` and
then through every `v`: the edges `uv` are its diagonals. -/

@[expose] public section

namespace Erdos1960

open Filter Topology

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
  sorry

end Erdos1960
