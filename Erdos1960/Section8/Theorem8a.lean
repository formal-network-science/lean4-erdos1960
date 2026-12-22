module

public import Erdos1960.Section5.Cycles
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Section 8: cycles with diagonals

The mean number of the cycles with exactly `d` diagonals tends to a positive limit when
`N = (n + λ√n)/2 + o(√n)`. The limit is carried by rare events: with probability tending to `1` no
cycle of the random graph has a diagonal, as long as `N ≤ n/2 + O(n^{2/3})`. For `N ~ cn` with
`c > 1/2` there are, with probability tending to `1`, cycles with any prescribed number of
diagonals. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset MeasureTheory

variable {N : ℕ → ℕ}

/-- **Section 8** (`s8:intro`). If `N ~ cn`, the probability of the presence of a subgraph having `k`
points and `k + d` edges tends to `0`, for each pair of numbers `k ≥ 4`, `d ≥ 1`. -/
theorem tendsto_prob_excess {c : ℝ} (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (k : ℕ)
    {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n => prob n (N n) fun G => ∃ H : SimpleGraph (Fin k),
      H.edgeSet.ncard = k + d ∧ H.IsContained G) atTop (𝓝 0) := by
  sorry

/-- **Section 8** (`s8:intro:arbitrary`). If `N ~ cn` with `c > 1/2`, the probability of the presence
of a subgraph of arbitrary order having more edges than points tends to `1`. -/
theorem tendsto_prob_excess_arbitrary {c : ℝ} (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => ∃ H : G.Subgraph,
      H.verts.ncard < H.edgeSet.ncard) atTop (𝓝 1) := by
  sorry

/-- The diagonals of a subgraph `H` in `G`: the edges of `G` between points of `H` that are not edges
of `H`. -/
def diagonals {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | (∀ v ∈ e, v ∈ H.verts) ∧ e ∉ H.edgeSet}

/-- `χ_{n,N}(d)`: the number of cycles of arbitrary order contained in `G` which are such that
exactly `d` diagonals of the cycle belong also to `G`. -/
noncomputable def diagonalCycles {V : Type*} (d : ℕ) (G : SimpleGraph V) : ℕ :=
  {H : G.Subgraph | (∃ k, 3 ≤ k ∧ Nonempty (SimpleGraph.cycleGraph k ≃g H.coe)) ∧
    (diagonals H).ncard = d}.ncard

/-- **(8.3)** (`eq:8.3`). -/
theorem equation8_3 {n N d : ℕ} (hd : 1 ≤ d) (h : N ≤ n.choose 2) :
    mean n N (fun G => (diagonalCycles d G : ℝ)) =
      ∑ k ∈ Icc 4 n, 1 / 2 * (n.choose k : ℝ) * (k - 1).factorial *
        (k * (k - 3) / 2).choose d * if k + d ≤ N then
          ((n.choose 2 - k.choose 2).choose (N - k - d) : ℝ) / (n.choose 2).choose N else 0 := by
  sorry

/-- **(8.4)** (`eq:8.4`). -/
theorem equation8_4 {d : ℕ} (hd : 1 ≤ d) {l : ℝ}
    (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2))) :
    (fun n => mean n (N n) fun G => (diagonalCycles d G : ℝ)) ~[atTop] fun n : ℕ =>
      1 / (2 ^ (d + 1) * d.factorial * (n : ℝ) ^ d) *
        ∑ k ∈ Icc 4 n, (k : ℝ) ^ (2 * d - 1) * (1 + l / √n) ^ k *
          Real.exp (-(2 * (k : ℝ) ^ 2 / n)) := by
  sorry

/-- **(8.2)** (`eq:8.2`). `ϱ = (1 / (2 · 8^d d!)) ∫ y^{2d-1} e^{λy/2 - y²/2} dy`, over `y ≥ 0`. -/
noncomputable def diagonalMean (d : ℕ) (l : ℝ) : ℝ :=
  1 / (2 * 8 ^ d * d.factorial) *
    ∫ y in Set.Ioi (0 : ℝ), y ^ (2 * d - 1) * Real.exp (l * y / 2 - y ^ 2 / 2)

/-- **Theorem 8a** (`thm:8a:mean`), (8.5). If `N(n) = (n + λ√n)/2 + o(√n)`, then the mean number of
cycles with exactly `d ≥ 1` diagonals tends to `ϱ`. -/
theorem theorem8a_mean {d : ℕ} (hd : 1 ≤ d) {l : ℝ}
    (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2))) :
    Tendsto (fun n => mean n (N n) fun G => (diagonalCycles d G : ℝ)) atTop
      (𝓝 (diagonalMean d l)) := by
  sorry

theorem diagonalMean_pos {d : ℕ} (hd : 1 ≤ d) (l : ℝ) : 0 < diagonalMean d l := by
  sorry

/-- **Theorem 8a** (`thm:8a`), and the second half of the remark that follows it (`s8:remark:below`).
If `N ≤ n/2 + O(n^{2/3})`, then with probability tending to `1` no cycle contained in `Γ_{n,N(n)}` has
a diagonal. -/
theorem theorem8a {a : ℝ}
    (hN : ∀ᶠ n in atTop, (N n : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ)) :
    Tendsto (fun n => prob n (N n) fun G => ∃ d, 1 ≤ d ∧ 0 < diagonalCycles d G) atTop (𝓝 0) := by
  sorry

/-- **Theorem 8a** (`thm:8a:not-poisson`). For `N(n) = (n + λ√n)/2 + o(√n)` the number of cycles with
exactly `d ≥ 1` diagonals does not have in the limit a Poisson distribution with a positive mean
value. -/
theorem theorem8a_not_poisson {d : ℕ} (hd : 1 ≤ d) {l : ℝ}
    (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2))) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ¬ ∀ j : ℕ, Tendsto (fun n => prob n (N n) fun G => diagonalCycles d G = j) atTop
      (𝓝 (ϱ ^ j * Real.exp (-ϱ) / j.factorial)) := by
  sorry

/-- **Section 8** (`s8:remark`), the first half of the remark that follows Theorem 8a. If `N ~ cn`
with `c > 1/2`, the probability that `Γ_{n,N(n)}` contains cycles with any prescribed number of
diagonals tends to `1`. -/
theorem tendsto_prob_diagonalCycles {c : ℝ} (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (d : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => 0 < diagonalCycles d G) atTop (𝓝 1) := by
  sorry

end Erdos1960
