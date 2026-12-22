module

public import Erdos1960.External.Berge1958.Cyclomatic
public import Erdos1960.External.Renyi1959Trees.Series
public import Erdos1960.Section5.Theorem5a
public import Mathlib.Analysis.Convex.Function

/-! # Section 6: the number of components

The mean number of components of `Γ_{n,N}`: `n - N + O(1)` for `N ~ cn` with `c < 1/2`,
`n - N + O(log n)` for `N ≤ n/2 + O(n^{2/3})`, and asymptotically `(n / 2c) (x(c) - x(c)²/2)` for
`c > 1/2`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

variable {c : ℝ} {N : ℕ → ℕ}

/-- **Section 6** (`eq:6.14:lower`). `ζ_{n,N} ≥ n - N`. -/
theorem le_components_add {n N : ℕ} {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N) :
    n ≤ components G + N := by
  sorry

/-- **Section 6** (`eq:6.5:edge`). A new edge either connects two components, and then lowers their
number by `1`, or it does not change this number and makes at least one new cycle. -/
theorem components_sup_edge {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} (huv : u ≠ v)
    (h : ¬ G.Adj u v) :
    (¬ G.Reachable u v ∧ components (G ⊔ SimpleGraph.edge u v) + 1 = components G) ∨
      (G.Reachable u v ∧ components (G ⊔ SimpleGraph.edge u v) = components G ∧
        allCycles G < allCycles (G ⊔ SimpleGraph.edge u v)) := by
  sorry

/-- **(6.5)** (`eq:6.5`). `ζ_{n,N} - (n - N) ≤ H_{n,N}`. -/
theorem equation6_5 {n N : ℕ} {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N) :
    components G + N ≤ n + allCycles G := by
  sorry

/-- **Section 6** (`fn:2:number`), the footnote. `N - n + ζ_{n,N}` is the cyclomatic number
`ϰ*_{n,N}` of the random graph, the maximal number of independent cycles. -/
theorem cyclomaticNumber_graphs {n N : ℕ} {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N) :
    IsGreatest {m | ∃ S : Finset (Fin n × Fin n → ℝ), #S = m ∧
      (∀ w ∈ S, ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧
        w = External.Berge1958.cycleVector p) ∧
      LinearIndependent ℝ (fun w : S => (w : Fin n × Fin n → ℝ))}
      (N + components G - n) := by
  sorry

/-- **Theorem 6** (`thm:6`), (6.1). For `N / n` below a number less than `1/2`, the mean number of
components is `n - N + O(1)`, with a bound that depends only on this number. -/
theorem theorem6 {b : ℝ} (hb : b < 1 / 2) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    (N : ℝ) / n ≤ b →
      |mean n N (fun G => (components G : ℝ)) - ((n : ℝ) - N)| ≤ C := by
  sorry

/-- **Theorem 6** (`thm:6:critical`), (6.2). For `N ≤ n/2 + O(n^{2/3})` the mean number of
components is `n - N + O(log n)`. The paper assumes only `N ~ n/2`. -/
theorem theorem6_critical {a : ℝ}
    (hN : ∀ᶠ n in atTop, (N n : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ)) :
    (fun n => mean n (N n) (fun G => (components G : ℝ)) - ((n : ℝ) - N n)) =O[atTop]
      fun n : ℕ => Real.log n := by
  sorry

/-- **(6.8)** (`eq:6.8`). For `N / n` below a number less than `1/2`, the mean number of components
that are trees is `n - N + O(1)` as well. -/
theorem equation6_8 {b : ℝ} (hb : b < 1 / 2) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    (N : ℝ) / n ≤ b →
      |∑ k ∈ Icc 1 n, mean n N (fun G => (treeCount k G : ℝ)) - ((n : ℝ) - N)| ≤ C := by
  sorry

/-- **(6.9)** (`eq:6.9`). The number of components of order greater than `A` is at most `n / A`. -/
theorem equation6_9 {n : ℕ} (G : SimpleGraph (Fin n)) {A : ℝ} (hA : 0 < A) :
    ({C : G.ConnectedComponent | A < C.supp.ncard}.ncard : ℝ) ≤ n / A := by
  sorry

/-- **(6.9)** (`eq:6.9:mean`). The mean number of components differs from the mean number of
components of order at most `A` by `O(n / A)`. -/
theorem equation6_9_mean (n N : ℕ) {A : ℝ} (hA : 0 < A) :
    |mean n N (fun G => (components G : ℝ)) - mean n N (fun G =>
      ({C : G.ConnectedComponent | C.supp.ncard ≤ A}.ncard : ℝ))| ≤ n / A := by
  sorry

/-- **Section 6** (`eq:6.10:bounded`). The mean number of components of a fixed order `k` which
contain at least `k` edges is bounded when `N = O(n)`. -/
theorem mean_components_edges_ge {k : ℕ} (hk : 1 ≤ k)
    (hO : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)) :
    (fun n => mean n (N n) fun G =>
      (({C : G.ConnectedComponent | C.supp.ncard = k ∧ k ≤ edgesOf C}.ncard : ℕ) : ℝ)) =O[atTop]
      fun n => ((N n : ℝ) / n) ^ k := by
  sorry

/-- **(6.10)** (`eq:6.10`). `M(ζ_{n,N}) ~ ∑ M(τ_k)` when `N ~ cn`. -/
theorem equation6_10 (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (fun n => mean n (N n) fun G => (components G : ℝ)) ~[atTop] fun n =>
      ∑ k ∈ Icc 1 n, mean n (N n) fun G => (treeCount k G : ℝ) := by
  sorry

/-- **(6.11)** (`eq:6.11`). -/
theorem equation6_11 (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (fun n => mean n (N n) fun G => (components G : ℝ)) ~[atTop] fun n =>
      (n : ℝ) ^ 2 / (2 * N n) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (k + 1 - 2) / (k + 1).factorial *
        (2 * N n / n * Real.exp (-(2 * N n / n))) ^ (k + 1) := by
  sorry

/-- **Theorem 6** (`thm:6:supercritical`), (6.3). If `N(n) ~ cn` with `c > 1/2`, then
`M(ζ_{n,N(n)}) / n` tends to `(1 / 2c) (x(c) - x(c)² / 2)`. -/
theorem theorem6_supercritical (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) fun G => (components G : ℝ)) / n) atTop
      (𝓝 (1 / (2 * c) * (x c - x c ^ 2 / 2))) := by
  sorry

/-- **(6.13)** (`eq:6.13`). The function `z(c)`. -/
noncomputable def z (c : ℝ) : ℝ :=
  if c ≤ 1 / 2 then 1 - c else 1 / (2 * c) * (x c - x c ^ 2 / 2)

/-- **(6.13)** (`eq:6.13:limit`). `M(ζ_{n,N(n)}) / n` tends to `z(c)` when `N(n) / n` tends to
`c ≥ 0`. -/
theorem equation6_13 (hc : 0 ≤ c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) fun G => (components G : ℝ)) / n) atTop (𝓝 (z c)) := by
  sorry

/-- **Section 6** (`eq:6.13:slowly`). From `c = 1/2` onward `z(c)` decreases more and more slowly.
-/
theorem z_strictAntiOn_strictConvexOn :
    StrictAntiOn z (Set.Ici 0) ∧ StrictConvexOn ℝ (Set.Ici (1 / 2)) z := by
  sorry

/-- **(6.14)** (`eq:6.14`). If `N(n) ~ cn` with `0 < c < 1/2`, then the number of components differs
from `n - N(n)` by less than `ω_n`, with probability tending to `1`, for any `ω_n` tending
arbitrarily slowly to infinity. -/
theorem equation6_14 (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => |(components G : ℝ) - n + N n| < ω n) atTop (𝓝 1) := by
  sorry

/-- **(6.15)** (`eq:6.15`). If `N(n) ~ cn` with `c ≥ 1/2`, then for any `ε > 0` the quotient
`ζ_{n,N(n)} / n` differs from `(1 / 2c) (x(c) - x(c)² / 2)` by less than `ε`, with probability
tending to `1`. -/
theorem equation6_15 (hc : 1 / 2 ≤ c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => prob n (N n) fun G =>
      |(components G : ℝ) / n - 1 / (2 * c) * (x c - x c ^ 2 / 2)| < ε) atTop (𝓝 1) := by
  sorry

end Erdos1960
