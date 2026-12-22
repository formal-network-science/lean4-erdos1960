module

public import Erdos1960.Model.Prob

/-! # Section 10: Theorem 10

The degrees of the points of `Γ_{n,N}`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

variable {c : ℝ} {N : ℕ → ℕ}

/-- `D_{n,N}(P)`: the degree of the point `v` in `G`. -/
noncomputable def deg {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  (G.neighborSet v).ncard

/-- The least degree `min D_{n,N}(P_k)` of the points of `G`. -/
noncomputable def minDeg {V : Type*} (G : SimpleGraph V) : ℕ := ⨅ v, deg G v

/-- The greatest degree `max D_{n,N}(P_k)` of the points of `G`. -/
noncomputable def maxDeg {V : Type*} (G : SimpleGraph V) : ℕ := ⨆ v, deg G v

/-- **Section 10** (`thm:10:exact`). The probability that a given point is connected with exactly `r`
others. -/
theorem prob_deg_eq {n N r : ℕ} (h : N ≤ n.choose 2) (hr : r ≤ N) (v : Fin n) :
    prob n N (fun G => deg G v = r) =
      (n - 1).choose r * (((n - 1).choose 2).choose (N - r) : ℝ) / (n.choose 2).choose N := by
  sorry

/-- **Theorem 10** (`thm:10:poisson`), (10.3). For `N(n) ~ cn` with `c > 0`, the degree of any given
point has in the limit the Poisson distribution with mean value `2c`. -/
theorem theorem10_poisson (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (j : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : Fin n, |prob n (N n) (fun G => deg G v = j) -
      (2 * c) ^ j * Real.exp (-(2 * c)) / j.factorial| < ε := by
  sorry

/-- **Section 10** (`s10:degree-count`). For `N(n) ~ cn` the number of points having the degree `r` is
approximately `n (2c)^r e^{-2c} / r!`. -/
theorem degree_count_law_of_large_numbers (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (r : ℕ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => |({v | deg G v = r}.ncard : ℝ) / n -
      (2 * c) ^ r * Real.exp (-(2 * c)) / r.factorial| < η) atTop (𝓝 1) := by
  sorry

/-- **Section 10** (`thm:10:tail`). If `N(n) / (n log n)` tends to infinity, the probability that the
degree of a point is outside the interval between `(2N(n)/n)(1 - ε)` and `(2N(n)/n)(1 + ε)` is
`o(1/n)`, for any `ε > 0`. -/
theorem prob_deg_outside (hN : Admissible N)
    (h : Tendsto (fun n : ℕ => N n / (n * Real.log n)) atTop atTop) {ε : ℝ} (hε : 0 < ε) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ v : Fin n, prob n (N n) (fun G =>
      ¬ (2 * N n / n * (1 - ε) ≤ (deg G v : ℝ) ∧ (deg G v : ℝ) ≤ 2 * N n / n * (1 + ε))) ≤
        η / n := by
  sorry

/-- **Theorem 10** (`thm:10`), (10.2). If `N(n) / (n log n)` tends to infinity, then for any `ε > 0`
the quotient of the greatest and of the least degree of the points of `Γ_{n,N(n)}` differs from `1` by
less than `ε`, with probability tending to `1`. -/
theorem theorem10 (hN : Admissible N)
    (h : Tendsto (fun n : ℕ => N n / (n * Real.log n)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => prob n (N n) fun G => 0 < minDeg G ∧
      |(maxDeg G : ℝ) / minDeg G - 1| < ε) atTop (𝓝 1) := by
  sorry

end Erdos1960
