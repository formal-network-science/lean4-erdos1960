module

public import Erdos1960.Section7.Theorem7a
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Section 7: the greatest tree when `N ~ n/2`

The greatest isolated tree has a number of points of the order of magnitude `n^{2/3}`. The number of
isolated trees of order at least `μ n^{2/3}` has a limit distribution, given by its binomial
moments. It is not a Poisson distribution, because the presence of one tree of this size changes the
probability of another one. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics MeasureTheory

variable {N : ℕ → ℕ}

/-- **(7.13)** (`eq:7.13`). `M(τ_k) ~ (n k^{k-2} e^{-k} / k!) e^{-k³/6n²}` for `N ~ n/2` and
`k = o(n^{3/4})`. With `ε = 2N/n - 1`, it is assumed that `ε² k` and `ε k² / n` tend to `0`. -/
theorem equation7_13 {k : ℕ → ℕ} (hN : Admissible N) (hk1 : ∀ᶠ n in atTop, 1 ≤ k n)
    (hk : (fun n => (k n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ))
    (h₁ : Tendsto (fun n => (2 * N n / n - 1 : ℝ) ^ 2 * k n) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => (2 * N n / n - 1 : ℝ) * (k n : ℝ) ^ 2 / n) atTop (𝓝 0)) :
    (fun n => mean n (N n) fun G => (treeCount (k n) G : ℝ)) ~[atTop] fun n =>
      n * (k n : ℝ) ^ (k n - 2) * Real.exp (-(k n : ℝ)) / (k n).factorial *
        Real.exp (-(k n : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2)) := by
  sorry

/-- **(7.14)** (`eq:7.14`). -/
theorem equation7_14 (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    (fun n => prob n (N n) fun G => (n : ℝ) ^ (2 / 3 : ℝ) * ω n ≤ greatestTree G) =O[atTop]
      fun n => 1 / √(ω n) := by
  sorry

/-- **Theorem 7c** (`thm:7c:upper`), (7.11). If `N ~ n/2`, and `Δ_{n,N}` denotes the number of points
of the greatest isolated tree, then for any sequence `ω_n` tending to infinity the probability of
`Δ_{n,N} ≥ n^{2/3} ω_n` tends to `0`. -/
theorem theorem7c_upper (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => (n : ℝ) ^ (2 / 3 : ℝ) * ω n ≤ greatestTree G) atTop
      (𝓝 0) := by
  sorry

/-- **Section 7** (`thm:7c:moments`). The mean value and the variance of the number of isolated trees
of order at least `n^{2/3} / ω_n`, for `ω_n ≤ n^{2/3}`. -/
theorem mean_variance_treeCountFrom
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) (hω' : ∀ᶠ n in atTop, ω n ≤ (n : ℝ) ^ (2 / 3 : ℝ)) :
    (∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, A * ω n ^ (3 / 2 : ℝ) ≤
        mean n (N n) fun G => (treeCountFrom ⌈(n : ℝ) ^ (2 / 3 : ℝ) / ω n⌉₊ G : ℝ)) ∧
      (fun n => variance n (N n) fun G =>
        (treeCountFrom ⌈(n : ℝ) ^ (2 / 3 : ℝ) / ω n⌉₊ G : ℝ)) =O[atTop]
          fun n => ω n ^ (3 / 2 : ℝ) := by
  sorry

/-- **Theorem 7c** (`thm:7c:lower`), (7.12). If `N = n/2 + O(n^{2/3})`, then for any sequence `ω_n`
tending to infinity the probability of `Δ_{n,N} ≥ n^{2/3} / ω_n` tends to `1`. -/
theorem theorem7c_lower
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => (n : ℝ) ^ (2 / 3 : ℝ) / ω n ≤ greatestTree G) atTop
      (𝓝 1) := by
  sorry

/-- The limit of the `r`-th binomial moment of the number of isolated trees of order at least
`μ n^{2/3}`: `(1/r!) ∫ ∏ (x_i^{-5/2} / √(2π)) exp(-(x_1 + … + x_r)³ / 6)`, over `x_i ≥ μ`. -/
noncomputable def criticalMoment (r : ℕ) (μ : ℝ) : ℝ :=
  1 / r.factorial * ∫ y in Set.univ.pi fun _ : Fin r => Set.Ici μ,
    (∏ i, y i ^ (-(5 / 2) : ℝ) / √(2 * Real.pi)) * Real.exp (-(∑ i, y i) ^ 3 / 6)

/-- The limit distribution of the number of isolated trees of order at least `μ n^{2/3}`. -/
noncomputable def criticalLaw (μ : ℝ) (j : ℕ) : ℝ :=
  ∑' i : ℕ, (-1 : ℝ) ^ i * ((i + j).choose j : ℝ) * criticalMoment (i + j) μ

/-- **(7.16)** (`eq:7.16`). The limit of the mean value of the number of isolated trees of order at
least `μ n^{2/3}` is `(1 / 3√(12π)) ∫ e^{-x} x^{-3/2} dx`, over `x ≥ μ³/6`. -/
theorem criticalMoment_one {μ : ℝ} (hμ : 0 < μ) :
    criticalMoment 1 μ = 1 / (3 * √(12 * Real.pi)) *
      ∫ y in Set.Ici (μ ^ 3 / 6), Real.exp (-y) / y ^ (3 / 2 : ℝ) := by
  sorry

/-- **Theorem 7d** (`thm:7d`). Let `τ(μ)` denote the number of isolated trees of order at least
`μ n^{2/3}` contained in `Γ_{n,N(n)}`, where `μ > 0` and `N(n) = n/2 + o(n^{2/3})`. The distribution
of `τ(μ)` tends to the law with the binomial moments
`(1/r!) ∫ ∏ (x_i^{-5/2} / √(2π)) exp(-(x_1 + … + x_r)³ / 6)`. -/
theorem theorem7d {μ : ℝ} (hμ : 0 < μ)
    (hN : (fun n => (N n : ℝ) - n / 2) =o[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => treeCountFrom ⌈μ * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ G = j) atTop
      (𝓝 (criticalLaw μ j)) := by
  sorry

/-- **Theorem 7d** (`thm:7d:moments`). The binomial moments of `τ(μ)`. -/
theorem tendsto_mean_choose_treeCountFrom {μ : ℝ} (hμ : 0 < μ)
    (hN : (fun n => (N n : ℝ) - n / 2) =o[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) (r : ℕ) :
    Tendsto (fun n => mean n (N n) fun G =>
      ((treeCountFrom ⌈μ * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ G).choose r : ℝ)) atTop
      (𝓝 (criticalMoment r μ)) := by
  sorry

/-- **Theorem 7d** (`thm:7d:not-poisson`). The limit distribution of `τ(μ)` is not a Poisson
distribution. -/
theorem criticalLaw_not_poisson {μ : ℝ} (hμ : 0 < μ) :
    ¬ ∃ a : ℝ, ∀ j : ℕ, criticalLaw μ j = a ^ j * Real.exp (-a) / j.factorial := by
  sorry

end Erdos1960
