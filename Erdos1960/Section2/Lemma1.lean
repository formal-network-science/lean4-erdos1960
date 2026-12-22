module

public import Erdos1960.Model.Prob
public import Mathlib.Probability.Moments.Basic

/-! # Section 2: Lemma 1

Convergence to the Poisson law from the convergence of the binomial moments. The lemma of the paper
assumes that the moments converge uniformly in their order; the convergence for each order is
enough, and this is the form that the numbers of subgraphs with common points need. -/

@[expose] public section

namespace Erdos1960

open Filter Topology MeasureTheory Finset

/-- **(2.6), (2.7) to (2.11)** (`lem:1:core`). A sequence of laws on the integers, each with finite
support, whose binomial moments converge to those of the Poisson law, converges to the Poisson
law. -/
theorem tendsto_poisson_of_binomialMoments {p : ℕ → ℕ → ℝ} (hp : ∀ n j, 0 ≤ p n j)
    (hfin : ∀ n, (Function.support (p n)).Finite) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ r, Tendsto (fun n => ∑ᶠ j, (j.choose r : ℝ) * p n j) atTop (𝓝 (a ^ r / r.factorial)))
    (j : ℕ) : Tendsto (fun n => p n j) atTop (𝓝 (a ^ j * Real.exp (-a) / j.factorial)) := by
  sorry

/-- **Lemma 1** (`lem:1`). Let `ε_{n1}, …, ε_{n l_n}` be random variables on a probability space
that take on only the values `1` and `0`. If the sums of the mean values of the products of `r` of
them tend to `λ^r / r!`, uniformly in `r = 1, 2, …`, then the distribution of their sum tends to the
Poisson distribution with mean value `λ`. -/
theorem lemma1 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] {l : ℕ → ℕ} (ε : ∀ n, Fin (l n) → Ω n → ℝ)
    (hmeas : ∀ n i, Measurable (ε n i)) (hε : ∀ n i ω, ε n i ω = 1 ∨ ε n i ω = 0) {a : ℝ}
    (ha : 0 < a)
    (h : TendstoUniformlyOn (fun n r => ∑ t ∈ (univ : Finset (Fin (l n))).powersetCard r,
      ∫ ω, ∏ i ∈ t, ε n i ω ∂P n) (fun r : ℕ => a ^ r / r.factorial) atTop (Set.Ici 1)) (j : ℕ) :
    Tendsto (fun n => (P n).real {ω | ∑ i, ε n i ω = j}) atTop
      (𝓝 (a ^ j * Real.exp (-a) / j.factorial)) := by
  sorry

/-- **Lemma 1** (`lem:1:graphs`), for a number that depends on the random graph `Γ_{n,N(n)}`, with
the convergence of the binomial moments for each order. -/
theorem tendsto_prob_poisson {N : ℕ → ℕ} (hN : Admissible N) (X : ∀ n, SimpleGraph (Fin n) → ℕ)
    {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ r, 1 ≤ r → Tendsto (fun n => mean n (N n) fun G => ((X n G).choose r : ℝ)) atTop
      (𝓝 (a ^ r / r.factorial))) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => X n G = j) atTop
      (𝓝 (a ^ j * Real.exp (-a) / j.factorial)) := by
  sorry

end Erdos1960
