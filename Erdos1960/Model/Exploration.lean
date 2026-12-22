module

public import Erdos1960.Model.Prob
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The components of a random graph with at most `n/2 + O(n^{2/3})` edges

The points of the component of a given point are found one after another. In the random graph where
each pair of points is an edge independently with the probability `p`, the number of new points
found at each step has a binomial distribution, which bounds the size of the components and the
length of the cycles; the bounds pass to `Γ_{n,N}` because the properties are monotone. -/

@[expose] public section

namespace Erdos1960

open Filter Topology

/-- A property preserved by new edges becomes more probable when `N` grows. -/
theorem prob_mono_edges {n N N' : ℕ} (h : N ≤ N') (h' : N' ≤ n.choose 2)
    {A : SimpleGraph (Fin n) → Prop} (hA : ∀ G H : SimpleGraph (Fin n), G ≤ H → A G → A H) :
    prob n N A ≤ prob n N' A := by
  sorry

/-- A number that new edges do not lower has a mean value that grows with `N`. -/
theorem mean_mono_edges {n N N' : ℕ} (h : N ≤ N') (h' : N' ≤ n.choose 2)
    {X : SimpleGraph (Fin n) → ℝ} (hX : ∀ G H : SimpleGraph (Fin n), G ≤ H → X G ≤ X H) :
    mean n N X ≤ mean n N' X := by
  sorry

/-- For `N ≤ n/2 + O(n^{2/3})` the mean number of points in components of size at least `x` is
`O(n / √x + n^{2/3})`. -/
theorem mean_points_large_le (a : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) → ∀ x : ℝ, 1 ≤ x →
      mean n N (fun G => ({v : Fin n | x ≤ (G.connectedComponentMk v).supp.ncard}.ncard : ℝ)) ≤
        C * (n / √x + (n : ℝ) ^ (2 / 3 : ℝ)) := by
  sorry

/-- For `N ≤ n/2 + O(n^{2/3})` the mean value of the sum of the squares of the sizes of the
components, `∑_v |C(v)|`, is `O(n^{4/3})`. -/
theorem mean_sum_componentSize_le (a : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) →
      mean n N (fun G => ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ)) ≤
        C * (n : ℝ) ^ (4 / 3 : ℝ) := by
  sorry

/-- For `N / n` below a number less than `1/2` the mean value of `∑_v |C(v)|` is `O(n)`. -/
theorem mean_sum_componentSize_le_subcritical {b : ℝ} (hb : b < 1 / 2) : ∃ C : ℝ, 0 < C ∧
    ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 → (N : ℝ) ≤ b * n →
      mean n N (fun G => ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ)) ≤ C * n := by
  sorry

/-- For `N ≤ n/2 + O(n^{2/3})` no component is larger than `ω_n n^{2/3}`, with probability tending
to `1`, if `ω_n` tends arbitrarily slowly to infinity. -/
theorem tendsto_prob_component_large {a : ℝ} {N : ℕ → ℕ} (hN : Admissible N)
    (h : ∀ᶠ n in atTop, (N n : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => ∃ C : G.ConnectedComponent,
      ω n * (n : ℝ) ^ (2 / 3 : ℝ) < C.supp.ncard) atTop (𝓝 0) := by
  sorry

/-- For `N ≤ n/2 + O(n^{2/3})`, the probability that some cycle of order `k ≥ K` is contained in a
component of size at most `L` is small when `K²` is of larger order than `L`: such a cycle belongs
in general to a component of size of the order of magnitude `k²`. -/
theorem prob_longCycle_small_component_le (a : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n N K L : ℕ, 0 < n →
    N ≤ n.choose 2 → (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) → 3 ≤ K →
      (n : ℝ) ^ (2 / 3 : ℝ) ≤ L → C * ((L : ℝ) ^ 2 / n) ≤ K →
        prob n N (fun G => ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧ K ≤ p.length ∧
          (G.connectedComponentMk v).supp.ncard ≤ L) ≤ C * (L / (K : ℝ) ^ 2) := by
  sorry

end Erdos1960
