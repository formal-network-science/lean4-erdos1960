module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # The number of connected graphs with as many edges as points

A. Rényi, *On connected graphs, I*, Publ. Math. Inst. Hung. Acad. Sci. 4 (1959) 385-387 (the
paper's [15]), and T. L. Austin, R. E. Fagen, W. F. Penney, J. Riordan, *The number of components in
random linear graphs*, Ann. Math. Statist. 30 (1959) 747-754 (its [10]): the number `Θ_k` of the
connected graphs with `k` labelled points and `k` edges, and its asymptotic value. -/

@[expose] public section

namespace External.Renyi1959Connected

open Filter Asymptotics Finset

/-- `Θ_k`: the number of connected graphs with `k` labelled points and `k` edges. -/
noncomputable def theta (k : ℕ) : ℕ :=
  {H : SimpleGraph (Fin k) | H.Connected ∧ H.edgeSet.ncard = k}.ncard

/-- **(3.10)** (`eq:3.10`), [10] and [15].
`Θ_k = ((k-1)! / 2) (1 + k + k²/2! + … + k^{k-3} / (k-3)!)`. -/
theorem theta_eq {k : ℕ} (hk : 3 ≤ k) :
    (theta k : ℝ) = 1 / 2 * (k - 1).factorial *
      ∑ j ∈ range (k - 2), (k : ℝ) ^ j / j.factorial := by
  sorry

/-- **(3.12)** (`eq:3.12`), [15]. `Θ_k ~ √(π/8) k^{k - 1/2}`. -/
theorem theta_isEquivalent :
    (fun k => (theta k : ℝ)) ~[atTop] fun k : ℕ => √(Real.pi / 8) * (k : ℝ) ^ (k - 1 / 2 : ℝ) := by
  sorry

end External.Renyi1959Connected
