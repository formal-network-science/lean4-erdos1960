module

public import GraphEnumeration.Unicyclic.Asymptotic

/-! # The number of connected graphs with as many edges as points

A. Rényi, *On connected graphs, I*, Publ. Math. Inst. Hung. Acad. Sci. 4 (1959) 385-387 (the
paper's [15]), and T. L. Austin, R. E. Fagen, W. F. Penney, J. Riordan, *The number of components in
random linear graphs*, Ann. Math. Statist. 30 (1959) 747-754 (its [10]): the number `Θ_k` of the
connected graphs with `k` labelled points and `k` edges, and its asymptotic value. -/

@[expose] public section

namespace External.Renyi1959Connected

open Filter Asymptotics Finset Topology

/-- `Θ_k`: the number of connected graphs with `k` labelled points and `k` edges. -/
noncomputable def theta (k : ℕ) : ℕ :=
  {H : SimpleGraph (Fin k) | H.Connected ∧ H.edgeSet.ncard = k}.ncard

/-- **(3.10)** (`eq:3.10`), [10] and [15].
`Θ_k = ((k-1)! / 2) (1 + k + k²/2! + … + k^{k-3} / (k-3)!)`. The proof counts in two ways the pairs
of such a graph and an oriented edge `ab` of its only cycle: when the edge is removed, there remains
a tree in which `a` and `b` are joined by a path, and the trees with a path of given length between
two given points are counted by the labelled forests rooted at the points of the path. For `k < 3`
the sum is empty, and `Θ_k = 0`. -/
theorem theta_eq (k : ℕ) :
    (theta k : ℝ) = 1 / 2 * (k - 1).factorial *
      ∑ j ∈ range (k - 2), (k : ℝ) ^ j / j.factorial :=
  SimpleGraph.ncard_connected_fin_ncard_edgeSet_eq k

/-- **(3.12)** (`eq:3.12`), [15]. `Θ_k ~ √(π/8) k^{k - 1/2}`. In (3.10) the sum, multiplied by
`e^{-k}`, tends to `1/2` by the normal approximation of the Poisson distribution, and `(k-1)!` is
given by Stirling's formula. -/
theorem theta_isEquivalent :
    (fun k => (theta k : ℝ)) ~[atTop] fun k : ℕ => √(Real.pi / 8) * (k : ℝ) ^ (k - 1 / 2 : ℝ) :=
  SimpleGraph.ncard_connected_fin_ncard_edgeSet_eq_isEquivalent

end External.Renyi1959Connected
