module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Cayley's formula

A. Cayley, *A theorem on trees*, Quarterly Journal of Pure and Applied Mathematics 23 (1889)
376-378 (the paper's [1] is his *Collected papers*): `k` labelled points can be joined to a tree in
`k^{k-2}` ways. -/

@[expose] public section

namespace External.Cayley1889

/-- **[1]** (`Cayley`). The number of different trees which can be formed from `k` labelled points
is `k^{k-2}`. -/
theorem card_trees {k : ℕ} (hk : 1 ≤ k) :
    {T : SimpleGraph (Fin k) | T.IsTree}.ncard = k ^ (k - 2) := by
  sorry

end External.Cayley1889
