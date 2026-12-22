module

public import GraphEnumeration.Tree.Cayley

/-! # Cayley's formula

A. Cayley, *A theorem on trees*, Quarterly Journal of Pure and Applied Mathematics 23 (1889)
376-378 (the paper's [1] is his *Collected papers*): `k` labelled points can be joined to a tree in
`k^{k-2}` ways. -/

@[expose] public section

namespace External.Cayley1889

/-- **[1]** (`Cayley`). The number of different trees which can be formed from `k` labelled points
is `k^{k-2}`. The proof counts the labelled forests with given roots by F. Göbel's induction: the
neighbours of the roots are the roots of the forest that is left when the roots are removed. A tree
is such a forest with one root. -/
theorem card_trees {k : ℕ} (hk : 1 ≤ k) :
    {T : SimpleGraph (Fin k) | T.IsTree}.ncard = k ^ (k - 2) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  simpa using SimpleGraph.ncard_isTree (V := Fin k)

end External.Cayley1889
