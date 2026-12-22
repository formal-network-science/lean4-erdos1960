# Cayley 1889

A. Cayley, *A theorem on trees*, Quarterly Journal of Pure and Applied Mathematics 23 (1889), 376-378;
the paper cites it from Cayley's *Collected papers* ([1]).

- **Statement**, [`Trees.lean`](Trees.lean), `External.Cayley1889.card_trees`: there are `k^{k-2}` trees
  on `k ≥ 1` labelled points.
- **Use in the paper**: the number of trees in the mean values of Sections 2, 4, 6, 7 and 9, and in
  Section 1.
- **Argument**, not taken from the source: the labelled forests with given roots are counted by induction: the
  neighbours of the roots are the roots of the forest that is left when the roots are removed
  (`SimpleGraph.ncard_isRootedForest_mul`, in [`LabelledForests.lean`](../../Basic/LabelledForests.lean)).
  A tree is such a forest with one root.
