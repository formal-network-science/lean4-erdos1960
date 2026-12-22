# Rényi 1959, connected graphs

A. Rényi, *On connected graphs, I*, Publ. Math. Inst. Hung. Acad. Sci. 4 (1959), 385-387 (the paper's
[15]), and T. L. Austin, R. E. Fagen, W. F. Penney, J. Riordan, *The number of components in random linear
graphs*, Ann. Math. Statist. 30 (1959), 747-754 ([10]).

[`Unicyclic.lean`](Unicyclic.lean) states, for the number `Θ_k` of connected graphs with `k` labelled
points and `k` edges (`External.Renyi1959Connected.theta`):

- `theta_eq`, the exact value (3.10) of the paper (for `k < 3` both sides are `0`);
- `theta_isEquivalent`, the asymptotic value (3.12), `Θ_k ~ √(π/8) k^{k - 1/2}`.

**Use in the paper**: the number of components with one cycle, in Sections 3 and 5.

**Argument**, not taken from the sources: the pairs of such a graph and an oriented edge of its cycle are counted in two ways. When
the edge is removed there remains a tree with two points at a given distance, and these trees are
counted by the labelled forests with given roots. The asymptotic value follows by the normal
approximation of the Poisson distribution and Stirling's formula. The proofs are
`SimpleGraph.ncard_connected_fin_ncard_edgeSet_eq` and
`SimpleGraph.ncard_connected_fin_ncard_edgeSet_eq_isEquivalent` of the package
[GraphEnumeration](https://github.com/vltanh/lean4-graph-enumeration).
