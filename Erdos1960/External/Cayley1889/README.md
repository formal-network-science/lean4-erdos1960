# Cayley 1889

A. Cayley, *A theorem on trees*, Quarterly Journal of Pure and Applied Mathematics 23 (1889), 376-378;
the paper cites it from Cayley's *Collected papers* ([1]).

- **Statement**, [`Trees.lean`](Trees.lean), `External.Cayley1889.card_trees`: there are `k^{k-2}` trees
  on `k ≥ 1` labelled points.
- **Use in the paper**: (2.16), and with it the mean numbers of trees in the sections that follow.
- **Argument**, not taken from the source: F. Göbel's count of the labelled forests with given roots
  (1963), as J. W. Moon presents it (*Counting labelled trees*, 1970, Theorem 3.3), by induction: the
  neighbours of the roots are the roots of the forest that is left when the roots are removed. A tree is
  such a forest with one root. The proof is `SimpleGraph.ncard_isTree` of the package
  [GraphEnumeration](https://github.com/vltanh/lean4-graph-enumeration).
