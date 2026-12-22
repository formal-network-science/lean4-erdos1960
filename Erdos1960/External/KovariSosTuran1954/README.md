# Kővári, Sós, Turán 1954

T. Kővári, V. T. Sós, P. Turán, *On a problem of K. Zarankiewicz*, Colloquium Mathematicum 3 (1954), 50-57
(the paper's [13]).

- **Statement**, [`Bound.lean`](Bound.lean), `External.KovariSosTuran1954.extremalNumber_le`: a graph with
  `n` points that contains no saturated even graph of type `(a, a)` has at most `C n^{2 - 1/a}` edges,
  where `C` depends on `a` alone.
- **Use in the paper**: Section 1, the number of edges that forces a saturated even subgraph, compared
  with the threshold function of Corollary 5.
- **Argument**, the usual one for this bound, not compared with the source: the stars with `a` rays are
  counted by their centres and by their ends, and the first count is bounded below by convexity.
