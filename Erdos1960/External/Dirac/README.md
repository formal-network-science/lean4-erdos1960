# Dirac

A result of G. Dirac that the paper quotes as unpublished (p. 60). It appeared in G. A. Dirac, *In
abstrakten Graphen vorhandene vollständige 4-Graphen und ihre Unterteilungen*, Mathematische Nachrichten
22 (1960), 61-85.

- **Statement**, [`TopologicalK4.lean`](TopologicalK4.lean),
  `External.Dirac.containsTopologicalComplete_four`: a graph with `n ≥ 2` points and at least `2n - 2`
  edges contains a topological complete graph of order `4`.
- **Use in the paper**: Section 10, the compulsory number of edges for this property.
- **Argument**, not taken from the source: by induction, an edge whose ends have at most one common neighbour is
  contracted; when there is none, the neighbours of a point contain three connected groups that are
  joined in pairs. With the point itself this gives four connected groups of points, joined in pairs, and in them a subdivision of the complete graph
  ([`Contraction.lean`](../../Basic/Contraction.lean),
  [`GraphModel.lean`](../../Basic/GraphModel.lean)).
