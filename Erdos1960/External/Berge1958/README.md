# Berge 1958

C. Berge, *Théorie des graphes et ses applications*, Dunod, Paris, 1958 (the paper's [4]).

- **Statement**, [`Cyclomatic.lean`](Cyclomatic.lean), `External.Berge1958.cyclomaticNumber`: for a graph
  with `n` points, `N` edges and `ζ` components, `N - n + ζ` is the greatest number of independent cycles.
- **Use in the paper**: a footnote of Section 6, where the number of components is compared with the
  number of cycles.
- **Argument**, not taken from the source: the edges are added one after another. A new edge either connects two components or
  closes a cycle that is independent of the cycles without it
  ([`AddEdge.lean`](AddEdge.lean)).
