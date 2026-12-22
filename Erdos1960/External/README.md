# The results the paper cites

One directory per source, with declarations in the namespace `External.<Source>` and a `README.md` that
gives the source, the statement, its use in the paper and the argument that proves it. The modules
import Mathlib, [`Erdos1960/Basic/`](../Basic) and the package
[GraphEnumeration](https://github.com/vltanh/lean4-graph-enumeration), never the paper's library.

| Source | Result | Use in the paper |
| --- | --- | --- |
| [`Cayley1889`](Cayley1889) | there are `k^{k-2}` trees on `k` labelled points | Section 2, and every mean number of trees |
| [`Renyi1959Trees`](Renyi1959Trees) | the series `∑ k^{k-2} y^k / k!`, (6.6) | Section 6 |
| [`Renyi1959Connected`](Renyi1959Connected) | the number of connected graphs with `k` points and `k` edges, (3.10) and (3.12) | Sections 3, 5 |
| [`KovariSosTuran1954`](KovariSosTuran1954) | the number of edges that forces a saturated even subgraph | Section 1 |
| [`Jordan1939`](Jordan1939) | the Stirling numbers of the second kind, (2.24) to (2.28) | Section 2 |
| [`Berge1958`](Berge1958) | the greatest number of independent cycles of a graph | Section 6 |
| [`Dirac`](Dirac) | the number of edges that forces a topological complete graph of order `4` | Section 10 |
