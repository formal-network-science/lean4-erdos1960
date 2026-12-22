# General mathematics

Lemmas that say nothing about random graphs, in Mathlib's namespaces and named as Mathlib would name
them, so that they can be contributed to Mathlib. They import only Mathlib and one another.

| Module | Contents |
| --- | --- |
| [`BinomialMoments`](BinomialMoments.lean) | convergence of laws on `ℕ` from their generating functions and from their binomial moments |
| [`PoissonNormal`](PoissonNormal.lean) | the normal approximation of the Poisson distribution |
| [`RiemannSum`](RiemannSum.lean) | the limit of a sum whose terms depend on `k / s`, for `s → ∞`, as an integral |
| [`FallingFactorial`](FallingFactorial.lean) | the logarithm of a falling factorial, with bounds of its terms |
| [`LabelledForests`](LabelledForests.lean) | the number of the labelled forests with given roots |
| [`LabelledTrees`](LabelledTrees.lean) | Cayley's formula, and the trees with two points at a given distance |
| [`TreeFunction`](TreeFunction.lean) | the inverse of `x e^{-x}` as the sum of the series `∑ k^{k-1} y^k / k!` |
| [`UnicyclicGraphs`](UnicyclicGraphs.lean) | the number of the connected graphs with as many edges as points |
| [`BalancedGraphs`](BalancedGraphs.lean) | connected balanced graphs with any given numbers of points and of edges |
| [`GraphModel`](GraphModel.lean) | models of a graph (minors) and its subdivisions |
| [`Contraction`](Contraction.lean) | contraction of an edge; the number of edges that forces a complete graph with three or four points as a minor |
| [`OnePage`](OnePage.lean) | graphs that can be drawn on one side of a line without crossings |

A lemma that a second repository of the collection needs moves up the tree, to the lowest hub above
both ([lean4-netsci](https://github.com/formal-network-science/lean4-netsci),
`docs/CONVENTIONS.md`, Section 4).
