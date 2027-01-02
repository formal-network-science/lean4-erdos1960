# Erdős and Rényi 1960, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-erdos1960/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-erdos1960/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Paul Erdős and Alfréd Rényi (1960), "On the evolution of random graphs",
Publications of the Mathematical Institute of the Hungarian Academy of Sciences 5, 17-61,
<https://static.renyi.hu/~p_erdos/1960-10.pdf>. It belongs to the hub
[lean4-netsci-random-graphs](https://github.com/formal-network-science/lean4-netsci-random-graphs)
(Random graphs), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

The paper follows a graph on `n` labelled points to which edges are added at random one after another.
It asks what the graph `Γ_{n,N}` with `N = N(n)` edges looks like for large `n`: when given subgraphs
appear, how the points are distributed among trees, components with one cycle and larger ones, and how,
when `N` passes `n/2`, a single giant component arises.

Every mathematical claim of the paper is stated and proved, and so are the results from the literature
that its proofs use. Several statements are false as printed; each is proved in its closest correct form, and
the report says how it differs. The open problems of the paper are not
formalized ([`REPORT.md`](docs/Erdos1960/REPORT.md), Section 9).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Introduction: the model, the evolution, the limit law of connectedness (6) | proved |
| Section 1: thresholds of balanced subgraphs, Theorem 1 and Corollaries 1 to 5 | proved; (1.3) and the compulsory numbers of edges corrected (E2 to E5) |
| Section 2: isolated trees, Lemma 1, Theorems 2a, 2b, 2c | proved; Theorem 2a for trees of order at least `3` (E6), Theorem 2b with the true variance (E8) |
| Section 3: cycles and components with one cycle, Theorems 3a, 3b, 3c | proved; (3.14) corrected (E9) |
| Section 4: the points in isolated trees, Theorems 4a to 4e | proved |
| Section 5: the number of cycles, Theorems 5a to 5e | proved; (5.5) and (5.10) with other constants (E11, E12) |
| Section 6: the number of components, Theorem 6 | proved; the range of (6.2) corrected (E10) |
| Section 7: the greatest tree, Theorems 7a to 7d | proved; `α` taken at `N(n)/n` (E13), the limit law of Theorem 7d corrected (E16) |
| Section 8: cycles with diagonals, planarity, Theorems 8a, 8b | proved; Theorem 8a and the remark after it corrected (E17), and the range of nonplanarity (E18) |
| Section 9: the giant component, Theorems 9a, 9b, 9c | proved |
| Section 10: the degrees, Theorem 10; chromatic number, independent points, topological complete graphs | proved |

## Main results

All of these theorems are in the Challenge,
[`palomar/Erdos1960/Challenge.lean`](palomar/Erdos1960/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 | [`theorem1`](palomar/Erdos1960/Challenge.lean#L341) | a balanced connected graph with `k` points and `l` edges appears at `N` of the order `n^{2-k/l}` |
| Theorem 2a | [`theorem2a`](palomar/Erdos1960/Challenge.lean#L393) | at `N ~ ϱ n^{(k-2)/(k-1)}`, `k ≥ 3`, the number of isolated trees of order `k` is Poisson in the limit |
| Theorem 2b | [`theorem2b`](palomar/Erdos1960/Challenge.lean#L404) | between their appearance and their disappearance, the number of isolated trees of order `k` is asymptotically normal, with the variance `s_k² M` |
| Theorem 2c, (6) | [`theorem2c`](palomar/Erdos1960/Challenge.lean#L433), [`equation6`](palomar/Erdos1960/Challenge.lean#L441) | the last isolated trees of order `k` are Poisson; the graph with `(n log n)/2 + yn` edges is connected with probability tending to `e^{-e^{-2y}}` |
| Theorems 3a to 3c | [`theorem3a`](palomar/Erdos1960/Challenge.lean#L452), [`theorem3b`](palomar/Erdos1960/Challenge.lean#L461), [`theorem3c`](palomar/Erdos1960/Challenge.lean#L472) | for `N ~ cn`, the numbers of cycles of order `k`, of isolated ones, and of components with `k` points and `k` edges are Poisson in the limit |
| Theorems 4b to 4d | [`theorem4b`](palomar/Erdos1960/Challenge.lean#L497), [`theorem4c`](palomar/Erdos1960/Challenge.lean#L504), [`theorem4d`](palomar/Erdos1960/Challenge.lean#L513) | almost all points are in isolated trees for `c ≤ 1/2`, and the proportion `x(c)/2c` for `c > 1/2` |
| Theorem 5b | [`theorem5b`](palomar/Erdos1960/Challenge.lean#L568) | the graph has a cycle with probability tending to `1 - √(1-2c) e^{c+c²}` for `c ≤ 1/2` |
| (5.5) | [`equation5_5`](palomar/Erdos1960/Challenge.lean#L559) | at `n/2` the number of cycles divided by `log n` tends to `1/6` in probability |
| Theorem 5e | [`theorem5e`](palomar/Erdos1960/Challenge.lean#L603) | below `n/2`, with probability tending to `1`, every component is a tree or has exactly one cycle |
| Theorem 6 | [`theorem6`](palomar/Erdos1960/Challenge.lean#L613), [`theorem6_critical`](palomar/Erdos1960/Challenge.lean#L626), [`theorem6_supercritical`](palomar/Erdos1960/Challenge.lean#L634) | the mean number of components |
| Theorems 7a, 7b | [`theorem7a_upper`](palomar/Erdos1960/Challenge.lean#L647), [`theorem7a_lower`](palomar/Erdos1960/Challenge.lean#L656), [`theorem7b`](palomar/Erdos1960/Challenge.lean#L666) | away from `n/2` the greatest isolated tree has `(log n - (5/2) log log n)/α` points, up to any slowly growing term |
| Theorems 7c, 7d | [`theorem7c_upper`](palomar/Erdos1960/Challenge.lean#L708), [`theorem7c_lower`](palomar/Erdos1960/Challenge.lean#L717), [`theorem7d`](palomar/Erdos1960/Challenge.lean#L729) | at `n/2` it has about `n^{2/3}` points, and the number of trees of that size has a limit law, which is not a Poisson distribution |
| Theorem 8a | [`theorem8a`](palomar/Erdos1960/Challenge.lean#L771), [`theorem8a_mean`](palomar/Erdos1960/Challenge.lean#L760) | with probability tending to `1`, no cycle has a diagonal up to `n/2 + O(n^{2/3})`, although at `N = (n + λ√n)/2 + o(√n)` the mean number of cycles with `d ≥ 1` diagonals tends to a positive limit |
| Theorem 8b | [`theorem8b_planar`](palomar/Erdos1960/Challenge.lean#L787), [`theorem8b_nonplanar`](palomar/Erdos1960/Challenge.lean#L794) | the graph is planar for `c < 1/2`, and not planar for `c > 1/2` |
| Theorems 9a, 9b | [`theorem9a`](palomar/Erdos1960/Challenge.lean#L814), [`theorem9b`](palomar/Erdos1960/Challenge.lean#L826) | above `n/2` one component has `G(c) n + o(n)` points, `G(c) = 1 - x(c)/2c` |
| Theorem 9c | [`theorem9c`](palomar/Erdos1960/Challenge.lean#L838) | an isolated tree of order `k` survives `tn` further edges with probability tending to `e^{-2kt}` |
| Theorem 10 | [`theorem10`](palomar/Erdos1960/Challenge.lean#L851), [`theorem10_poisson`](palomar/Erdos1960/Challenge.lean#L859) | for `N` of greater order than `n log n` all degrees are asymptotically equal; for `N ~ cn` the degree of a point is Poisson |

The claims in running text are listed with their labels in
[`docs/Erdos1960/paper_routes.tsv`](docs/Erdos1960/paper_routes.tsv).

## What the audit found

| | Finding |
| --- | --- |
| E17 | Theorem 8a is false: with probability tending to `1` the graph with `(n + λ√n)/2` edges has no cycle with a diagonal. The mean number of these cycles comes from rare graphs with long cycles, and its printed constants are wrong too |
| E16 | The limit in Theorem 7d is not a Poisson distribution, and its mean value is printed without a factor `1/3` |
| E8 | Theorem 2b normalizes by the square root of the mean. For `N ~ cn` the variance is in general another multiple of `n`, and then the limit is not the standard normal distribution |
| E11 | (5.5): the number of cycles at `n/2`, divided by `log n`, tends to `1/6`, not to `1/4` |
| E12 | (5.10): the constant lacks the factor `6^{1/3}` |
| E10 | Several results at the critical point assume only `N ~ n/2`; they need `N - n/2` to be small, for most of them `O(n^{2/3})` or less |
| E13 | Theorems 7a and 7b need `α(N(n)/n)` in the place of `α(c)` |
| E18 | The graph is not planar once `(N - n/2)/n^{2/3}` tends to infinity; the paper has `√n` for `n^{2/3}` |
| E6 | Theorem 2a fails for `k = 2` |

Theorems 2b and 8a, the remark after 8a, and the claims on the greatest component and on planarity near `n/2` have been
corrected in the literature since; the law that replaces that of Theorem 7d follows from later results that do not mention the
paper's. The report names these works. The full list is in [`REPORT.md`](docs/Erdos1960/REPORT.md), Section 3. The proofs
follow the paper's except where its argument is wrong or incomplete: the table of these departures is in
[`REPORT.md`](docs/Erdos1960/REPORT.md), Section 7.

## Trust

- `lake build` succeeds; the only `sorry`s are the Challenge's, by design. There is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only on
  [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the
  paper's proof cites; the differences, with their reasons, are in
  [`route_differences.tsv`](docs/Erdos1960/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and NanoDa, and the kernel
  checker con-ron accepts it too.
- The statements, the proofs and the findings were checked against the scans of the paper by AI agents
  independent of their writers. No person has reviewed the proofs.

## Dependencies

- [Mathlib](https://github.com/leanprover-community/mathlib4) `v4.37.0-rc1`.
- [lean4-continuum-theory](https://github.com/vltanh/lean4-continuum-theory), for the Jordan curve theorem
  and the cross-cuts of the plane, which the proof that a graph is not planar uses.
- [lean4-graph-enumeration](https://github.com/vltanh/lean4-graph-enumeration), for the numbers of labelled trees and of
  connected graphs with one cycle, which the paper cites from Cayley and Rényi, and for the tree function.
- [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) and
  [lean4-netsci-random-graphs](https://github.com/formal-network-science/lean4-netsci-random-graphs), the
  shared libraries of the collection. The first provides the reachability in a graph with one more edge,
  the second the model: the graph with a given number of edges, its probabilities, and the choice of its
  edges one after another.

## Palomar

The submission is in [`palomar/Erdos1960/`](palomar/Erdos1960):
[`Challenge.lean`](palomar/Erdos1960/Challenge.lean), [`Solution.lean`](palomar/Erdos1960/Solution.lean),
[`comparator.json`](palomar/Erdos1960/comparator.json) and
[`formalization.yaml`](palomar/Erdos1960/formalization.yaml). To run Comparator:

```sh
lake env lake comparator --config=palomar/Erdos1960/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Erdos1960/`](Erdos1960) | the paper's library: `Defs` (the definitions of the Challenge), `Model/` (the random graph, its evolution, isolated subgraphs, the exploration of a component), `Introduction/` and `Section1/` to `Section10/` |
| [`Erdos1960/Basic/`](Erdos1960/Basic) | general mathematics: convergence from binomial moments, balanced graphs, minors and subdivisions |
| [`Erdos1960/External/`](Erdos1960/External) | the results that the paper cites, by source |
| [`palomar/Erdos1960/`](palomar/Erdos1960) | the Palomar submission |
| [`docs/Erdos1960/`](docs/Erdos1960) | the report, the credits, the routes of the proofs and their differences |
| [`scripts/`](scripts) | the audit of the axioms, the route check, the checks of the documents |

## Related work and credits

- The paper in the literature, with the corrections that others have published:
  [`REPORT.md`](docs/Erdos1960/REPORT.md), Section 10.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`CREDITS.md`](docs/Erdos1960/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
