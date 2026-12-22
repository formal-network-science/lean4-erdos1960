# Audit of the paper and the formalization

Paper: P. Erdős and A. Rényi, *On the evolution of random graphs*, Publ. Math. Inst. Hung. Acad. Sci. 5 (1960),
17-61, <https://static.renyi.hu/~p_erdos/1960-10.pdf>. The audit was made against this scan of the published
version; there is no LaTeX source. Page, section and equation numbers are the paper's, and numbers in brackets
are those of its references. Claims without a number are named by the labels of
[`paper_routes.tsv`](paper_routes.tsv).

Status of the formalization:

- Every mathematical claim of the paper is stated and proved: the theorems, their corollaries, the displayed
  formulas, and the claims in running text. Section 9 lists what is not a claim to formalize.
- Several statements are false as printed. Each is proved in its closest correct form; Section 3 has the
  counterexamples, and Section 6 the list of the corrected statements.
- The results of other works that the proofs use are proved (Section 2).
- The proofs follow the paper's, except where its argument is wrong or has a gap (Section 7).
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks
  that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge, [`palomar/Erdos1960/Challenge.lean`](../../palomar/Erdos1960/Challenge.lean), restates the main
  results in Mathlib's vocabulary; Comparator accepts the Solution.

## 1. Summary

| Kind | Findings |
| --- | --- |
| False theorems and formulas | E8: the normalization of Theorem 2b. E17: the limit law of Theorem 8a, its constants, and the remark after it. E16: the limit law of Theorem 7d and its mean value. E11: the constant `1/4` in (5.5). E9, E12: the exponent in (3.14) and the constant in (5.10). E2, E7: the second moment (1.3) and the error terms of (2.13) to (2.18). E6: Theorem 2a for `k = 2` |
| Statements with too wide a range | E10: results that assume only `N ~ n/2`. E13, E15: Theorem 7b and its corollary, Theorem 7a. E18: the loss of planarity above `n/2`. E14, E21: tail estimates. E1, E5, E22: claims in running text |
| Wrong values without consequence | E3, E4: compulsory numbers of edges. E20: the denominators in the proof of Theorem 9c |
| Gaps in proofs | E19: a step in the proof of Theorem 9a. E23: gaps of single proofs |
| Missing hypotheses | Section 4 |
| Redundant hypotheses | Section 5: among others `c > 1/2` in Theorem 9c |
| Use of cited results | correct (Section 2) |
| Misprints | E24: references. E25: typos |

The main line of the paper stands: the thresholds of Section 1, the Poisson limits of Theorems 2a, 2c and 3a to
3c, the limit law of connectedness, the size of the greatest tree and of the giant component, the change at
`N ~ n/2`, and Theorem 10. The false limit laws are those of Theorems 7d and 8a, at the critical point, and
Theorem 2b in the range `N ~ cn`.

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| there are `k^{k-2}` trees on `k` labelled points | (2.16) and all mean numbers of trees | Cayley [1] | [`External.Cayley1889.card_trees`](../../Erdos1960/External/Cayley1889/Trees.lean#L19) | the labelled forests with given roots are counted by induction, an argument of F. Göbel (1963), not taken from the source; package [GraphEnumeration](https://github.com/vltanh/lean4-graph-enumeration) |
| `∑ k^{k-2} y^k / k! = x - x²/2` for `y = x e^{-x}`, (6.6) | Theorem 6 | Rényi [14] | [`External.Renyi1959Trees.hasSum_treeSeries`](../../Erdos1960/External/Renyi1959Trees/Series.lean#L19) | expansion in powers of `x` and analytic continuation, not taken from the source; the same package |
| the number `Θ_k` of connected graphs with `k` points and `k` edges, (3.10), and `Θ_k ~ √(π/8) k^{k-1/2}`, (3.12) | Theorems 3c, 5d | Rényi [15]; Austin, Fagen, Penney and Riordan [10] | [`External.Renyi1959Connected.theta_eq`](../../Erdos1960/External/Renyi1959Connected/Unicyclic.lean#L28), [`External.Renyi1959Connected.theta_isEquivalent`](../../Erdos1960/External/Renyi1959Connected/Unicyclic.lean#L36) | the pairs of such a graph and an oriented edge of its cycle are counted in two ways, and the normal approximation of the Poisson distribution; the same package |
| a graph without a saturated even subgraph of type `(a, a)` has at most `C n^{2-1/a}` edges | Section 1, compulsory numbers of edges | Kővári, Sós and Turán [13] | [`External.KovariSosTuran1954.extremalNumber_le`](../../Erdos1960/External/KovariSosTuran1954/Bound.lean#L117) | stars with `a` rays are counted by their centres and by their ends, with convexity |
| `N - n + ζ` is the greatest number of independent cycles | Section 6, footnote | Berge [4] | [`External.Berge1958.cyclomaticNumber`](../../Erdos1960/External/Berge1958/Cyclomatic.lean#L289) | the edges are added one after another |
| the identities (2.24), (2.25) and (2.27) for the Stirling numbers of the second kind, and (2.28), which the paper derives from (2.27) | Theorem 2b | Jordan [16] | [`External.Jordan1939.sum_multinomial`](../../Erdos1960/External/Jordan1939/Stirling.lean#L110), [`External.Jordan1939.pow_eq_sum_stirlingSecond`](../../Erdos1960/External/Jordan1939/Stirling.lean#L127), [`External.Jordan1939.hasSum_exp_exp_sub_one`](../../Erdos1960/External/Jordan1939/Stirling.lean#L233), [`External.Jordan1939.hasSum_poisson_moment`](../../Erdos1960/External/Jordan1939/Stirling.lean#L339) | the multinomial theorem, the recursion of the Stirling numbers, finite differences, and the comparison of the coefficients of two power series |
| a graph with `n ≥ 2` points and `2n - 2` edges contains a topological complete graph of order `4` | Section 10 | Dirac, quoted as unpublished | [`External.Dirac.containsTopologicalComplete_four`](../../Erdos1960/External/Dirac/TopologicalK4.lean#L67) | edges whose ends have at most one common neighbour are contracted; not taken from the source |

The theorem on connectedness, (6), which the paper quotes from its reference [7] in the introduction, is
proved in the paper's library ([`equation6`](../../Erdos1960/Section2/Theorem2c.lean#L148)), since the paper presents its Theorem 2c as a generalization of it
(p. 34): the last isolated points are counted by Theorem 2c for `k = 1`.

Turán's theorem [11], which Section 1 uses for the number of edges that forces a complete graph, is Mathlib's
`SimpleGraph.extremalNumber_top`.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| the inverse function of `x e^{-x}` and its series, (4.7) | Theorems 4b, 6, 9b | [`Real.hasSum_treeFunction`](https://github.com/vltanh/lean4-graph-enumeration/blob/bb865c7792423da1ce884f7a1e7ce510abd29e86/GraphEnumeration/TreeFunction/Basic.lean#L241), from the same package |
| the moments of the normal distribution determine it | Theorem 2b | Mathlib's continuity theorem of Lévy, with the Taylor formula |
| the inequality of Markov, (4.19), and the inequality of Chebyshev | Sections 1 and 4 to 9 | proved for the model, [`Erdos1960/Model/Prob.lean`](../../Erdos1960/Model/Prob.lean) |
| trees and connected graphs with one cycle are planar | Theorem 8b | drawings on one side of a line, [`Erdos1960/Basic/OnePage.lean`](../../Erdos1960/Basic/OnePage.lean), [`Erdos1960/Section8/Drawing.lean`](../../Erdos1960/Section8/Drawing.lean) |
| a cycle with three diagonals that cross each other in pairs is not planar | Theorem 8b | the Jordan curve theorem and the cross-cuts of the plane, from the package [ContinuumTheory](https://github.com/vltanh/lean4-continuum-theory) |

### Does the paper use each cited result correctly?

Yes. Its own results are applied beyond their range in some places: Lemma 1 to numbers of cycles (Theorem 3a)
and of large trees (Theorem 7d), Theorem 1 to cycles of all orders (Theorem 5b), (2.18) to orders that grow
with `n`, Theorem 2c to components of other orders, Theorem 6 to numbers of points, and Theorem 8a, which is
false (E16, E17, E23, E24). The other citations only give context: the enumeration of graphs ([2], [5],
[6], [8]), the theory of graphs ([3]), extremal problems ([12], [17]), the probabilistic method ([9]), the random graphs with parallel edges ([10], apart from (3.10)), and the lemma
of Smirnov (p. 60).

## 3. Errors and gaps in the paper

Page numbers are the journal's. `M` is the number `n(n-1)/2` of pairs of points, and
`ε = 2N/n - 1`. Each value was computed from the exact finite formula, from the limit formula, or by
simulation, as the item says.

### E1. "All points except a bounded number" (pp. 21, 37 and 47)

For `N ~ cn` with `c < 1/2` it is said that all points except a bounded number belong to isolated trees,
with probability tending to `1`. For every fixed `B` the probability that more than `B` points lie
outside the trees has a positive limit. The statement holds with a number `ω_n` that tends to infinity
arbitrarily slowly in the place of the bound, as the paper has it in (4.20).

### E2. The second moment of the number of copies (p. 25, (1.3))

The main term of (1.3) counts the pairs of copies without a common point, and the remainder the pairs
with a common edge. The pairs that share points but no edge are in neither. For classes of trees and
`N` large they are not covered by the remainder: for paths with three points, `n = 10⁵` and `N = M/2`,
the true difference is about `2800` times the printed remainder. The formula holds as printed when
the graphs have at least as many edges as points, and for trees when the main term counts the pairs
without a common edge. The conclusion (1.4) and Theorem 1 are unaffected.

### E3. The compulsory number of edges for trees (p. 26)

The number of edges that forces a tree of order `k`, that is, some tree with `k` points, as in
Corollary 1, is given as `[n(k-2)/2] + 1`. For `n = k = 4` this is `5`, but every graph with `4` points
and `4` edges contains a tree of order `4`. The formula is an upper bound, exact when `k - 1` divides
`n`, and for `k = 3`. The exact value is `q C(k-1, 2) + C(r, 2) + 1`, where
`n = q(k-1) + r` and `0 ≤ r < k - 1`.

### E4. The compulsory number of edges for complete graphs (p. 26)

Turán's number is printed as `(k-2)/(2(k-1)) · (n² - r²) + C(r, 2)`. This is the greatest number of edges
of a graph without a complete graph of order `k`. The number that forces one is greater by one, as
the paper has it for trees and for cycles. For `n = 5` and `k = 3` the printed value is `6`, and the
saturated even graph of type `(2, 3)` has `6` edges and no triangle.

### E5. Compulsory against probable thresholds (p. 26)

The compulsory numbers of edges are said to be always of greater order than the "probable"
thresholds. For the property of containing a cycle both are of the order `n` (the probable one by
Theorems 4a and 5b). The claim holds for every class of Theorem 1 with `k ≥ 3`, among them trees, complete
graphs, and saturated even graphs of type `(a, a)` with `a ≥ 2`.

### E6. Theorem 2a for trees of order 2 (p. 27)

The theorem puts no condition on `k`. For `k = 2` the hypothesis says that `N` tends to a constant
`ϱ`, so that `N = ϱ` from some point on, and with probability tending to `1` the `ϱ` edges are the
isolated trees of order `2`. The limit is a constant, not a Poisson variable. For `k = 1` the exponent
`(k-2)/(k-1)` has no meaning. The theorem holds for `k ≥ 3`.

### E7. The remainder in the binomial moments (pp. 29 and 30, (2.13) to (2.18))

The relative error of the binomial moments of the number `τ_k` of isolated trees is printed as
`O(r² N / n²)` with a constant that depends on `k` alone.

- For `k = 2`, `N = 10³`, `n = 10⁶` the error of (2.13) is `5·10⁻⁶` and that of the mean (2.18) is
  `4·10⁻⁶`, against `N/n² = 10⁻⁹`.
- For `k = 1` and `N` of the order of `n log n` it is about `-2N²/n³`.

The right order is `r² (1/N + N²/n³)`, valid while that quantity is at most `1`. For larger `r` no
bound of this kind holds, and the uniformity in `r` that Lemma 1 needs comes from the separate bound
`C^r / r!`. Theorems 2a and 2c are unaffected; Theorem 2b is affected (E8).

### E8. The variance in Theorem 2b (pp. 32 and 33)

The theorem normalizes `τ_k` by the square root of its mean `M_{n,N}`. When `N ~ cn`, the variance is
asymptotically `s_k(2c)² M_{n,N}`, with

`s_k(t)² = 1 - m_k(t) (k²t² - (3k² - 4k)t + 2(k-1)²) / t`, where `m_k(t) = k^{k-2} t^{k-1} e^{-kt} / k!`.

This is in general not the mean. For `k ≤ 6` it never is; for `k ≥ 7` there are two exceptional values
of `c`, at which the bracket vanishes and the theorem holds as printed (`2c = 8/7` and `2c = 9/7` for
`k = 7`). For `k = 1` the variance is `n (e^{-t} - (1+t) e^{-2t})`, while the mean is `n e^{-t}`. The proof goes
wrong at (2.29), where the error of E7, which is of constant order after the normalization, is taken
to be negligible. Two cases remain true as printed: `N/n → 0` with `k ≥ 3`, and `N/n → ∞`. In general
the number `τ_k` is asymptotically normal with the variance `s_k² M_{n,N}`.

For `k = 1` the condition (2.19) has no meaning, since its exponent is `(k-2)/(k-1)`, and its
equivalent `M_{n,N} → ∞` is not enough; for `k = 2` the condition (2.19) is not enough. At `N ~ c√n` the
numbers `τ_1 - (n - 2N)` and `N - τ_2` stay bounded in probability, so that the limit is not normal. The
theorem needs `N/√n → ∞`.

Section 9 cites Theorem 2b (p. 53), but uses only that `τ_k/n` tends to `m_k(2c)` in
probability, which holds.

### E9. Components with one cycle at `N ~ n/2` (p. 36, (3.14))

The mean number of components with `k` points and `k` edges is printed as `e^{-k³/n²} / 4k`. The
exponent is `-k³/6n²`, as in the paper's own (7.13). For `n = 10⁸` and `k = n^{2/3}` the exact mean
times `4k` is `0.8470`; `e^{-1/6} = 0.8465`, and `e^{-1} = 0.3679`. The formula also needs
`ε (ε - k/n) k → 0`, which `N ~ n/2` does not give.

### E10. What `N ~ n/2` allows (Sections 5 to 9)

Several results at the critical point assume only `N(n) ~ n/2`. They are false for some sequences of this
kind. The last column gives a range in which they hold, (5.10) and Theorem 7d with the corrections of E12
and E16:

| Result | Counterexample | Holds for |
| --- | --- | --- |
| (5.2), the mean number of cycles is `~ (log n)/4` | `N = n/2 - n/log n`: the mean divided by `log n` tends to `0`; `N = n/2 + n^{3/4}`: it is exponentially large | `N = n/2 + O(√n)` |
| (5.4), `M(γ_k) ~ e^{-3k²/2n} / 2k` | `εk` of constant order; `N = n/2`, `k = n^{2/3}`: the ratio tends to `e^{-5/6}` | `εk → 0` and `k = o(n^{2/3})` |
| (5.10), the mean number of points in components with one cycle | `ε n^{1/3} → -∞` | `N = n/2 + o(n^{2/3})` |
| (6.2), the mean number of components is `n - N + O(log n)` | `N = n/2 + n/log n`: the greatest component has more than `n/(log n)⁴` independent cycles | `N ≤ n/2 + O(n^{2/3} (log n)^{1/3})` |
| (7.12), a tree with at least `n^{2/3}/ω_n` points | `ε n^{1/3} → -∞`, or `→ +∞`, with `ω_n` growing slowly enough | `N = n/2 + O(n^{2/3})` |
| (7.13), the mean number of trees of order `k` | `k = n^{0.7}`, `ε = n^{-0.4}`: the ratio tends to `e^{1/2}` | `ε (ε - k/n) k → 0` and `k = o(n^{3/4})` |
| p. 50, "this is not true for `c ≥ 1/2`": the probability that some subgraph has more edges than points does not tend to `0` | `ε n^{1/3} → -∞` at `c = 1/2` | `c > 1/2`, or `N ≥ n/2 - O(n^{2/3})` |
| Theorem 7d, (7.15) and (7.16) | `ε n^{1/3}` tends to a number other than `0` | `N = n/2 + o(n^{2/3})` |
| Section 9, the greatest component is of order `n^{2/3}` | either side of the window | `N = n/2 + O(n^{2/3})` |

### E11. The number of cycles at the critical point (p. 42, (5.5))

The paper says that `H/log n → 1/4` in probability, from the mean (5.2), an estimate of the variance, and the
inequality of Chebyshev. The mean is carried by cycles whose length goes up to the order `√n`, but with probability
tending to `1` no cycle is longer than `ω_n n^{1/3}`. The number of cycles is therefore about
`∑_{k ≤ n^{1/3}} 1/2k`, and the limit is `1/6`. It holds for `N = n/2 + O(n^{2/3})`.

### E12. Points in components with one cycle (pp. 43 and 44, (5.10))

The constant is printed as `Γ(1/3)/12 = 0.2232`. The integral that gives it uses (3.14), so the error
E9 enters: the constant is `6^{1/3} Γ(1/3)/12 = 0.4057`. The exact mean divided by `n^{2/3}` is
`0.337` at `n = 10³` and `0.373` at `n = 10⁴`.

The remark after Theorem 5d gives the behaviour of the sum in (5.9) as `c → 1/2` as
`1/(4(1-2c)²)`. It is `1/(2(1-2c)²)`: with `y = 2c e^{1-2c}`, `1 - y ~ (1-2c)²/2`.

### E13. The constant `α` in Theorems 7a and 7b (pp. 47 to 49)

The theorems assume `N(n) ~ cn` and use `α = α(c) = 2c - 1 - log 2c`. Since `α` is multiplied by a
number of the order `log n` and its derivative at `c ≠ 1/2` is not `0`, a change of `N/n` by more than
`O(1/log n)` moves the greatest tree by a number of points that tends to infinity, and so by more than `ω_n` if
`ω_n` grows slowly enough. The theorems hold with
`α(N(n)/n)` in the place of `α(c)`, as the paper itself writes `x(N(n)/n)` for `x(c)` in (4.16) and
(4.21). With `α(c)` they hold when `(N/n - c) log n` is bounded (Theorem 7a) or tends to `0`
(Theorem 7b).

### E14. The tail estimate (7.5) above the critical point (p. 48)

The bound `P(Δ ≥ z) = O(n e^{-αz} / z^{5/2})` is not uniform in `z` when `1/2 < c < 1`. For `c = 0.75`,
`n = 10⁶` and `z = 63095` the exact mean number of trees of order at least `z` is more than `10^{148}`
times the bound. It holds for `z ≤ √n`, which is all that the proof of Theorem 7a uses.

### E15. The Corollary of Theorem 7b (p. 49)

Theorem 7b asks that `h` be a positive integer, and the Corollary drops this. For a fixed `l` the
number `h = (1/α) (log n - (5/2) log log n) + l` is in general not an integer, trees of order at least
`h` are those of order at least `⌈h⌉`, and the probability oscillates instead of having a limit. For
`c = 2` and `l = 0` its values for large `n` fill the interval from `0.662` to `0.921`. The Corollary
holds for the sequences `l = l_n → l` for which `h` is an integer.

### E16. The number of large trees at the critical point (p. 50, Theorem 7d and (7.16))

The theorem needs `N = n/2 + o(n^{2/3})` (E10). A factor `1/3` is missing in (7.16). For `μ = 1/2` the corrected value is `0.5754`, the exact mean at
`n = 10⁶` is `0.585`, and the printed value is `1.726`.

The limit law is not a Poisson distribution. Trees of the order `n^{2/3}` are not independent in the
limit: two of them, of the sizes `x n^{2/3}` and `y n^{2/3}`, are together less likely than the product
of the single probabilities by the factor `e^{-((x+y)³ - x³ - y³)/6}`. The `r`-th binomial moment tends to

`(1/r!) ∫ ∏ x_i^{-5/2}/√(2π) · e^{-(x_1 + … + x_r)³/6} dx`, over `x_i ≥ μ`.

For `μ = 1/2` and `r = 2` this is `0.1008`, the exact value at `n = 10⁶` is `0.1025`, and a Poisson
distribution with the same mean has `0.1656`.

### E17. Cycles with diagonals (p. 51, Theorem 8a)

The theorem says that for `N = (n + λ√n)/2 + o(√n)` the number of cycles with exactly `d` diagonals has
in the limit a Poisson distribution with mean `ϱ`. For `d ≥ 1` there is no such cycle, with probability tending
to `1`. A cycle of length `k` has a diagonal with a probability of the order `k²/n`, and no cycle is
longer than `ω_n n^{1/3}` (E11). The mean number does tend to a positive limit, carried by rare graphs
with cycles of the order `√n`. In simulations at `N = n/2` the share of graphs in which some cycle has
a diagonal is `0.021`, `0.012` and `0.006` for `n = 10⁴`, `10⁵` and `10⁶`; the printed limit would give at
least `1 - e^{-1/12} = 0.080`. The theorem also needs `d ≥ 1`: the integral (8.2) diverges for `d = 0`.

The value of the limit is also misprinted. In (8.4) the exponent is `-2k²/n`, not `-3k²/2n`: that the
cycle has no further diagonal costs the factor `e^{-k²/2n}`. In (8.2) and (8.5) this gives `8^d` for
`6^d` and `λy/2` for `λy/√3`. For `d = 1` and `λ = 0` the limit is `1/16`; the exact mean at
`n = 10^{10}` is `0.062496`, and the printed value is `1/12`.

The remark that follows says that for `N = n/2 + ω_n √n` there are cycles with any prescribed number `d`
of diagonals with probability tending to `1`. For `d ≥ 1` this is false when `ω_n = o(n^{1/4})`.
Łuczak (1991, Theorem 5) found the scale: with `N = n/2 + s`, where `s > 0`, `s = o(n)` and
`s³/n² → ∞`, the probability that some cycle has a diagonal tends to `0`, to `1 - e^{-32a}` or to `1` as
`s⁴/n³` tends to `0`, to `a` or to infinity. The remark holds when `(N - n/2)/n^{3/4} → ∞` and
`N = O(n)`. Some upper bound of `N` is necessary: a cycle of order `k` in the complete graph has
`k(k-3)/2` diagonals, which is never `1`. The other half of the remark, that there are no such cycles for
`N = n/2 - ω_n √n`, is true for `d ≥ 1`. For `d = 0` it is false when `N ~ n/2`: there are cycles, and a
shortest cycle has no diagonal.

### E18. Planarity (pp. 51 and 52, Theorem 8b and the remark after it)

Theorem 8b is true. The proof of its second half, that the random graph is not planar for `c > 1/2`,
rests on Theorem 8a and falls with it (E17).

The last step of this proof says that the random graph is not planar, with probability tending to `1`,
already for `N = n/2 + ω_n √n`. For `N = n/2 + O(n^{2/3})` this is false: with a probability that stays above a
positive number every component is a tree or has one cycle, and the graph is planar. It holds when
`(N - n/2)/n^{2/3} → ∞`. That the probability of a non-planar graph has a positive lower limit for
`N = n/2 + λ√n` is true; the paper states it without a proof. The limit is not `1`, which the paper leaves
open.

### E19. The proof of Theorem 9a (p. 55, (9.14))

The proof bounds `f(A, c - ε)`, the limit of the proportion of the points in components of order greater than
`A`, from below by its limit `G(c - ε)` for `A → ∞`, which does not give (9.14) for every `A ≥ 50/ε²δ²`. The function `f(A, ·)` is increasing in the second
variable, so that `f(A, c - ε) ≥ f(A, 1/2) ≥ 1/(2√A)` by (9.15a), and this gives (9.14) for `A ≥ 1`. The
condition `A ≥ 1` is not a consequence of `A ≥ 50/ε²δ²` when `εδ > √50`, and (9.14) can then fail (for
`ε = 100`, `δ = 0.9`). The theorem and its constant are right.

### E20. The survival of isolated trees (p. 57, Theorem 9c)

The denominators of the product that gives the probability of survival, over `j` from `N₁ + 1` to
`N₂`, are printed as `C(n, 2) - j`; they are `C(n, 2) - j + 1`. The numerators and the limit `e^{-2kt}`
are right. The theorem is stated for `c > 1/2`; it holds for every `c > 0`.

### E21. The tail in Theorem 10 (p. 59)

The probability that the degree of a point leaves the interval `(2N/n)(1 ± ε)` is estimated as for a
Poisson variable, by `O(n^{-ε²ω})` for `N = ω n log n`. The approximation of the single probabilities
holds only for `N = o(n^{3/2})`. For `ε = 1/2`, `ω = 20` and `n = 10⁶` the exact
probability is `416` times larger than `n^{-ε²ω}`, and the sum of the Poisson probabilities itself is
`432` times larger. The bound `2 n^{-2ε²ω/3}` holds for `ε ≤ 1`, and since `ω → ∞` it is `o(1/n)`, which
is what the proof needs. The theorem is unaffected.

### E22. The chromatic number of graphs with as many edges as points (p. 59)

"The chromatic number of a graph having an equal number of vertices and edges is equal to 2 or 3"
needs that the graph is connected. A complete graph of order `4` with two isolated points has `6`
points, `6` edges and the chromatic number `4`. The paper uses the claim for components, where it is
true.

### E23. Gaps

- **Section 1, two edges with a common point (p. 23).** The bound `O(N²/n)` is deduced from (7), whose
  relative error `o(1)` gives it only when `N` is at least of the order `√n`. Counting the pairs of edges gives
  the bound `2N²/n` for every `N`.
- **Section 10, the asymptotic value of the degree probabilities (p. 58).** No range is given. The
  formula holds for a fixed degree when `N → ∞` and `N = o(n^{3/2})`; with `N = 1` and the degree `2`
  the probability is `0`.
- **Section 2, the uniformity of (2.17) (p. 30).** It is taken from (2.16), whose error is small only when
  `r²` is of smaller order than `N`. For larger `r` both sides are at most `C^r / r!`.
- **Section 2, all trees of order `k` (p. 27).** A tree of order `k` that is contained in the random graph
  and is not isolated is said to give a connected subgraph with `k + 1` points. The additional edge
  may also join two points of the tree. This gives a connected subgraph with `k` points and `k` edges,
  whose threshold is `n` by Corollary 2, so that the conclusion holds.
- **Section 2, the greatest mean number of trees of order `k` (p. 30).** It is read off the asymptotic
  formula (2.18), which needs `N → ∞` and `N = o(n^{3/2})`. A bound for all `N` shows that the
  greatest value is in this range when `k ≥ 2`; for `k = 1` it is at `N = 0`.
- **Theorem 3a (p. 34).** Lemma 1 asks for the convergence of the binomial moments uniformly in their
  order. For cycles that may overlap there is no such uniformity: for large orders, dense graphs
  dominate. The convergence for each order is enough, by the inequalities of Bonferroni.
- **Section 5, the points outside trees at `N ~ n/2` (p. 42).** That (4.18) fails there is deduced from (5.2). The
  mean number of cycles is no lower bound of the mean number of points outside trees, since many cycles can
  have the same points. The points of the components with exactly one cycle suffice: their mean number
  tends to infinity, by (3.11) and (3.13).
- **Theorem 5b (p. 42, (5.7)).** The sieve is applied to all cycles at once. The binomial moments of
  their number are not controlled uniformly, neither in the order of the moment nor in the order of
  the cycles. The sieve applies to the cycles of order at most `A`, and by Theorem 5a the mean number
  of the longer ones is small when `A` is large.
- **Theorem 5c (p. 43).** The mean number of points on cycles is compared with `∑ k M(γ_k)` because two cycles
  have a common point with a probability that tends to `0`. This does not bound the difference of the mean
  values. For cycles of bounded order the mean number of the pairs that meet tends to `0`, and the longer
  cycles have few points in the mean.
- **Theorem 4b, the sums over all orders (pp. 38 and 40, (4.15) and (4.18)).** The formula (2.18) is added
  over `k = 1, …, n`, but the bound of its error depends on `k`. A form of (2.18) that is uniform for
  `k² ≤ min(n, N)`, and the exponential smallness of the other terms, give both sums.
- **Theorem 4d (p. 40).** `D²(V_{n,N}) = O(n)` is derived from the convergence of
  `∑ (k^k/k!) (2c e^{-2c})^k`, which bounds only the part `∑ k² M(τ_k)` of the variance. The covariances of
  the numbers of trees of two orders `j` and `k` are `O(jk/n) M(τ_j) M(τ_k)` for `jk ≤ n`, and
  exponentially small for larger `jk`.
- **Section 9, the size of the greatest component at `N ~ n/2` (p. 52).** The paper gives no argument for the
  upper bound. Its only result there, Theorem 7c, is about the components that are trees. For all components it follows from the mean
  value of the sum of the squares of their sizes. Nachmias and Peres (2010) make the same remark (Section 10).
- **Section 9, the components that survive (p. 57).** That only isolated trees of order at most `k` are left
  at `N ~ (n log n)/2k` is taken from Theorem 2c, which is about the isolated trees of one order at
  their own threshold. The mean numbers of all other components with at most `n/2` points tend to `0`.
- **Section 10, topological complete graphs (p. 60).** That `n/2` is the threshold for a topological
  complete graph of order `4` is deduced from Theorem 8a. Even if that theorem were true, the half for
  `c < 1/2` would not follow: a topological complete graph of order `4` whose six paths are longer than one edge
  contains no cycle with a diagonal. That half follows from Theorem 5e, and the other one from the cycles
  with two diagonals that cross each other.
- **Section 10, chromatic number near the complete graph (p. 59).** The inequality used gives
  `Ch ≥ n/k`, not `Ch > n/k`. For `k = 1` the graph is complete and `Ch = n/k`. For `k ≥ 2` equality would need `n/k` disjoint complete graphs of order `k` in the
  complement, whose mean number is `o(n)`.
- **Theorem 1 and Corollary 5 for one edge (pp. 23 and 24).** For `k = 2` and `l = 1` the threshold is `1`, which
  does not tend to infinity as the definition of a threshold function on p. 18 asks. The same holds
  for `a = b = 1`.
- **(1.2) and (3.8) (pp. 24 and 35).** The asymptotic values need `N → ∞` (for (1.2), when `l ≥ 2`).
- **(5.2) and (5.10) (pp. 42 and 44).** The asymptotic formulas (5.4) and (3.14) are added over all
  `k ≤ n`, also where they do not hold. The terms of these orders are bounded separately.
- **Theorem 9b (p. 56).** The proof of Theorem 9a gives the lower bound of the greatest component. The
  upper bound follows from (4.22).
- **(6.8) (p. 46).** As in (4.15), the formula (2.18) is added over all orders, and only a form of it that is
  uniform in `k` gives the error `O(1)`.
- **(7.7) (p. 48).** It is taken from (2.18), which is a formula for a fixed order, while `h` tends to infinity
  with `n`. A form of (2.18) that is uniform in the order gives it.
- **(7.10) (p. 48).** The number `z₂` is treated as the order of a tree, but it is in general not an
  integer. The least integer `h ≥ z₂` will do.
- **(7.14) (p. 50).** It is deduced from (7.13), which holds for `k = o(n^{3/4})`, while the sum contains
  all orders up to `n`. The bound `M(τ_k) = O(n k^{-5/2})` holds for all of them and gives (7.14).
- **Lemma 2 (p. 54).** It fails for `r = 1`. The proof uses it for `r ≥ 2`.
- **The proof of Theorem 9a (p. 54).** The edges added are called independent of each other, but they are
  drawn without replacement. The bound of p. 53 holds for each edge whatever the earlier ones are,
  which is enough.

### E24. References

| Place | Printed | Correct |
| --- | --- | --- |
| p. 30, on (2.16) | "needed in the proof of Theorem 3" | Theorems 2b and 2c |
| p. 30, at the end of the proof | "Theorem 2 is proved" | Theorem 2a |
| p. 31 | the functions `m_k(t)` "are shown on Fig. 1" | Figures 1a and 1b show `x(c)` and `x e^{-x}` |
| p. 47 | "as we have seen in § 6" | § 4, Theorem 4c |
| p. 52 | "by Theorem 6 … almost all points belong" to trees or to the greatest component | Theorems 4d and 9b; Theorem 6 is about the number of components |

### E25. Typos

| Place | Printed | Correct |
| --- | --- | --- |
| p. 22 | "complete graph of order `C(k, 2)`" | of order `k` |
| p. 24 | "in `C(n, 2)` different ways" | `C(n, k)` |
| p. 24 | "then by `P(…) = o(1)`" | "then by (1.1)" |
| p. 26, (1.4) | `(∑ M(ε(S))²` | `(∑ M(ε(S)))²` |
| p. 27, after (2.1) | "or `j = 0, 1, …`" | "for `j = 0, 1, …`" |
| p. 30, (2.16) | exponent `rk - 1` | `r(k - 1)` |
| p. 32, Theorem 2b | "the number of disjoint trees" | isolated trees, as in the proof |
| p. 33, (2.29) | `M^{1/2}` | `M^{r/2}` |
| p. 33, (2.30) | the sum from `k = 1` | from `k = 0` (the limit is the same) |
| p. 35, (3.11) | `C(n, k)` in the last denominator | `C(n, 2)` |
| p. 38, the display before (4.16) | `e - 2N(n)/n`, on the line | the exponential `e^{-2N(n)/n}` |
| p. 43, proof of Theorem 5c | `∑ k γ_k` | `∑ k M(γ_k)` |
| p. 49 | "`α = (1/k) log n`" | `α ~ (1/k) log n` |
| p. 51, Theorem 8a | "cycles of `G_{n,N}`" | `Γ_{n,N}` |
| p. 52 | "3 diameters" | 3 diagonals |
| p. 53, first display | `e^{-2(c-ε)}`, without the factor `k` in the exponent | `e^{-2k(c-ε)}` |
| p. 53, (9.4) | `(2c e^{-2c})` | the `k`-th power of it |
| p. 54, (9.8) | the sum to `n` | to `r` |
| p. 55 | "the inequality (9.13) will be satisfied" | (9.14) |
| p. 55, Theorem 9a | `A >` | `A ≥`, as in (9.2) |
| p. 57 | "of order `f(c)n`" | `G(c)n` |
| p. 60, [13] | "Zarenkiewicz" | Zarankiewicz |

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Theorem 2a | `k ≥ 3` | `k = 2`: `N = ϱ` edges, of which none meet with probability tending to `1`, so that `τ_2 = ϱ` | [`theorem2a`](../../Erdos1960/Section2/Theorem2a.lean#L38) assumes `3 ≤ k` |
| Theorem 2b for `k ≤ 2` | `N/√n → ∞` | `k = 2`, `N ~ c√n`: `N - τ_2` is bounded in probability | in [`Condition2_19`](../../palomar/Erdos1960/Challenge.lean#L195); the paper's form for `N = o(n)` assumes `k ≥ 3` ([`theorem2b_sparse`](../../Erdos1960/Section2/Theorem2b.lean#L606)) |
| Corollary 5 | `a` and `b` are not both `1` | for `a = b = 1` the property is to have an edge, and `n^{2-2}` does not tend to infinity | [`corollary5`](../../Erdos1960/Section1/Corollaries.lean#L314) assumes `3 ≤ a + b` |
| Theorem 1 as a statement on threshold functions | `k ≥ 3` | the same graph with one edge | the limits (1) hold for `k ≥ 2` ([`theorem1`](../../Erdos1960/Section1/Theorem1.lean#L887)) |
| Results at `N ~ n/2`: (3.14), (5.2), (5.4), (5.5), (5.10), (6.2), (7.12), (7.13), Theorem 7d, Section 9 | `N - n/2` is small | the table of E10; E9 for (3.14), E11 for (5.5) | in each statement |
| the Corollary of Theorem 7b | `h` is an integer | a fixed `l`: the probability oscillates | in [`corollary7b`](../../Erdos1960/Section7/Theorem7a.lean#L514) (E15) |
| Section 10, a graph with as many edges as points has the chromatic number `2` or `3` | the graph is connected | a complete graph of order `4` and two isolated points | in the statement (E22) |
| Theorem 8a | `d ≥ 1` | for `d = 0` the integral (8.2) diverges | in [`theorem8a_mean`](../../Erdos1960/Section8/Theorem8a.lean#L225) |
| The remark after Theorem 8a, for `N = n/2 + ω_n √n` | an upper bound of `N` | the complete graph has no cycle with exactly one diagonal | `N = O(n)` in [`tendsto_prob_diagonalCycles`](../../Erdos1960/Section8/Theorem8a.lean#L423) (E17) |
| Theorems 7a, 7b with `α(c)` | `(N/n - c) log n` is bounded, or tends to `0` | `N = cn + n/√(log n)` | stated with `α(N(n)/n)` (E13) |
| Section 10, chromatic number `2` for `N = o(n)` | `N ≥ 1` | the graph without edges has the chromatic number `1` | in the statement |
| (1.2) for `l ≥ 2`, (3.8) | `N → ∞` | a constant `N`: the mean number is not asymptotic to the formula | in [`equation1_2`](../../Erdos1960/Section1/Theorem1.lean#L225), [`equation3_8`](../../Erdos1960/Section3/Moments.lean#L148) |
| (7.5) for `1/2 < c < 1` | a bound of `z` | `c = 0.75`, `n = 10⁶`, `z = 63095` (E14) | `z ≤ √n` in [`equation7_5`](../../Erdos1960/Section7/Theorem7a.lean#L54) |
| Lemma 2 | `r ≥ 2` | `r = 1` (E23) | in [`lemma2`](../../Erdos1960/Section9/Theorem9a.lean#L29) |
| Every limit in `N(n)` | `N(n) ≤ n(n-1)/2` for large `n` | there is no graph `Γ_{n,N}` | `Admissible N`, written where the other hypotheses do not imply it |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Theorem 9c | `c > 1/2`; every `c > 0` will do | assumes `c > 0` |
| Theorem 4c | `c > 0`; for `c = 0` the theorem holds too | left out in the library, kept in the Challenge |
| (3.8) | `N = O(n)`; the asymptotic value of the mean number of cycles of order `k` holds for every `N` that tends to infinity | left out |
| Theorems 5c and 5e | `c > 0`; for `c = 0` they hold too | assume `c > 0` |
| (6.1) | `N ~ cn`; an upper bound of `N/n` below `1/2` will do | [`theorem6`](../../Erdos1960/Section6/Theorem6.lean#L139) |
| (7.11), the sum in (7.14) | `N ~ n/2`; the bound `M(τ_k) = O(n k^{-5/2})` holds for every `N` | assume `N ~ n/2`; the bound is [`mean_treeCount_le`](../../Erdos1960/Section2/Bounds.lean#L220) |
| (4.11), (4.12) | `c ≤ 1/2` | assume `c > 0` |
| Lemma 1 | the uniformity in `r` of the convergence of the binomial moments; the convergence for each `r` is enough, by the inequalities of Bonferroni | both forms are proved: [`lemma1`](../../Erdos1960/Section2/Lemma1.lean#L218), and [`tendsto_prob_poisson`](../../Erdos1960/Section2/Lemma1.lean#L281) with the convergence for each `r`, which Theorems 3a and 5b need |

## 6. How the formalization reads the paper

- **The random graph.** `Γ_{n,N}` is a graph on `Fin n`, chosen among the graphs with `N` edges, all
  equally probable. `prob n N A` is the proportion of the graphs with the property `A`, and `mean n N X`
  is an average.
- **The evolution.** The edges are chosen one after another without repetition: an order of the pairs of
  points is chosen at random, and `Order.graph σ N` has the first `N` of them. After `N` steps this is
  `Γ_{n,N}` ([`process`](../../Erdos1960/Model/Evolution.lean#L332)). Theorems 9a and 9c are about two stages of the same evolution.
- **Trees of order `k` in the random graph** are components that are trees ("isolated trees") from
  Section 2 on, and subgraphs in Section 1.
- **Limits.** `N(n)` is a sequence of natural numbers; `N(n) ~ cn` means that `N(n)/n` tends to `c`. A
  limit distribution is the limit of the probability of each value, or of the distribution function in
  Theorem 2b. "Almost surely" means with a probability tending to `1`.
- **"`ω_n` tends arbitrarily slowly to infinity"** is read as: for every sequence `ω_n` that tends to
  infinity.
- **"Approximately a Poisson distribution"** in Theorem 7b: the difference of the two probabilities tends
  to `0`, for every bounded sequence `l_n` for which the order `h` is a whole number.
- **`O(…)` with uniform constants.** In Theorem 6 and in (4.15) to (4.18) the constant depends only on the
  bounds of `N/n`.
- **Threshold functions.** Both limits in (1), with the function tending monotonically to infinity, as in
  the paper; regular and sharp thresholds as in (2) to (5). In (4) the upper and the lower limit are taken in
  the extended real numbers.
- **Planar.** The points are different points of the plane, the edges are simple arcs between them, no arc passes
  through another point of the graph, and two arcs have no common point except a common end.
- **Compulsory numbers of edges.** The least `N` for which every graph with `n` points and at least `N`
  edges has the property.
- **Topological complete graphs.** Points of the graph, and paths between any two of them that meet only
  in common ends.

Corrections of statements that are false as printed, with the closest correct version in the library:

| Paper | Corrected statement | E-item |
| --- | --- | --- |
| (1.3) | the main term counts the pairs of copies without a common edge | E2 |
| "all points except a bounded number" belong to trees | all but `ω_n` points, for every `ω_n → ∞` | E1 |
| the number of edges that forces a complete graph of order `k` | one more than printed | E4 |
| the number of edges that forces a tree of order `k` | `q C(k-1, 2) + C(r, 2) + 1`; the printed value as an upper bound | E3 |
| "always of greater order" | for every class of Theorem 1 with `k ≥ 3` | E5 |
| (2.13) to (2.18) | relative error `r² (1/N + N²/n³)` | E7 |
| Theorem 2a | `k ≥ 3` | E6 |
| Theorem 2b, (2.29) | the variance `s_k² M_{n,N}`, and `N/√n → ∞` for `k ≤ 2`; as printed for `N = o(n)`, `k ≥ 3`, and for `N/n → ∞` | E8 |
| (3.14) | `e^{-k³/6n²}` | E9 |
| (5.2), (5.4), (5.10), (6.2), (7.12), (7.13) | the range of `N` | E10 |
| (5.5) | the limit `1/6` | E11 |
| (5.10), the remark after Theorem 5d | the constants `6^{1/3} Γ(1/3)/12` and `1/2` | E12 |
| Theorems 7a, 7b and the corollary | `α(N(n)/n)` for `α(c)`; in the corollary, `h` is an integer | E13, E15 |
| (7.5) | `z ≤ √n` | E14 |
| "not true for `c ≥ 1/2`" (p. 50), the greatest component for `N ~ n/2` (p. 52) | the range of `N` at `c = 1/2` | E10 |
| the product in the proof of Theorem 9c | the denominators `C(n, 2) - j + 1` | E20 |
| the tail in the proof of Theorem 10 | `2 n^{-2ε²ω/3}` for `ε ≤ 1` | E21 |
| the chromatic number of graphs with as many edges as points | the graph is connected | E22 |
| Theorem 7d, (7.16) | the limit law by its binomial moments; the factor `1/3` | E16 |
| Theorem 8a, (8.4), (8.5) | the limit of the mean number, with its constants; no cycle has a diagonal | E17 |
| the remark after Theorem 8a | `(N - n/2)/n^{3/4} → ∞` and `N = O(n)` | E17 |
| nonplanarity above `n/2` | `(N - n/2)/n^{2/3} → ∞` | E18 |

## 7. Departures from the paper's proofs

The other proofs follow the paper's. Each departure below is named in the docstring of the theorem, or of the
result from which it is derived. In
every case the paper's step is wrong or has a gap that its own lines do not close; the item of Section 3
says why.

| Result | The paper's argument | The formalization's | Why it is necessary | Item |
| --- | --- | --- | --- | --- |
| (1.3) ([`equation1_3`](../../Erdos1960/Section1/Theorem1.lean#L597), [`equation1_3_edges`](../../Erdos1960/Section1/Theorem1.lean#L496)) | the pairs of copies either have no common point or have a common edge | the pairs with common points and no common edge are counted too | these pairs exist | E2 |
| Section 1, trees of order `k` ([`compulsory_containsTree`](../../Erdos1960/Section1/Compulsory.lean#L64)) | states `[n(k-2)/2] + 1` for every `n`, without a proof | the exact extremal value | the printed value is too large in general | E3 |
| Section 2, all trees of order `k` ([`tendsto_prob_treeSubgraphCount`](../../Erdos1960/Section2/Theorem2a.lean#L173)) | a further edge gives a connected subgraph with `k + 1` points | also the case of an edge between two points of the tree, by Corollary 2 | the case is missing | E23 |
| (2.17) ([`equation2_17`](../../Erdos1960/Section2/Moments.lean#L788)) | the uniformity in `r` is taken from (2.16) | for large `r` both sides are at most `C^r / r!` | the error in (2.16) is small only for `r² = o(N)` | E7, E23 |
| Section 2, the greatest mean number ([`tendsto_of_isMax`](../../Erdos1960/Section2/Maximum.lean#L219)) | the maximum of the asymptotic value (2.18) | first a bound for all `N`, which shows where the maximum lies | (2.18) needs `N → ∞` and `N = o(n^{3/2})` | E23 |
| (2.29), Theorem 2b ([`equation2_29`](../../Erdos1960/Section2/Theorem2b.lean#L521), [`theorem2b`](../../Erdos1960/Section2/Theorem2b.lean#L559)) | the power `(τ_k - M)^r` is expanded, and the relative error of the single moments is taken for that of the sum | the same expansion with the errors kept, as finite differences; when `k ≤ 2` and `N/n → 0`, a recursion for the central moments | the terms of the sum cancel up to the order `M^{r/2}`, to which the errors contribute | E8 |
| Theorem 3a ([`theorem3a`](../../Erdos1960/Section3/Theorem3.lean#L33)) | Lemma 1, with uniform convergence of the moments | Lemma 1 for each order; the families of cycles that meet are counted separately | the convergence is not uniform | E23 |
| (4.15), (4.18) ([`equation4_15`](../../Erdos1960/Section4/Theorem4b.lean#L460), [`equation4_18`](../../Erdos1960/Section4/Theorem4b.lean#L590)) | (2.18) is added over all `k` | a form of (2.18) that is uniform in `k`; the large orders are exponentially small | the error in (2.18) depends on `k` | E23 |
| Theorem 4d ([`variance_treePoints_isBigO`](../../Erdos1960/Section4/Theorem4d.lean#L235)) | the convergence of one series | the series, and bounds of the covariances | the series bounds only a part of the variance | E23 |
| Section 5, (4.18) at `n/2` ([`tendsto_sub_mean_treePoints`](../../Erdos1960/Section5/Theorem5a.lean#L606)) | (5.2) | the points of the components with exactly one cycle, by (3.11) and (3.13) | many cycles can have the same points | E23 |
| (5.5) ([`equation5_5`](../../Erdos1960/Section5/Cycles.lean#L372)) | Chebyshev's inequality for the number of all cycles | Chebyshev's inequality for the cycles shorter than `n^{1/3}/ω_n`, Markov's for those up to `ω_n n^{1/3}`; there are no longer ones | a third of the mean value comes from rare graphs | E11 |
| (5.7), Theorem 5b ([`equation5_7`](../../Erdos1960/Section5/Cycles.lean#L85)) | the sieve for all cycles | the sieve for the cycles of order at most `A`, and Theorem 5a for the others | Theorem 1 does not control cycles of all orders together | E23 |
| Theorem 5c ([`theorem5c`](../../Erdos1960/Section5/Theorem5d.lean#L78)) | two cycles have a common point with small probability | the mean number of the pairs of cycles of bounded order that meet, and a bound for the longer cycles | a small probability does not bound a mean value | E23 |
| (6.2) ([`theorem6_critical`](../../Erdos1960/Section6/Theorem6.lean#L321)) | (6.5) and (5.2) | the same up to `n/2`; the later edges are added one by one, and the steps that join two points of one component are counted | (5.2) fails when `N - n/2` is of the order `n^{2/3}`, where (6.2) holds | E10 |
| (6.8) ([`equation6_8_trees`](../../Erdos1960/Section6/Theorem6.lean#L469), [`equation6_8`](../../Erdos1960/Section6/Theorem6.lean#L489)) | (2.18), added over all `k` | the form of (2.18) that is uniform in `k` | the error in (2.18) depends on `k` | E23 |
| (6.13) at `c = 1/2` ([`equation6_13`](../../Erdos1960/Section6/Theorem6.lean#L840)) | (6.2) | (6.11) and (6.6), where `x(1/2) = 1` | (6.2) fails for some `N ~ n/2` | E10 |
| (7.5) ([`equation7_5`](../../Erdos1960/Section7/Theorem7a.lean#L54)) | (2.18) | a bound of the mean number for all orders | (2.18) is for a fixed order | E14 |
| (7.7) ([`equation7_7`](../../Erdos1960/Section7/Theorem7a.lean#L130)) | (2.18) | the mean number, with an error that is uniform in the order | (2.18) is for a fixed order, and `h` tends to infinity | E23 |
| (7.10) ([`equation7_10`](../../Erdos1960/Section7/Theorem7a.lean#L269)) | the trees of order `z₂` | the trees of the least integer order `h ≥ z₂` | `z₂` is in general not an integer | E23 |
| (7.14) ([`equation7_14_sum`](../../Erdos1960/Section7/Theorem7c.lean#L157)) | the sum of (7.13) | `M(τ_k) = O(n k^{-5/2})` for every term | (7.13) needs `k = o(n^{3/4})`, and `N` near `n/2` | E23 |
| Theorem 7d ([`theorem7d`](../../Erdos1960/Section7/Theorem7c.lean#L463)) | Lemma 1 | each binomial moment converges, and the limits determine the law | the limit law is not a Poisson distribution | E16 |
| Section 8, more edges than points above `n/2` ([`tendsto_prob_excess_arbitrary`](../../Erdos1960/Section8/Theorem8a.lean#L482)) | Theorem 8a | the cycles with one diagonal of the remark after Theorem 8a, on its corrected range | Theorem 8a is false | E17 |
| Section 8, more edges than points at `n/2` ([`liminf_prob_excess_critical`](../../Erdos1960/Section8/Theorem8a.lean#L119)) | Theorem 8a | six groups of `n^{2/3}` points, from the isolated trees of Theorem 7c, that the later edges join | up to `n/2 + O(n^{2/3})` no cycle has a diagonal | E17 |
| (8.4), (8.5) ([`equation8_4`](../../Erdos1960/Section8/Theorem8a.lean#L195), [`theorem8a_mean`](../../Erdos1960/Section8/Theorem8a.lean#L225)) | the exponent `-3k²/2n` | the same computation with `-2k²/n` | the condition that there is no further diagonal is left out of the count | E17 |
| Theorem 8a ([`theorem8a`](../../Erdos1960/Section8/Theorem8a.lean#L248)) | the binomial moments, as for Theorem 2a | no cycle is longer than `ω_n n^{1/3}`, and the mean number of the shorter ones with a diagonal tends to `0` | the limit law is not a Poisson distribution | E17 |
| The remark after Theorem 8a ([`tendsto_prob_diagonalCycles`](../../Erdos1960/Section8/Theorem8a.lean#L423)) | Theorem 8a | the isolated trees at `n/2` are cut in parts, which the later edges join to a cycle with the prescribed diagonals | Theorem 8a is false | E17 |
| Theorem 8b, cycles with three crossing diagonals ([`tendsto_prob_hasCrossingDiagonals`](../../Erdos1960/Section8/Theorem8b.lean#L242)) | Theorem 8a for `d = 3` | the second moment of the number of cycles of the order `log⁴ n` with three crossing diagonals | Theorem 8a is false | E18 |
| Nonplanarity above `n/2` ([`tendsto_prob_isPlanar_zero`](../../Erdos1960/Section8/Theorem8b.lean#L323)) | a cycle with three crossing diagonals | six groups of points, three and three, joined to each other by single edges | for `N - n/2 = o(n^{3/4})` there is no such cycle | E18 |
| Theorem 9a, (9.14) ([`theorem9a`](../../Erdos1960/Section9/Theorem9a.lean#L1233)) | `f(A, c - ε) ≥ G(c - ε)` | (9.15a), and `f` increases with `c`; for `A < 1` the number of components is bounded by `H` | the printed inequality does not give (9.14) | E19 |
| Section 9, almost all points ([`almost_all_points`](../../Erdos1960/Section9/Theorem9b.lean#L284)) | Theorem 6 | the points in trees by (4.22), those in large trees by Theorem 4b | Theorem 6 is about the number of components | E24 |
| Section 9, the greatest component at `n/2` ([`greatestComponent_critical`](../../Erdos1960/Section9/Theorem9b.lean#L458)) | none is given; Theorem 7c is the only result in this range | the mean value of the sum of the squares of the sizes | Theorem 7c is about the components that are trees | E23 |
| Section 9, the components that survive ([`tendsto_prob_survive`](../../Erdos1960/Section9/Theorem9c.lean#L28)) | Theorem 2c | the mean numbers of all other components with at most `n/2` points | Theorem 2c is about the trees of one order | E23 |
| Theorem 10, the tail ([`prob_deg_outside_le`](../../Erdos1960/Section10/Theorem10.lean#L729)) | the sum of the Poisson probabilities | the generating function of the degree is at most that of the Poisson distribution | the approximation fails for `N` of the order `n^{3/2}` | E21 |
| Section 10, `Ch > n/k` ([`tendsto_prob_chromaticNumber_dense`](../../Erdos1960/Section10/Remarks.lean#L396)) | `f ≥ n/h` and `f ≤ k` | the case `h = n/k` is excluded by a mean value | the two inequalities give only `Ch ≥ n/k` | E23 |
| Section 10, topological complete graphs of order `4` ([`topological_four_threshold`](../../Erdos1960/Section10/Remarks.lean#L456)) | Theorem 8a | Theorem 5e below `n/2`, cycles with two crossing diagonals above | Theorem 8a is false, and would not give the half below `n/2` | E17, E23 |

## 8. What each result depends on

The results that use a cited result of Section 2, by [`scripts/Audit.lean`](../../scripts/Audit.lean), which
prints this table for every result of the paper. The others use none. "Rényi, trees" is [14], "Rényi, connected
graphs" is [15].

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| (6), connectedness | [`equation6`](../../Erdos1960/Section2/Theorem2c.lean#L148), [`isRegularSharpThreshold_connected`](../../Erdos1960/Section2/Theorem2c.lean#L198) | Cayley |
| Section 1, trees of order 3 and 4 | [`tendsto_prob_tree_three`](../../Erdos1960/Section2/Theorem2a.lean#L266), [`tendsto_prob_tree_four`](../../Erdos1960/Section2/Theorem2a.lean#L278) | Cayley |
| Section 1, the number of edges that forces a saturated even subgraph | [`compulsory_even_le`](../../Erdos1960/Section1/Compulsory.lean#L207) | Kővári, Sós, Turán |
| Section 2, all trees of order `k` | [`tendsto_prob_treeSubgraphCount`](../../Erdos1960/Section2/Theorem2a.lean#L173), [`isRegularThreshold_containsTree`](../../Erdos1960/Section2/Theorem2a.lean#L238) | Cayley |
| Theorem 2a | [`theorem2a`](../../Erdos1960/Section2/Theorem2a.lean#L38) | Cayley |
| (2.16) | [`equation2_16`](../../Erdos1960/Section2/Moments.lean#L500) | Cayley |
| (2.17) | [`equation2_17`](../../Erdos1960/Section2/Moments.lean#L788) | Cayley |
| (2.18) | [`equation2_18`](../../Erdos1960/Section2/Moments.lean#L600) | Cayley |
| Section 2, the greatest mean number | [`tendsto_of_isMax`](../../Erdos1960/Section2/Maximum.lean#L219) | Cayley |
| Section 2, the mean numbers | [`mean_treeCount_isEquivalent`](../../Erdos1960/Section2/Theorem2b.lean#L49) | Cayley |
| (2.26) | [`equation2_26`](../../Erdos1960/Section2/Theorem2b.lean#L101) | Cayley, Jordan |
| (2.29) | [`equation2_29`](../../Erdos1960/Section2/Theorem2b.lean#L521) | Cayley, Jordan |
| Theorem 2b | [`tendsto_variance_treeCount`](../../Erdos1960/Section2/Theorem2b.lean#L474) | Cayley |
| Theorem 2b | [`theorem2b`](../../Erdos1960/Section2/Theorem2b.lean#L559), [`theorem2b_sparse`](../../Erdos1960/Section2/Theorem2b.lean#L606), [`theorem2b_dense`](../../Erdos1960/Section2/Theorem2b.lean#L642), [`theorem2b_linear`](../../Erdos1960/Section2/Theorem2b.lean#L671) | Cayley, Jordan |
| Theorem 2c | [`tendsto_mean_treeCount_2c`](../../Erdos1960/Section2/Theorem2c.lean#L113), [`tendsto_mean_choose_treeCount_2c`](../../Erdos1960/Section2/Theorem2c.lean#L122), [`theorem2c`](../../Erdos1960/Section2/Theorem2c.lean#L135) | Cayley |
| (3.11) | [`equation3_11`](../../Erdos1960/Section3/Moments.lean#L246) | Rényi, connected graphs |
| (3.13) | [`equation3_13`](../../Erdos1960/Section3/Moments.lean#L305), [`equation3_13_limit`](../../Erdos1960/Section3/Moments.lean#L361) | Rényi, connected graphs |
| (3.14) | [`equation3_14`](../../Erdos1960/Section3/Moments.lean#L420) | Rényi, connected graphs |
| Theorem 3c | [`theorem3c`](../../Erdos1960/Section3/Theorem3.lean#L405) | Rényi, connected graphs |
| (4.10) | [`equation4_10`](../../Erdos1960/Section4/Theorem4b.lean#L133) | Cayley |
| (4.11) | [`equation4_11`](../../Erdos1960/Section4/Theorem4b.lean#L189) | Cayley |
| (4.12) | [`equation4_12`](../../Erdos1960/Section4/Theorem4b.lean#L225) | Cayley |
| (4.13) | [`equation4_13`](../../Erdos1960/Section4/Theorem4b.lean#L236) | Cayley |
| (4.15) | [`equation4_15`](../../Erdos1960/Section4/Theorem4b.lean#L460) | Cayley |
| (4.16) | [`equation4_16`](../../Erdos1960/Section4/Theorem4b.lean#L544) | Cayley |
| (4.18) | [`equation4_18`](../../Erdos1960/Section4/Theorem4b.lean#L590) | Cayley |
| Theorem 4b | [`theorem4b`](../../Erdos1960/Section4/Theorem4b.lean#L638) | Cayley |
| Theorem 4c | [`theorem4c`](../../Erdos1960/Section4/Theorem4d.lean#L32) | Cayley |
| Theorem 4d | [`variance_treePoints_isBigO`](../../Erdos1960/Section4/Theorem4d.lean#L235), [`theorem4d`](../../Erdos1960/Section4/Theorem4d.lean#L249) | Cayley |
| (4.22) | [`equation4_22`](../../Erdos1960/Section4/Theorem4d.lean#L288) | Cayley |
| Theorem 4e | [`theorem4e_points`](../../Erdos1960/Section4/Theorem4d.lean#L455), [`theorem4e_trees`](../../Erdos1960/Section4/Theorem4d.lean#L515) | Cayley |
| Section 5, the points outside trees at `n/2` | [`tendsto_sub_mean_treePoints`](../../Erdos1960/Section5/Theorem5a.lean#L606) | Rényi, connected graphs |
| Theorem 5d | [`theorem5d`](../../Erdos1960/Section5/Theorem5d.lean#L132), [`mean_unicyclicPoints_isEquivalent`](../../Erdos1960/Section5/Theorem5d.lean#L190), [`theorem5d_critical`](../../Erdos1960/Section5/Theorem5d.lean#L279) | Cayley, Rényi, connected graphs |
| Section 5, the remark after Theorem 5d | [`unicyclicSeries_isEquivalent`](../../Erdos1960/Section5/Theorem5d.lean#L287) | Rényi, connected graphs |
| Theorem 5e | [`tendsto_prob_large_not_isTree`](../../Erdos1960/Section5/Theorem5d.lean#L457), [`theorem5e`](../../Erdos1960/Section5/Theorem5d.lean#L465) | Cayley |
| Section 6, the number of independent cycles | [`cyclomaticNumber_graphs`](../../Erdos1960/Section6/Theorem6.lean#L109) | Berge |
| Theorem 6 | [`theorem6_critical_fails`](../../Erdos1960/Section6/Theorem6.lean#L1000), [`theorem6_supercritical`](../../Erdos1960/Section6/Theorem6.lean#L816) | Cayley, Rényi, trees |
| (6.8) | [`equation6_8_trees`](../../Erdos1960/Section6/Theorem6.lean#L469), [`equation6_8`](../../Erdos1960/Section6/Theorem6.lean#L489), [`theorem6_second_proof`](../../Erdos1960/Section6/Theorem6.lean#L517) | Cayley, Rényi, trees |
| (6.10) | [`equation6_10`](../../Erdos1960/Section6/Theorem6.lean#L650) | Cayley |
| (6.11) | [`equation6_11`](../../Erdos1960/Section6/Theorem6.lean#L769) | Cayley, Rényi, trees |
| (6.13) | [`equation6_13`](../../Erdos1960/Section6/Theorem6.lean#L840) | Cayley, Rényi, trees |
| (6.15) | [`variance_components_isLittleO`](../../Erdos1960/Section6/Theorem6.lean#L1221) | Cayley |
| (6.15) | [`equation6_15`](../../Erdos1960/Section6/Theorem6.lean#L1276) | Cayley, Rényi, trees |
| (7.5) | [`equation7_5`](../../Erdos1960/Section7/Theorem7a.lean#L54) | Cayley |
| (7.6) | [`equation7_6`](../../Erdos1960/Section7/Theorem7a.lean#L67) | Cayley |
| (7.7) | [`equation7_7`](../../Erdos1960/Section7/Theorem7a.lean#L130) | Cayley |
| (7.8) | [`equation7_8`](../../Erdos1960/Section7/Theorem7a.lean#L150) | Cayley |
| (7.9) | [`equation7_9`](../../Erdos1960/Section7/Theorem7a.lean#L230) | Cayley |
| (7.10) | [`equation7_10`](../../Erdos1960/Section7/Theorem7a.lean#L269) | Cayley |
| Theorem 7a | [`theorem7a_upper`](../../Erdos1960/Section7/Theorem7a.lean#L325), [`theorem7a_lower`](../../Erdos1960/Section7/Theorem7a.lean#L351), [`theorem7a_of_isBigO`](../../Erdos1960/Section7/Theorem7a.lean#L383) | Cayley |
| Section 7, the greatest component below `n/2` | [`greatestTree_eq_greatestComponent`](../../Erdos1960/Section7/Theorem7a.lean#L411) | Cayley |
| Theorem 7b | [`theorem7b`](../../Erdos1960/Section7/Theorem7a.lean#L484), [`theorem7b_from`](../../Erdos1960/Section7/Theorem7a.lean#L498), [`theorem7b_of_tendsto`](../../Erdos1960/Section7/Theorem7a.lean#L546), [`theorem7b_from_of_tendsto`](../../Erdos1960/Section7/Theorem7a.lean#L561) | Cayley |
| Corollary 7b | [`corollary7b`](../../Erdos1960/Section7/Theorem7a.lean#L514), [`corollary7b_of_tendsto`](../../Erdos1960/Section7/Theorem7a.lean#L577) | Cayley |
| (7.13) | [`equation7_13_eq`](../../Erdos1960/Section7/Theorem7c.lean#L28), [`equation7_13`](../../Erdos1960/Section7/Theorem7c.lean#L38) | Cayley |
| (7.14) | [`equation7_14_sum`](../../Erdos1960/Section7/Theorem7c.lean#L157), [`equation7_14`](../../Erdos1960/Section7/Theorem7c.lean#L200) | Cayley |
| Theorem 7c | [`theorem7c_upper`](../../Erdos1960/Section7/Theorem7c.lean#L214), [`mean_variance_treeCountFrom`](../../Erdos1960/Section7/Theorem7c.lean#L275), [`theorem7c_lower`](../../Erdos1960/Section7/Theorem7c.lean#L312) | Cayley |
| Theorem 7d | [`theorem7d`](../../Erdos1960/Section7/Theorem7c.lean#L463), [`tendsto_mean_choose_treeCountFrom`](../../Erdos1960/Section7/Theorem7c.lean#L473) | Cayley |
| Section 8, more edges than points | [`tendsto_prob_excess_arbitrary`](../../Erdos1960/Section8/Theorem8a.lean#L482), [`liminf_prob_excess_critical`](../../Erdos1960/Section8/Theorem8a.lean#L119) | Cayley |
| the remark after Theorem 8a | [`tendsto_prob_diagonalCycles`](../../Erdos1960/Section8/Theorem8a.lean#L423) | Cayley |
| Theorem 8b | [`theorem8b_planar`](../../Erdos1960/Section8/Theorem8b.lean#L190) | Cayley |
| Section 8, planarity near `n/2` | [`tendsto_prob_isPlanar_zero`](../../Erdos1960/Section8/Theorem8b.lean#L323), [`liminf_prob_not_isPlanar_pos`](../../Erdos1960/Section8/Theorem8b.lean#L337) | Cayley |
| Section 9, components with one cycle | [`tendsto_prob_small_unicyclicPoints`](../../Erdos1960/Section9/Theorem9a.lean#L479) | Rényi, connected graphs |
| (9.5) | [`equation9_5_trees`](../../Erdos1960/Section9/Theorem9a.lean#L679) | Cayley, Jordan |
| (9.5) | [`equation9_5`](../../Erdos1960/Section9/Theorem9a.lean#L726) | Cayley, Rényi, connected graphs, Jordan |
| (9.6) | [`equation9_6`](../../Erdos1960/Section9/Theorem9a.lean#L874) | Cayley, Rényi, connected graphs, Jordan |
| Theorem 9a | [`theorem9a`](../../Erdos1960/Section9/Theorem9a.lean#L1233) | Cayley, Rényi, connected graphs, Jordan |
| Theorem 9b | [`theorem9b`](../../Erdos1960/Section9/Theorem9b.lean#L64) | Cayley, Rényi, connected graphs, Jordan |
| Section 9, the structure above `n/2` | [`almost_all_points`](../../Erdos1960/Section9/Theorem9b.lean#L284) | Cayley, Rényi, connected graphs, Jordan |
| Section 9, the number of trees of order `k` | [`treeCount_law_of_large_numbers`](../../Erdos1960/Section9/Theorem9b.lean#L394) | Cayley, Jordan |
| Section 9, the greatest component | [`greatestComponent_subcritical`](../../Erdos1960/Section9/Theorem9b.lean#L411), [`greatestComponent_critical`](../../Erdos1960/Section9/Theorem9b.lean#L458) | Cayley |
| Section 9, the last components | [`tendsto_prob_survive`](../../Erdos1960/Section9/Theorem9c.lean#L28), [`tendsto_prob_connected`](../../Erdos1960/Section9/Theorem9c.lean#L68) | Cayley |
| Section 10, the complementary graph | [`missing_giant`](../../Erdos1960/Section10/Remarks.lean#L113), [`missing_giant_size`](../../Erdos1960/Section10/Remarks.lean#L141) | Cayley, Rényi, connected graphs, Jordan |
| Section 10, the complementary graph | [`no_missing_giant`](../../Erdos1960/Section10/Remarks.lean#L151) | Cayley |
| Section 10, the chromatic number below `n/2` | [`tendsto_prob_chromaticNumber_le_three`](../../Erdos1960/Section10/Remarks.lean#L302) | Cayley |
| Section 10, topological complete graphs of order 4 | [`topological_four_threshold`](../../Erdos1960/Section10/Remarks.lean#L456) | Cayley |

The route check, [`scripts/route_check.py`](../../scripts/route_check.py), compares the earlier results that each
proof uses with those that the paper's proof uses ([`paper_routes.tsv`](paper_routes.tsv)). Every difference is
recorded with its reason in [`route_differences.tsv`](route_differences.tsv): the departures of Section 7, uses
that the paper leaves implicit, and results that it cites only in passing.

## 9. Not formalized

- The questions that the paper's Section 10 leaves open: the chromatic number for `N ~ cn` with `c > 1/2`, the
  order of magnitude of `N` at which the random graph has a Hamilton line or a factor of degree `1`, and the
  threshold of topological complete graphs of order greater than `4`. Section 10 of this report names later
  works on each.
- Remarks without a precise statement: that the three models of the introduction make no essential
  difference in most problems (p. 20), and the comparison with the growth of real networks (p. 19 and
  p. 20).
- The drawings of the figures. The functions that they show are formalized.
- The citations that only give context (Section 2).

## 10. The paper in the literature

Searched on December 21 and 22, 2026: the web, Crossref, arXiv, OpenAlex, the Archive of Formal Proofs, GitHub, the Palomar
registry, the public archive of the Lean Zulip and Mathlib. From the large literature on random graphs this section keeps the works that prove, correct, refine or answer a
named statement of the paper. A work marked *abstract* was read in its abstract only. The monographs on
random graphs were not consulted. `Γ_{n,N}` is the paper's model, `G(n,p)` the one with independent edges.

### Before the paper

- P. Erdős and A. Rényi, *On random graphs I*, Publ. Math. Debrecen 6 (1959), 290-297
  ([doi](https://doi.org/10.5486/pmd.1959.6.3-4.12)), published: the limit law of connectedness (6), which the
  paper quotes and generalizes in Theorem 2c. Known here from the paper's account.
- T. L. Austin, R. E. Fagen, W. F. Penney and J. Riordan, *The number of components in random linear
  graphs*, Ann. Math. Statist. 30 (1959), 747-754 ([doi](https://doi.org/10.1214/aoms/1177706204)),
  published: random graphs in which parallel edges are allowed, by exact formulas and generating functions.
  Known here from the paper's account.
- The results that the proofs use are in Section 2.

### Concurrent work

- E. N. Gilbert, *Random graphs*, Ann. Math. Statist. 30 (1959), 1141-1144
  ([doi](https://doi.org/10.1214/aoms/1177706098)), published in the month in which the paper was received. The
  paper describes the model `G(n,p)` as a third point of view (p. 20) and does not cite it. The authors'
  summary of 1961 (below) cites it for this model (p. 343, footnote 1). The article itself could not be opened.

### Since the paper

Corrections of the paper:

| Statement | Correction | E-item |
| --- | --- | --- |
| Theorem 2b | A. D. Barbour, *Poisson convergence and random graphs*, Math. Proc. Cambridge Philos. Soc. 92 (1982), 349-359 ([doi](https://doi.org/10.1017/S0305004100059995)), published, p. 351, for `G(n,p)`: the proof is not correct, and the conclusion fails for a constant mean degree other than `1`. B. Pittel (1990, *abstract*; reference below): the joint normal limit in both models for `N ~ cn`, with covariances that depend on the model. S. Janson, *Asymptotic normality in random graphs with given vertex degrees*, Random Structures Algorithms 56 (2020), 1070-1116 ([arXiv:1812.08063](https://arxiv.org/abs/1812.08063)), published, read in the arXiv version, Example 12.3: the covariances for both models | E8 |
| The greatest component for `N ~ n/2`, Section 9 (p. 52) | B. Bollobás, *The evolution of random graphs*, Trans. Amer. Math. Soc. 286 (1984), 257-274 ([doi](https://doi.org/10.1090/S0002-9947-1984-0756039-5)), published, pp. 257 and 258: the order `n^{2/3}` does not hold in the whole range | E10 |
| The greatest component at `n/2`, Section 9 (p. 52) | A. Nachmias and Y. Peres, *The critical random graph, with martingales*, Israel J. Math. 176 (2010), 29-41 ([arXiv:math/0512201](https://arxiv.org/abs/math/0512201)), published, read in the arXiv version, p. 1: the paper's argument gives only the lower bound; the upper bound was proved by Bollobás (1984) and Łuczak (1990) | E23 |
| Theorem 8a, and the step of the proof of Theorem 8b that uses it | T. Łuczak and J. C. Wierman, *The chromatic number of random graphs at the double-jump threshold*, Combinatorica 9 (1989), 39-49 ([doi](https://doi.org/10.1007/BF02122682)), published: a mistake in the paper's proof, and almost surely no cycle with a diagonal at `n/2`. Known here from the accounts of Łuczak, Pittel and Wierman (1994, p. 723), of Łuczak (1991, p. 424), and of A. Frieze and M. Krivelevich, *On the non-planarity of a random subgraph*, Combin. Probab. Comput. 22 (2013), 722-732 ([arXiv:1205.6240](https://arxiv.org/abs/1205.6240)), by which it also obtains the nonplanarity of Theorem 8b by other means. T. Łuczak, B. Pittel and J. C. Wierman, *The structure of a random graph at the point of the phase transition*, Trans. Amer. Math. Soc. 341 (1994), 721-748 ([doi](https://doi.org/10.1090/S0002-9947-1994-1138950-5)), published | E17, E18 |
| The remark after Theorem 8a | T. Łuczak, *Cycles in a random graph near the critical point*, Random Structures Algorithms 2 (1991), 421-439 ([doi](https://doi.org/10.1002/rsa.3240020405)), published, Theorem 5: the range in which cycles with a diagonal appear. P. Flajolet, D. E. Knuth and B. Pittel, *The first cycles in an evolving graph*, Discrete Math. 75 (1989), 167-215 ([doi](https://doi.org/10.1016/0012-365X(89)90087-3)), published, read in the [report version](https://hal.inria.fr/inria-00075666): the remark fails at `N = n/2 + n^{2/3}` | E17 |
| Planarity near `n/2` | Flajolet, Knuth and Pittel (1989), Corollary 8: the limit of the probability that the graph is not planar is less than `1`, which the paper leaves open. Łuczak, Pittel and Wierman (1994): `Γ_{n,N}` is almost surely not planar if and only if `(N - n/2) n^{-2/3} → ∞`. S. Janson, D. E. Knuth, T. Łuczak and B. Pittel, *The birth of the giant component*, Random Structures Algorithms 4 (1993), 233-358 ([arXiv:math/9310236](https://arxiv.org/abs/math/9310236)), published: the remark on p. 52 stands in a section with a technical error, and was proved later by V. E. Stepanov, *On some features of the structure of a random graph near a critical point*, Theory Probab. Appl. 32 (1988), 573-594 ([doi](https://doi.org/10.1137/1132091)); the limit at `n/2` lies between `0.000229` and `0.012926` (Theorem 8) | E18 |

Three of the corrected constants and laws agree with published results that do not mention the paper's
values: the factor `e^{-k³/6n²}` of (3.14), the constant of (5.10) and the limit law of Theorem 7d follow from
S. Janson and J. Spencer, *A point process describing the component sizes in the critical window of the
random graph evolution*, Combin. Probab. Comput. 16 (2007), 631-658
([arXiv:math/0505529](https://arxiv.org/abs/math/0505529)), published, read in the arXiv version, whose theorems
are for `G(n,p)`, after the change of the model. The constant `1/6` of (5.5) is due to Flajolet, Knuth and Pittel (1989), as quoted by
M. Noy, V. Rasendrahasina, V. Ravelomanana and J. Rué, *Cycles of given lengths in unicyclic components in
sparse random graphs*, Adv. in Appl. Math. 125 (2021), 102162 ([arXiv:2003.03552](https://arxiv.org/abs/2003.03552)),
published, read in the arXiv version, p. 2, who add limit laws. No published correction was found of (1.3), of the order of the error in (2.13) to (2.18), of
Theorem 2a for `k = 2`, of `α(c)` in Theorems 7a and 7b, or of the constants in (8.4) and (8.5).
For the corollary of Theorem 7b, Bollobás (1984, Theorem 12) has a constant `c` and integer orders, which are
the hypotheses that E13 and E15 ask for, without a remark on the difference.

The authors' summary, *On the evolution of random graphs*, Bull. Inst. Internat. Statist. 38 (1961), 343-347
([pdf](https://static.renyi.hu/~p_erdos/1961-15.pdf)), published, gives the range in which trees of order `k`
appear for `k ≥ 3` only, without a remark on `k = 2` (E6), and repeats Theorem 2b with a variance equal
to the mean, on the single condition that the mean tends to infinity (p. 345; E8).

Two differences with these works come from the model or the quantity. Barbour's exception, that Theorem 2b
holds for the mean degree `1`, belongs to `G(n,p)`: in `Γ_{n,N}` the ratio of variance and mean is
`1 - 2 m_k(1)` there. And the mean `(log n)/6` that Noy and coauthors quote counts only the cycles that are the unique
cycle of their component, while (5.2) counts all cycles.

Extensions and answers:

- The factor of degree `1`, a question of Section 10 (p. 60). P. Erdős and A. Rényi, *On the existence of a factor of degree one of a
  connected random graph*, Acta Math. Acad. Sci. Hungar. 17 (1966), 359-368
  ([doi](https://doi.org/10.1007/BF01894879)), published; the article was not read.
- The Hamilton line, a question of Section 10 (p. 60). L. Pósa, *Hamiltonian circuits in random graphs*, Discrete Math. 14 (1976),
  359-364 ([doi](https://doi.org/10.1016/0012-365X(76)90068-6)), published: a multiple of `n log n` edges
  suffices. J. Komlós and E. Szemerédi, *Limit distribution for the existence of hamiltonian cycles in a random
  graph*, Discrete Math. 43 (1983), 55-63 ([doi](https://doi.org/10.1016/0012-365X(83)90021-3)), published: with
  `(n/2)(log n + log log n + c)` edges the limit of the probability is `e^{-e^{-c}}`. Known here from
  A. Frieze, *Hamilton cycles in random graphs: a bibliography*
  ([arXiv:1901.07139](https://arxiv.org/abs/1901.07139)), preprint, which quotes the paper's question and gives its
  history.
- The chromatic number for `N ~ cn`, a question of Section 10 (p. 59). D. Achlioptas and A. Naor, *The two possible values of the chromatic
  number of a random graph*, Ann. of Math. 162 (2005), 1335-1351
  ([doi](https://doi.org/10.4007/annals.2005.162.1335)), published, *abstract*: in `G(n, d/n)` it is almost surely
  `k` or `k + 1`, where `k` is the least integer with `d < 2k log k`.
- M. Noy, V. Ravelomanana and J. Rué, *On the probability of planarity of a random graph near the critical
  point*, Proc. Amer. Math. Soc. 143 (2015), 925-936 ([arXiv:1204.3376](https://arxiv.org/abs/1204.3376)),
  published: the limiting probability of planarity at `N = n/2 (1 + λ n^{-1/3})`, about `0.99780` for `λ = 0`. The
  paper says of its complement that "we cannot calculate its value" (p. 52).
- M. Ajtai, J. Komlós and E. Szemerédi, *Topological complete subgraphs in random graphs*, Studia Sci. Math.
  Hungar. 14 (1979), 293-297 ([doi](https://doi.org/10.7282/t3-wpp4-ww63)), published: the threshold of a
  topological complete graph of any fixed order `k ≥ 4` is `p = 1/n`, for independent edges, which answers a question of Section 10.
- D. J. Aldous, *Brownian excursions, critical random graphs and the multiplicative coalescent*, Ann. Probab.
  25 (1997), 812-854 ([doi](https://doi.org/10.1214/aop/1024404421)), published, *abstract*: the joint limit law
  of the sizes of the greatest components of `G(n,p)` at `p = 1/n + t n^{-4/3}`, divided by `n^{2/3}`.
- T. Łuczak, *Component behavior near the critical point of the random graph process*, Random Structures
  Algorithms 1 (1990), 287-310 ([doi](https://doi.org/10.1002/rsa.3240010305)), published, *abstract*: the sizes
  of the greatest components when `|N - n/2|` is of greater order than `n^{2/3}`.
- B. Pittel, *On tree census and the giant component in sparse random graphs*, Random Structures Algorithms 1
  (1990), 311-342 ([doi](https://doi.org/10.1002/rsa.3240010306)), published, *abstract*: the joint normal limit
  of the numbers of isolated trees, and a normal limit for the size of the giant component.
- A. D. Barbour, M. Karoński and A. Ruciński, *A central limit theorem for decomposable random variables with
  applications to random graphs*, J. Combin. Theory Ser. B 47 (1989), 125-145
  ([doi](https://doi.org/10.1016/0095-8956(89)90014-2)), published: the normal limit of the number of isolated
  trees of a given order in `G(n,p)`, with the true variance and a rate.
- L. Takács, *On the limit distribution of the number of cycles in a random graph*, J. Appl. Probab. 25A (1988),
  359-376 ([doi](https://doi.org/10.1017/S0021900200040481)), published, *abstract*: the counterpart of
  Theorem 5b in `G(n,p)`.
- M. Krivelevich and B. Sudakov, *The phase transition in random graphs: a simple proof*, Random Structures
  Algorithms 43 (2013), 131-138 ([arXiv:1201.6529](https://arxiv.org/abs/1201.6529)), published, *abstract*: a
  short proof of the change at `p = 1/n`.
- B. Bollobás, *Threshold functions for small subgraphs*, Math. Proc. Cambridge Philos. Soc. 90 (1981), 197-206
  ([doi](https://doi.org/10.1017/S0305004100058655)), published, *abstract*: the threshold of Theorem 1 for an
  arbitrary given graph, balanced or not.

### Formalizations

No formalization of the paper was found. The following cover neighbouring results. None was used, and they
were surveyed from their public descriptions.

- Isabelle/HOL, L. Hupel, [Properties of Random Graphs: Subgraph
  Containment](https://www.isa-afp.org/entries/Random_Graph_Subgraph_Threshold.html) (2014): the threshold for
  containing a given subgraph in `G(n,p)`, the counterpart of Theorem 1.
- Lean, [jtraverso/random-graph-thresholds](https://github.com/jtraverso/random-graph-thresholds) (2026): the
  threshold of connectedness in `G(n,p)`, and Pósa's theorem on Hamilton cycles; the limit law (6) is not in
  its description.
- Lean, [jtraverso/komlos-szemeredi-hamiltonicity](https://github.com/jtraverso/komlos-szemeredi-hamiltonicity)
  (2026): the sharp threshold of a Hamilton cycle in `G(n,p)`.
- Lean, [pmaronow/q-colorability-palomar](https://github.com/pmaronow/q-colorability-palomar) (2026): the threshold of
  colourability with `q ≥ 3` colours, in the paper's model with `N = ⌊cn⌋` and in `G(n, d/n)`.
- Lean, Mathlib: the definition of `G(n,p)`; the paper's model is not there.
- Lean, [jtraverso/matrix-tree](https://github.com/jtraverso/matrix-tree) (2026): Cayley's formula from the
  matrix-tree theorem.
- Lean,
  [mitchell-horner/ErdosStoneSimonovitsKovariSosTuran](https://github.com/mitchell-horner/ErdosStoneSimonovitsKovariSosTuran)
  (2024): the theorem of Kővári, Sós and Turán.
- Lean, [ZihuiBai/planar-graph-theory-lean](https://github.com/ZihuiBai/planar-graph-theory-lean): planar
  graphs by rotation systems, with Kuratowski's theorem.

## 11. What's next

### Open directions

- **The numbers of diagonals of the cycles above `n/2`.** When `(N - n/2)⁴/n³ → a`, the proof of Łuczak (1991,
  Theorem 5) finds the diagonals among the edges of the kernel (the core with its points of degree `2`
  suppressed) that have no inner point. There is none with a probability that tends to `e^{-32a}`. With the
  theorem of R. W. Robinson and N. C. Wormald, *Hamilton cycles containing randomly selected edges in random
  regular graphs*, Random Structures Algorithms 19 (2001), 128-147 ([doi](https://doi.org/10.1002/rsa.1024),
  Theorem 3(i)), a cycle with exactly `d ≥ 1` diagonals should exist with a probability that tends to that of a
  Poisson variable with mean `32a` being at least `d`. How the cycles are divided by their numbers of diagonals
  was not found in the literature. Above this scale the cycles exist for every `d` ([`tendsto_prob_diagonalCycles`](../../Erdos1960/Section8/Theorem8a.lean#L423)).
- **A rate in Theorem 2b.** The recursion for the central moments is exact for each `n`. Combined with
  bounds of the finite differences of the mean numbers it should give the order of the error in the
  uniform model. For independent edges and fixed `k ≥ 2`, Barbour (1982, Theorem 3) has the order
  of the reciprocal of the standard deviation.
- **The law of Theorem 7d as a function of `μ`.** The binomial moments are explicit integrals. They give the
  behaviour for large `μ`: the second one is of smaller order than the mean, so that the limit of the probability of a tree of order at least
  `μ n^{2/3}` is asymptotic to the limit of the mean number, that is, to `√(2/π) μ^{-9/2} e^{-μ³/6}`. A closed
  formula, and the behaviour for small `μ`, were not found in the literature. For the greatest component,
  B. Pittel, *On the largest component of the random graph at a nearcritical stage*, J. Combin. Theory Ser. B 82
  (2001), 237-269 ([doi](https://doi.org/10.1006/jctb.2000.2033)), has an integral formula and both tails; known
  here from later papers, one of which corrects a constant (M. I. Roberts,
  [arXiv:1610.05485](https://arxiv.org/abs/1610.05485)). Such a statement would complete the theorem.

### Simpler proofs

| Result | The paper's argument | A simpler one | Checked |
| --- | --- | --- | --- |
| Section 1, two adjacent edges | the asymptotic value of a binomial coefficient | the union bound: there are at most `n³/2` pairs of adjacent edges, each with probability at most `(N/M)²` | on paper |
| Lemma 1 | generating functions, with uniform convergence of the moments | the inequalities of Bonferroni, which need the convergence for each order only | in Lean, [`tendsto_prob_poisson`](../../Erdos1960/Section2/Lemma1.lean#L281) |
| Theorems 2a, 2c | Lemma 1 with the uniform bound (2.17) | the same form of Lemma 1; no uniformity is needed | on paper |
| Theorem 2b | the expansion of `(τ_k - M)^r` | a recursion for the central moments, which treats all ranges of `N` and all `k` at once | in Lean, [`tendsto_treeCentralMoment`](../../Erdos1960/Section2/CentralMoments.lean#L324) |
| Theorem 4b for `c > 1/2` | the sums (4.15) and (4.16) with their errors | dominated convergence, with the bound `C k^{-5/2} n` of the mean number of trees of order `k` | on paper |
| (4.18), Theorem 4c | (2.18) for all orders | the mean number of points in components with cycles, from the exploration of a component | on paper |
| (6.2) for `N ≤ n/2` | (6.5) and (5.2) | the paths between two points are counted: each step joins two points of one component with a probability bounded by a geometric sum | in Lean, [`mean_components_sub_le_log`](../../Erdos1960/Section6/Theorem6.lean#L264) |
| Theorem 9a | the number `ν_n` of the new edges inside `𝓗`, with its lower bound (9.6), and a count of the choices of these edges | the probability that no new edge joins the two parts of a division is bounded directly, by the exact formula | on paper |
| Section 10, a cycle of odd order | the sieve, as in Theorem 5b | Chebyshev's inequality for the cycles of the orders `3, 5, …, 2m + 1` | in Lean, [`Remarks.tendsto_prob_no_odd_cycle_of_chebyshev`](../../Erdos1960/Section10/OddCycles.lean#L291) |

### The formalization

- [`Erdos1960/Basic/`](../../Erdos1960/Basic) holds material for Mathlib: convergence of laws on `ℕ` from
  binomial moments (probability), balanced graphs with given numbers of points and edges (combinatorics),
  minors, contraction and subdivisions of graphs. None of it depends on the paper's library.
- The enumeration of labelled forests, trees and connected graphs with one cycle, and the tree function, are in
  the package [GraphEnumeration](https://github.com/vltanh/lean4-graph-enumeration), which other formalizations
  can require.
- The planar graphs of Section 8 and the exploration of a component in [`Erdos1960/Model/`](../../Erdos1960/Model) could serve other
  papers on random graphs, and would then move to the library of the hub.
- [`Erdos1960/External/`](../../Erdos1960/External) can serve other formalizations that cite Cayley, Rényi's
  papers on trees and connected graphs, or Kővári, Sós and Turán.
