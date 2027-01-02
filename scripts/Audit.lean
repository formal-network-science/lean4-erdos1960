module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Erdos1960/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, and every
-- module of the libraries this repository requires, but no Challenge, which holds a copy of the
-- paper's definitions under the library's names. Generate the lines of this repository with
--   { find Erdos1960 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.EdgeIndicators
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Order.LargestSubset
import all NetworkScience.ForMathlib.Probability.Bernstein
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.MarkovPath
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all NetSciRandomGraphs
import all ContinuumTheory
import all ContinuumTheory.Arc.Basic
import all ContinuumTheory.Arc.Characterization
import all ContinuumTheory.Arc.Circle
import all ContinuumTheory.Arc.CollapseGaps
import all ContinuumTheory.Arc.Concat
import all ContinuumTheory.Arc.Defs
import all ContinuumTheory.Arc.Matching
import all ContinuumTheory.Arc.OfPath
import all ContinuumTheory.Arc.OrderIso
import all ContinuumTheory.Arc.Subtype
import all ContinuumTheory.Continuum.BoundaryBumping
import all ContinuumTheory.Continuum.ClosedComponent
import all ContinuumTheory.Continuum.CompactQuotient
import all ContinuumTheory.Continuum.Condensed
import all ContinuumTheory.Continuum.CutPoint
import all ContinuumTheory.Continuum.Defs
import all ContinuumTheory.Continuum.NestedIntersection
import all ContinuumTheory.Continuum.SelfSimilar
import all ContinuumTheory.Continuum.Semicontinuum
import all ContinuumTheory.Curve.ArcConnected
import all ContinuumTheory.Curve.Defs
import all ContinuumTheory.Curve.FiniteComponents
import all ContinuumTheory.Curve.LocallyConnected
import all ContinuumTheory.Curve.OrderTwo
import all ContinuumTheory.Curve.Regular
import all ContinuumTheory.Curve.Segments
import all ContinuumTheory.Curve.TernaryDigits
import all ContinuumTheory.Dendrite.Arc
import all ContinuumTheory.Dendrite.ArcSystem
import all ContinuumTheory.Dendrite.Basic
import all ContinuumTheory.Dendrite.Circle
import all ContinuumTheory.Dendrite.Components
import all ContinuumTheory.Dendrite.Countable
import all ContinuumTheory.Dendrite.Defs
import all ContinuumTheory.Dendrite.DenseOnArcs
import all ContinuumTheory.Dendrite.Interval
import all ContinuumTheory.Dendrite.Limit
import all ContinuumTheory.Dendrite.LimitCircle
import all ContinuumTheory.Dendrite.LimitConnected
import all ContinuumTheory.Dendrite.LimitInterval
import all ContinuumTheory.Dendrite.LimitOrder
import all ContinuumTheory.Dendrite.LimitTreeCurve
import all ContinuumTheory.Dendrite.Order
import all ContinuumTheory.Dendrite.Pruning
import all ContinuumTheory.Dendrite.RareOrders
import all ContinuumTheory.Order.CantorBendixson
import all ContinuumTheory.Order.CantorRankOmega
import all ContinuumTheory.Order.Defs
import all ContinuumTheory.Order.DerivedSet
import all ContinuumTheory.Order.DerivedSetLocal
import all ContinuumTheory.Order.DerivedSetMap
import all ContinuumTheory.Order.FrontierModification
import all ContinuumTheory.Order.Genus
import all ContinuumTheory.Order.GenusBounds
import all ContinuumTheory.Order.LinearSet
import all ContinuumTheory.Order.PlaneFan
import all ContinuumTheory.Order.Semiregular
import all ContinuumTheory.Order.TypeCriteria
import all ContinuumTheory.PeanoContinuum.ArcConnected
import all ContinuumTheory.PeanoContinuum.HahnMazurkiewicz
import all ContinuumTheory.PeanoContinuum.LocallyPathConnected
import all ContinuumTheory.PeanoContinuum.PropertyS
import all ContinuumTheory.Plane.CompactLog
import all ContinuumTheory.Plane.ContinuousLog
import all ContinuumTheory.Plane.CountableDense
import all ContinuumTheory.Plane.Decomposition
import all ContinuumTheory.Plane.IncreasingExtension
import all ContinuumTheory.Plane.JaniszewskiSpace
import all ContinuumTheory.Plane.JordanCurve
import all ContinuumTheory.Plane.MiddleCells
import all ContinuumTheory.Plane.OnePointComplex
import all ContinuumTheory.Plane.Sphere.Access
import all ContinuumTheory.Plane.Sphere.CellPairing
import all ContinuumTheory.Plane.Sphere.Characterization
import all ContinuumTheory.Plane.Sphere.ClosedCurve
import all ContinuumTheory.Plane.Sphere.CrossCut
import all ContinuumTheory.Plane.Sphere.Refinement
import all ContinuumTheory.Plane.Sphere.Separation
import all ContinuumTheory.Plane.Sphere.Subdivision
import all ContinuumTheory.Plane.SphereSeparation
import all ContinuumTheory.Separation.Components
import all ContinuumTheory.Separation.Defs
import all ContinuumTheory.Separation.Subtype
import all ContinuumTheory.TopologicalGraph.ArcGraph
import all ContinuumTheory.TopologicalGraph.Classes
import all ContinuumTheory.TopologicalGraph.Defs
import all ContinuumTheory.TopologicalGraph.Order
import all ContinuumTheory.TopologicalGraph.Union
import all GraphEnumeration
import all GraphEnumeration.ForMathlib.PoissonNormal
import all GraphEnumeration.Forest.Rooted
import all GraphEnumeration.Tree.Cayley
import all GraphEnumeration.Tree.Distance
import all GraphEnumeration.Tree.GeneratingFunction
import all GraphEnumeration.TreeFunction.Basic
import all GraphEnumeration.Unicyclic.Asymptotic
import all GraphEnumeration.Unicyclic.Basic
import all Erdos1960.Basic.BalancedGraphs
import all Erdos1960.Basic.BinomialMoments
import all Erdos1960.Basic.Contraction
import all Erdos1960.Basic.FallingFactorial
import all Erdos1960.Basic.GraphModel
import all Erdos1960.Basic.OnePage
import all Erdos1960.Basic.RiemannSum
import all Erdos1960.Defs
import all Erdos1960.External.Berge1958.AddEdge
import all Erdos1960.External.Berge1958.Cyclomatic
import all Erdos1960.External.Cayley1889.Trees
import all Erdos1960.External.Dirac.TopologicalK4
import all Erdos1960.External.Jordan1939.Stirling
import all Erdos1960.External.KovariSosTuran1954.Bound
import all Erdos1960.External.Renyi1959Connected.Unicyclic
import all Erdos1960.External.Renyi1959Trees.Series
import all Erdos1960.Introduction.Remarks
import all Erdos1960.Introduction.Thresholds
import all Erdos1960.Model.Asymptotic
import all Erdos1960.Model.Binomial
import all Erdos1960.Model.Count
import all Erdos1960.Model.CycleEdges
import all Erdos1960.Model.Evolution
import all Erdos1960.Model.Exploration
import all Erdos1960.Model.Isolated
import all Erdos1960.Model.Prob
import all Erdos1960.Model.Reached
import all Erdos1960.Model.Subgraphs
import all Erdos1960.Section10.CrossingDiagonals
import all Erdos1960.Section10.IndependentSets
import all Erdos1960.Section10.OddCycles
import all Erdos1960.Section10.Remarks
import all Erdos1960.Section10.Theorem10
import all Erdos1960.Section10.Unicyclic
import all Erdos1960.Section1.ComponentSizes
import all Erdos1960.Section1.Compulsory
import all Erdos1960.Section1.Corollaries
import all Erdos1960.Section1.SmallN
import all Erdos1960.Section1.Subtrees
import all Erdos1960.Section1.Theorem1
import all Erdos1960.Section2.Bounds
import all Erdos1960.Section2.CentralMoments
import all Erdos1960.Section2.Conditions
import all Erdos1960.Section2.Connected
import all Erdos1960.Section2.DifferenceLimits
import all Erdos1960.Section2.Differences
import all Erdos1960.Section2.FactorialMoments
import all Erdos1960.Section2.IsolatedBound
import all Erdos1960.Section2.Lemma1
import all Erdos1960.Section2.Maximum
import all Erdos1960.Section2.MeanApproximation
import all Erdos1960.Section2.MeanDifferences
import all Erdos1960.Section2.MeanExtension
import all Erdos1960.Section2.MeanInterpolation
import all Erdos1960.Section2.MethodOfMoments
import all Erdos1960.Section2.MomentLimits
import all Erdos1960.Section2.MomentRecursion
import all Erdos1960.Section2.Moments
import all Erdos1960.Section2.Theorem2a
import all Erdos1960.Section2.Theorem2b
import all Erdos1960.Section2.Theorem2c
import all Erdos1960.Section2.TreeExponent
import all Erdos1960.Section2.TreeRecursion
import all Erdos1960.Section2.TreeTuples
import all Erdos1960.Section2.VarianceRatio
import all Erdos1960.Section3.Bounds
import all Erdos1960.Section3.Copies
import all Erdos1960.Section3.Exponent
import all Erdos1960.Section3.Isolated
import all Erdos1960.Section3.Limits
import all Erdos1960.Section3.Moments
import all Erdos1960.Section3.Overlap
import all Erdos1960.Section3.Regular
import all Erdos1960.Section3.Theorem3
import all Erdos1960.Section4.Series
import all Erdos1960.Section4.Theorem4a
import all Erdos1960.Section4.Theorem4b
import all Erdos1960.Section4.Theorem4d
import all Erdos1960.Section5.ComplexComponents
import all Erdos1960.Section5.Components
import all Erdos1960.Section5.CriticalCycles
import all Erdos1960.Section5.CriticalSum
import all Erdos1960.Section5.CycleBounds
import all Erdos1960.Section5.CycleMoments
import all Erdos1960.Section5.CyclePoints
import all Erdos1960.Section5.Cycles
import all Erdos1960.Section5.CycleSets
import all Erdos1960.Section5.SeriesLimit
import all Erdos1960.Section5.ShortCycles
import all Erdos1960.Section5.Subcycles
import all Erdos1960.Section5.Sums
import all Erdos1960.Section5.Theorem5a
import all Erdos1960.Section5.Theorem5d
import all Erdos1960.Section6.NewEdge
import all Erdos1960.Section6.Orders
import all Erdos1960.Section6.Paths
import all Erdos1960.Section6.Subcritical
import all Erdos1960.Section6.Theorem6
import all Erdos1960.Section6.TreeSeries
import all Erdos1960.Section6.Window
import all Erdos1960.Section7.Alpha
import all Erdos1960.Section7.Common
import all Erdos1960.Section7.Critical
import all Erdos1960.Section7.CriticalMoment
import all Erdos1960.Section7.LargeTrees
import all Erdos1960.Section7.LimitLaw
import all Erdos1960.Section7.LogOrders
import all Erdos1960.Section7.Poisson
import all Erdos1960.Section7.Tail
import all Erdos1960.Section7.Theorem7a
import all Erdos1960.Section7.Theorem7c
import all Erdos1960.Section7.Tuples
import all Erdos1960.Section7.Uniform
import all Erdos1960.Section8.CrossingCycle
import all Erdos1960.Section8.CrossingLimit
import all Erdos1960.Section8.CrossingMoments
import all Erdos1960.Section8.CrossingOverlap
import all Erdos1960.Section8.CrossingTriples
import all Erdos1960.Section8.CycleParts
import all Erdos1960.Section8.CyclePoints
import all Erdos1960.Section8.CycleRuns
import all Erdos1960.Section8.CycleWeights
import all Erdos1960.Section8.CyclicOrder
import all Erdos1960.Section8.DiagonalCount
import all Erdos1960.Section8.DiagonalMean
import all Erdos1960.Section8.DiagonalScale
import all Erdos1960.Section8.DiagonalTerms
import all Erdos1960.Section8.Drawing
import all Erdos1960.Section8.ExtraEdges
import all Erdos1960.Section8.FirstMoment
import all Erdos1960.Section8.GadgetCount
import all Erdos1960.Section8.GadgetMoments
import all Erdos1960.Section8.GadgetParts
import all Erdos1960.Section8.Gadgets
import all Erdos1960.Section8.GadgetTrees
import all Erdos1960.Section8.Joined
import all Erdos1960.Section8.JoinedPaths
import all Erdos1960.Section8.LargeParts
import all Erdos1960.Section8.LargeTrees
import all Erdos1960.Section8.LongPaths
import all Erdos1960.Section8.NewEdges
import all Erdos1960.Section8.PlaneArcs
import all Erdos1960.Section8.ScaleSizes
import all Erdos1960.Section8.ShortCycles
import all Erdos1960.Section8.Theorem8a
import all Erdos1960.Section8.Theorem8b
import all Erdos1960.Section8.Window
import all Erdos1960.Section9.FirstMoment
import all Erdos1960.Section9.NewEdges
import all Erdos1960.Section9.Theorem9a
import all Erdos1960.Section9.Theorem9b
import all Erdos1960.Section9.Theorem9c
import all Erdos1960.Section9.Tools
import all Erdos1960.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Cayley 1889", ``External.Cayley1889.card_trees),
   ("Rényi 1959, tree series", ``External.Renyi1959Trees.hasSum_treeSeries),
   ("Rényi 1959, unicyclic graphs", ``External.Renyi1959Connected.theta_eq),
   ("Rényi 1959, unicyclic asymptotics", ``External.Renyi1959Connected.theta_isEquivalent),
   ("Jordan 1939, powers", ``External.Jordan1939.pow_eq_sum_stirlingSecond),
   ("Jordan 1939, multinomial sum", ``External.Jordan1939.sum_multinomial),
   ("Jordan 1939, generating function", ``External.Jordan1939.hasSum_exp_exp_sub_one),
   ("Jordan 1939, derivatives", ``External.Jordan1939.sum_stirlingSecond_eq_iteratedDeriv),
   ("Jordan 1939, Poisson moments", ``External.Jordan1939.hasSum_poisson_moment),
   ("Kővári, Sós, Turán 1954", ``External.KovariSosTuran1954.extremalNumber_le),
   ("Berge 1958", ``External.Berge1958.cyclomaticNumber),
   ("Dirac", ``External.Dirac.containsTopologicalComplete_four)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("process:step", ``Erdos1960.process_step),
   ("process", ``Erdos1960.process),
   ("(4)", ``Erdos1960.equation4_zero),
   ("(4)", ``Erdos1960.equation4_one),
   ("(4), ordinary", ``Erdos1960.isThreshold_of_isSharpThreshold),
   ("(4), degenerate", ``Erdos1960.isRegularThreshold_of_isSharpThreshold),
   ("(4), convergence", ``Erdos1960.tendsto_of_isSharpThreshold),
   ("(6)", ``Erdos1960.equation6),
   ("(6), sharp", ``Erdos1960.isRegularSharpThreshold_connected),
   ("model2", ``Erdos1960.tendsto_prob_sub_probMulti),
   ("model3", ``Erdos1960.integral_edges_binomialRandom),
   ("tree-edges", ``Erdos1960.tree_edges),
   ("avg-degree", ``Erdos1960.average_degree),
   ("(7)", ``Erdos1960.equation7),
   ("s1:adjacent", ``Erdos1960.prob_hasAdjacentEdges),
   ("s1:adjacent", ``Erdos1960.prob_hasAdjacentEdges_le_ten),
   ("s1:adjacent:O", ``Erdos1960.prob_hasAdjacentEdges_le),
   ("s1:adjacent:o", ``Erdos1960.tendsto_prob_not_hasAdjacentEdges),
   ("s1:cherry", ``Erdos1960.tendsto_prob_tree_three),
   ("s1:cherry:four", ``Erdos1960.tendsto_prob_tree_four),
   ("s1:big-component", ``Erdos1960.tendsto_prob_component_gt),
   ("Theorem 1", ``Erdos1960.theorem1),
   ("Theorem 1, threshold", ``Erdos1960.theorem1_isThreshold),
   ("s1:balanced-tree", ``Erdos1960.isBalanced_of_isTree),
   ("s1:balanced-unicyclic", ``Erdos1960.isBalanced_of_connected),
   ("s1:balanced-cycle", ``Erdos1960.isBalanced_cycleGraph),
   ("s1:balanced-complete", ``Erdos1960.isBalanced_top),
   ("s1:balanced-even", ``Erdos1960.isBalanced_completeBipartiteGraph),
   ("Corollary 1", ``Erdos1960.corollary1),
   ("Corollary 2", ``Erdos1960.corollary2),
   ("Corollary 3", ``Erdos1960.corollary3),
   ("Corollary 4", ``Erdos1960.corollary4),
   ("Corollary 5", ``Erdos1960.corollary5),
   ("(1.1)", ``Erdos1960.equation1_1),
   ("(1.1), O", ``Erdos1960.equation1_1_bigO),
   ("(1.2)", ``Erdos1960.mean_copies),
   ("(1.2), asymptotic", ``Erdos1960.equation1_2),
   ("(1.2), order", ``Erdos1960.mean_copies_order),
   ("(1.3), edges", ``Erdos1960.equation1_3_edges),
   ("(1.3)", ``Erdos1960.equation1_3),
   ("(1.3), main", ``Erdos1960.disjointPairs_term_le),
   ("(1.4)", ``Erdos1960.equation1_4),
   ("(1.5), chebyshev", ``Erdos1960.prob_copies_sub_mean),
   ("(1.5)", ``Erdos1960.equation1_5),
   ("(1.5), order", ``Erdos1960.copies_order),
   ("s1:comp-tree", ``Erdos1960.compulsory_containsTree),
   ("s1:comp-tree:bound", ``Erdos1960.compulsory_containsTree_le),
   ("s1:comp-tree:equality", ``Erdos1960.compulsory_containsTree_of_dvd),
   ("s1:comp-tree:counterexample", ``Erdos1960.compulsory_containsTree_four),
   ("s1:comp-cycle", ``Erdos1960.compulsory_cycle),
   ("s1:turan", ``Erdos1960.extremalNumber_complete),
   ("s1:turan:compulsory", ``Erdos1960.compulsory_complete),
   ("s1:kst", ``Erdos1960.compulsory_even_le),
   ("s1:greater", ``Erdos1960.compulsory_greater),
   ("s1:greater:tree", ``Erdos1960.compulsory_greater_tree),
   ("s1:greater:complete", ``Erdos1960.compulsory_greater_complete),
   ("s1:greater:even", ``Erdos1960.compulsory_greater_even),
   ("s1:greater:cycle", ``Erdos1960.compulsory_cycle_same_order),
   ("s2:all-trees", ``Erdos1960.tendsto_prob_treeSubgraphCount),
   ("s2:distribution", ``Erdos1960.isRegularThreshold_containsTree),
   ("Theorem 2a", ``Erdos1960.theorem2a),
   ("Lemma 1", ``Erdos1960.lemma1),
   ("Lemma 1, core", ``Erdos1960.tendsto_poisson_of_uniform),
   ("Lemma 1, graphs", ``Erdos1960.tendsto_prob_poisson_of_uniform),
   ("Lemma 1, pointwise", ``Erdos1960.tendsto_poisson_of_binomialMoments),
   ("Lemma 1, graphs, pointwise", ``Erdos1960.tendsto_prob_poisson),
   ("(2.14), general", ``Erdos1960.prob_forall_isIsolated),
   ("(2.14), exact", ``Erdos1960.equation2_14_exact),
   ("(2.14)", ``Erdos1960.equation2_14),
   ("(2.15)", ``Erdos1960.equation2_15),
   ("(2.16)", ``Erdos1960.equation2_16),
   ("(2.17)", ``Erdos1960.equation2_17),
   ("(2.18)", ``Erdos1960.equation2_18),
   ("s2:mk:increasing", ``Erdos1960.m_strictMonoOn),
   ("s2:mk:decreasing", ``Erdos1960.m_strictAntiOn),
   ("s2:mk:order", ``Erdos1960.m_succ_le),
   ("s2:max", ``Erdos1960.tendsto_of_isMax),
   ("s2:max:large", ``Erdos1960.max_coefficient_isEquivalent),
   ("s2:equiv", ``Erdos1960.conditions_iff),
   ("s2:equiv:one", ``Erdos1960.condition_iff_one),
   ("s2:equiv:mean", ``Erdos1960.mean_treeCount_isEquivalent),
   ("s2:poisson-normal", ``Erdos1960.tendsto_poisson_normal),
   ("(2.24)", ``External.Jordan1939.sum_multinomial),
   ("(2.25)", ``External.Jordan1939.pow_eq_sum_stirlingSecond),
   ("(2.26)", ``Erdos1960.equation2_26),
   ("(2.27)", ``External.Jordan1939.hasSum_exp_exp_sub_one),
   ("(2.28), deriv", ``External.Jordan1939.sum_stirlingSecond_eq_iteratedDeriv),
   ("(2.28), moment", ``External.Jordan1939.hasSum_poisson_moment),
   ("(2.29)", ``Erdos1960.equation2_29),
   ("(2.30)", ``Erdos1960.equation2_30),
   ("Theorem 2b, variance", ``Erdos1960.tendsto_variance_treeCount),
   ("Theorem 2b", ``Erdos1960.theorem2b),
   ("Theorem 2b, sparse", ``Erdos1960.theorem2b_sparse),
   ("Theorem 2b, dense", ``Erdos1960.theorem2b_dense),
   ("Theorem 2b, linear", ``Erdos1960.theorem2b_linear),
   ("Theorem 2c, mean", ``Erdos1960.tendsto_mean_treeCount_2c),
   ("Theorem 2c, moments", ``Erdos1960.tendsto_mean_choose_treeCount_2c),
   ("Theorem 2c", ``Erdos1960.theorem2c),
   ("s3:cycles", ``Erdos1960.card_cycles),
   ("(3.8), exact", ``Erdos1960.mean_cycleCount),
   ("(3.8)", ``Erdos1960.equation3_8),
   ("(3.9), exact", ``Erdos1960.mean_isolatedCycleCount),
   ("(3.9)", ``Erdos1960.equation3_9),
   ("(3.10)", ``External.Renyi1959Connected.theta_eq),
   ("(3.11), exact", ``Erdos1960.mean_componentCount),
   ("(3.11)", ``Erdos1960.equation3_11),
   ("(3.12)", ``External.Renyi1959Connected.theta_isEquivalent),
   ("(3.13)", ``Erdos1960.equation3_13),
   ("(3.13), limit", ``Erdos1960.equation3_13_limit),
   ("(3.14)", ``Erdos1960.equation3_14),
   ("Theorem 3a", ``Erdos1960.theorem3a),
   ("Theorem 3a, distribution", ``Erdos1960.isRegularThreshold_cycle),
   ("Theorem 3b", ``Erdos1960.theorem3b),
   ("s3:remark", ``Erdos1960.prob_isolatedCycle_lt),
   ("s3:remark:max", ``Erdos1960.isolatedCycle_limit_max),
   ("s3:remark:threshold", ``Erdos1960.not_isThreshold_isolatedCycle),
   ("Theorem 3c", ``Erdos1960.theorem3c),
   ("s3:similar", ``Erdos1960.tendsto_prob_completeCount),
   ("s4:forest", ``Erdos1960.isAcyclic_iff_components),
   ("(4.1)", ``Erdos1960.equation4_1),
   ("(4.1), O", ``Erdos1960.equation4_1_bigO),
   ("Theorem 4a", ``Erdos1960.theorem4a),
   ("s4:4a-fails", ``Erdos1960.not_tendsto_prob_isAcyclic),
   ("(4.4)", ``Erdos1960.x_eq_root),
   ("(4.5)", ``Erdos1960.hasSum_x),
   ("(4.8)", ``Erdos1960.equation4_8),
   ("(4.9)", ``Erdos1960.equation4_9),
   ("(4.10)", ``Erdos1960.equation4_10),
   ("(4.11)", ``Erdos1960.equation4_11),
   ("(4.12)", ``Erdos1960.equation4_12),
   ("(4.12), below", ``Erdos1960.x_eq_two_mul),
   ("(4.13)", ``Erdos1960.equation4_13),
   ("(4.15)", ``Erdos1960.equation4_15),
   ("s4:tail", ``Erdos1960.tail_x_isBigO),
   ("(4.16)", ``Erdos1960.equation4_16),
   ("(4.18)", ``Erdos1960.equation4_18),
   ("Theorem 4b", ``Erdos1960.theorem4b),
   ("s4:fraction", ``Erdos1960.tendsto_x_div),
   ("Theorem 4c", ``Erdos1960.theorem4c),
   ("Theorem 4d, series", ``Erdos1960.summable_pow_div_factorial),
   ("Theorem 4d, variance", ``Erdos1960.variance_treePoints_isBigO),
   ("Theorem 4d", ``Erdos1960.theorem4d),
   ("(4.22)", ``Erdos1960.equation4_22),
   ("Theorem 4e, points", ``Erdos1960.theorem4e_points),
   ("Theorem 4e, trees", ``Erdos1960.theorem4e_trees),
   ("s5:sum", ``Erdos1960.allCycles_eq),
   ("(5.3)", ``Erdos1960.equation5_3),
   ("Theorem 5a", ``Erdos1960.theorem5a),
   ("Theorem 5a, unbounded", ``Erdos1960.tendsto_mean_allCycles_atTop),
   ("(5.4)", ``Erdos1960.equation5_4),
   ("(5.4), sum", ``Erdos1960.sum_exp_isEquivalent),
   ("Theorem 5a, critical", ``Erdos1960.theorem5a_critical),
   ("s5:4.18", ``Erdos1960.tendsto_sub_mean_treePoints),
   ("(5.5)", ``Erdos1960.equation5_5),
   ("(5.7), moments", ``Erdos1960.ShortCycles.tendsto_mean_choose_short),
   ("(5.7)", ``Erdos1960.equation5_7),
   ("Theorem 5b", ``Erdos1960.theorem5b),
   ("Theorem 5b, almost-sure", ``Erdos1960.theorem5b_critical),
   ("Theorem 5b, less", ``Erdos1960.theorem5b_limit_lt),
   ("Theorem 5c", ``Erdos1960.theorem5c),
   ("Theorem 5d", ``Erdos1960.theorem5d),
   ("Theorem 5d, critical, sum", ``Erdos1960.mean_unicyclicPoints_isEquivalent),
   ("(5.10), sum", ``Erdos1960.sum_exp_cube_isEquivalent),
   ("Theorem 5d, critical", ``Erdos1960.theorem5d_critical),
   ("s5:remark", ``Erdos1960.unicyclicSeries_isEquivalent),
   ("Theorem 5e, mean", ``Erdos1960.mean_complexPoints_isBigO),
   ("Theorem 5e, large", ``Erdos1960.tendsto_prob_large_not_isTree),
   ("Theorem 5e", ``Erdos1960.theorem5e),
   ("(6.5), new-cycle", ``Erdos1960.allCycles_lt_sup_edge),
   ("(6.5), edge", ``Erdos1960.components_sup_edge),
   ("(6.5)", ``Erdos1960.equation6_5),
   ("(6.5), mean", ``Erdos1960.equation6_5_mean),
   ("(6.5), process", ``Erdos1960.mean_components_eq),
   ("fn:2", ``External.Berge1958.cyclomaticNumber),
   ("fn:2:number", ``Erdos1960.cyclomaticNumber_graphs),
   ("Theorem 6", ``Erdos1960.theorem6),
   ("Theorem 6, critical", ``Erdos1960.theorem6_critical),
   ("Theorem 6, critical, fails", ``Erdos1960.theorem6_critical_fails),
   ("(6.6)", ``External.Renyi1959Trees.hasSum_treeSeries),
   ("(6.7)", ``Erdos1960.equation6_7),
   ("(6.8), trees", ``Erdos1960.equation6_8_trees),
   ("(6.8)", ``Erdos1960.equation6_8),
   ("(6.8), second-proof", ``Erdos1960.theorem6_second_proof),
   ("(6.9), count", ``Erdos1960.ncard_large_mul_le),
   ("(6.9)", ``Erdos1960.equation6_9),
   ("(6.9), mean", ``Erdos1960.equation6_9_mean),
   ("(6.10), bounded", ``Erdos1960.mean_components_edges_ge),
   ("(6.10)", ``Erdos1960.equation6_10),
   ("(6.11)", ``Erdos1960.equation6_11),
   ("Theorem 6, supercritical", ``Erdos1960.theorem6_supercritical),
   ("(6.13), limit", ``Erdos1960.equation6_13),
   ("(6.13), slowly", ``Erdos1960.z_strictAntiOn_strictConvexOn),
   ("(6.13), slowly:fixed", ``Erdos1960.mean_components_sub_succ_le),
   ("(6.14), lower", ``Erdos1960.le_components_add),
   ("(6.14)", ``Erdos1960.equation6_14),
   ("(6.15), variance", ``Erdos1960.variance_components_isLittleO),
   ("(6.15)", ``Erdos1960.equation6_15),
   ("(7.3), pos", ``Erdos1960.equation7_3),
   ("(7.4), equality", ``Erdos1960.equation7_4_eq),
   ("(7.4)", ``Erdos1960.equation7_4),
   ("(7.5)", ``Erdos1960.equation7_5),
   ("(7.6)", ``Erdos1960.equation7_6),
   ("(7.7)", ``Erdos1960.equation7_7),
   ("(7.8)", ``Erdos1960.equation7_8),
   ("(7.9)", ``Erdos1960.equation7_9),
   ("(7.10)", ``Erdos1960.equation7_10),
   ("Theorem 7a, upper", ``Erdos1960.theorem7a_upper),
   ("Theorem 7a, lower", ``Erdos1960.theorem7a_lower),
   ("Theorem 7a, printed", ``Erdos1960.theorem7a_of_isBigO),
   ("s7:remark", ``Erdos1960.greatestTree_eq_greatestComponent),
   ("s7:infinite", ``Erdos1960.tendsto_one_div_alpha),
   ("s7:conform", ``Erdos1960.tendsto_log_div_alpha),
   ("Theorem 7b", ``Erdos1960.theorem7b),
   ("Theorem 7b, from", ``Erdos1960.theorem7b_from),
   ("Corollary 7b", ``Erdos1960.corollary7b),
   ("Theorem 7b, printed", ``Erdos1960.theorem7b_of_tendsto),
   ("Theorem 7b, from, printed", ``Erdos1960.theorem7b_from_of_tendsto),
   ("Corollary 7b, printed", ``Erdos1960.corollary7b_of_tendsto),
   ("(7.13), equality", ``Erdos1960.equation7_13_eq),
   ("(7.13)", ``Erdos1960.equation7_13),
   ("(7.14), sum", ``Erdos1960.equation7_14_sum),
   ("(7.14)", ``Erdos1960.equation7_14),
   ("Theorem 7c, upper", ``Erdos1960.theorem7c_upper),
   ("Theorem 7c, moments", ``Erdos1960.mean_variance_treeCountFrom),
   ("Theorem 7c, lower", ``Erdos1960.theorem7c_lower),
   ("Theorem 7d", ``Erdos1960.theorem7d),
   ("Theorem 7d, moments", ``Erdos1960.tendsto_mean_choose_treeCountFrom),
   ("Theorem 7d, not-poisson", ``Erdos1960.criticalLaw_not_poisson),
   ("(7.16)", ``Erdos1960.criticalMoment_one),
   ("s8:intro:threshold", ``Erdos1960.threshold_excess),
   ("s8:intro", ``Erdos1960.tendsto_prob_excess),
   ("s8:intro:arbitrary", ``Erdos1960.tendsto_prob_excess_arbitrary),
   ("s8:intro:critical", ``Erdos1960.liminf_prob_excess_critical),
   ("(8.3)", ``Erdos1960.equation8_3),
   ("(8.4)", ``Erdos1960.equation8_4),
   ("Theorem 8a, mean", ``Erdos1960.theorem8a_mean),
   ("Theorem 8a", ``Erdos1960.theorem8a),
   ("Theorem 8a, not-poisson", ``Erdos1960.theorem8a_not_poisson),
   ("s8:remark", ``Erdos1960.tendsto_prob_diagonalCycles),
   ("s8:planar", ``Erdos1960.isPlanar_of_components),
   ("s8:nonplanar", ``Erdos1960.not_isNineArcs_complex),
   ("s8:nonplanar", ``Erdos1960.not_isPlanar_of_hasCrossingDiagonals),
   ("s8:triples", ``Erdos1960.ncard_crossing_triples),
   ("s8:triples:ratio", ``Erdos1960.tendsto_crossing_ratio),
   ("Theorem 8b, planar", ``Erdos1960.theorem8b_planar),
   ("Theorem 8b, crossing", ``Erdos1960.tendsto_prob_hasCrossingDiagonals),
   ("Theorem 8b, nonplanar", ``Erdos1960.theorem8b_nonplanar),
   ("s8:planar:above", ``Erdos1960.tendsto_prob_isPlanar_zero),
   ("s8:positive", ``Erdos1960.liminf_prob_not_isPlanar_pos),
   ("Lemma 2", ``Erdos1960.lemma2),
   ("(9.4), giant", ``Erdos1960.giant_le_f),
   ("(9.4), pos", ``Erdos1960.f_pos),
   ("s9:unicyclic", ``Erdos1960.tendsto_prob_small_unicyclicPoints),
   ("s9:complex", ``Erdos1960.mean_small_complexComponents),
   ("(9.5), trees", ``Erdos1960.equation9_5_trees),
   ("(9.5)", ``Erdos1960.equation9_5),
   ("(9.6)", ``Erdos1960.equation9_6),
   ("(9.10)", ``Erdos1960.equation9_10),
   ("(9.11)", ``Erdos1960.equation9_11),
   ("(9.12)", ``Erdos1960.equation9_12),
   ("(9.15a)", ``Erdos1960.Section9.one_div_le_f_half),
   ("(9.15a)", ``Erdos1960.equation9_15a),
   ("Theorem 9a", ``Erdos1960.theorem9a),
   ("Theorem 9b", ``Erdos1960.theorem9b),
   ("s9:giant", ``Erdos1960.giant_pos_lt_one),
   ("s9:almost-all", ``Erdos1960.almost_all_points),
   ("s9:number-of-trees", ``Erdos1960.treeCount_law_of_large_numbers),
   ("s9:summary:subcritical", ``Erdos1960.greatestComponent_subcritical),
   ("s9:summary:critical", ``Erdos1960.greatestComponent_critical),
   ("(9.17)", ``Erdos1960.equation9_17),
   ("(9.18)", ``Erdos1960.equation9_18),
   ("(9.19)", ``Erdos1960.equation9_19),
   ("s9:survive", ``Erdos1960.tendsto_prob_survive),
   ("s9:connected", ``Erdos1960.tendsto_prob_connected),
   ("Theorem 9c, exact", ``Erdos1960.theorem9c_exact),
   ("Theorem 9c", ``Erdos1960.theorem9c),
   ("Theorem 9c, age", ``Erdos1960.theorem9c_age),
   ("s10:compl", ``Erdos1960.prob_compl),
   ("s10:missing-giant", ``Erdos1960.missing_giant),
   ("s10:missing-giant:size", ``Erdos1960.missing_giant_size),
   ("s10:no-missing-giant", ``Erdos1960.no_missing_giant),
   ("s10:indep:clique", ``Erdos1960.isNIndepSet_iff_isContained_compl),
   ("s10:indep:none", ``Erdos1960.tendsto_prob_indep_zero),
   ("s10:indep:some", ``Erdos1960.tendsto_prob_indep_one),
   ("Theorem 10, exact", ``Erdos1960.prob_deg_eq),
   ("Theorem 10, asymptotic", ``Erdos1960.prob_deg_asymptotic),
   ("Theorem 10, poisson", ``Erdos1960.theorem10_poisson),
   ("s10:degree-count", ``Erdos1960.degree_count_law_of_large_numbers),
   ("Theorem 10, tail, rate", ``Erdos1960.prob_deg_outside_le),
   ("Theorem 10, tail", ``Erdos1960.prob_deg_outside),
   ("Theorem 10, all", ``Erdos1960.tendsto_prob_deg_all),
   ("Theorem 10", ``Erdos1960.theorem10),
   ("s10:chrom:forest", ``Erdos1960.tendsto_prob_chromaticNumber_two),
   ("s10:chrom:unicyclic", ``Erdos1960.chromaticNumber_unicyclic),
   ("s10:chrom:subcritical", ``Erdos1960.tendsto_prob_chromaticNumber_le_three),
   ("s10:chrom:odd", ``Erdos1960.tendsto_prob_odd_cycle),
   ("s10:chrom:critical", ``Erdos1960.tendsto_prob_three_le_chromaticNumber),
   ("s10:chrom:classes", ``Erdos1960.exists_indepSet_of_colorable),
   ("s10:chrom:dense", ``Erdos1960.tendsto_prob_chromaticNumber_dense),
   ("s10:topk4", ``Erdos1960.topological_four_threshold),
   ("Dirac", ``External.Dirac.containsTopologicalComplete_four)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Erdos1960/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Erdos1960Challenge.process,
   ``Erdos1960Challenge.theorem1,
   ``Erdos1960Challenge.corollary1,
   ``Erdos1960Challenge.corollary2,
   ``Erdos1960Challenge.corollary3,
   ``Erdos1960Challenge.corollary4,
   ``Erdos1960Challenge.corollary5,
   ``Erdos1960Challenge.treeCount_eq,
   ``Erdos1960Challenge.theorem2a,
   ``Erdos1960Challenge.theorem2b,
   ``Erdos1960Challenge.theorem2b_sparse,
   ``Erdos1960Challenge.theorem2b_dense,
   ``Erdos1960Challenge.theorem2c,
   ``Erdos1960Challenge.equation6,
   ``Erdos1960Challenge.theorem3a,
   ``Erdos1960Challenge.theorem3b,
   ``Erdos1960Challenge.theorem3c,
   ``Erdos1960Challenge.theorem4a,
   ``Erdos1960Challenge.x_eq_root,
   ``Erdos1960Challenge.theorem4b,
   ``Erdos1960Challenge.theorem4c,
   ``Erdos1960Challenge.theorem4d,
   ``Erdos1960Challenge.theorem4e_points,
   ``Erdos1960Challenge.theorem4e_trees,
   ``Erdos1960Challenge.theorem5a,
   ``Erdos1960Challenge.theorem5a_critical,
   ``Erdos1960Challenge.equation5_5,
   ``Erdos1960Challenge.theorem5b,
   ``Erdos1960Challenge.theorem5c,
   ``Erdos1960Challenge.theorem5d,
   ``Erdos1960Challenge.theorem5d_critical,
   ``Erdos1960Challenge.theorem5e,
   ``Erdos1960Challenge.theorem6,
   ``Erdos1960Challenge.theorem6_critical,
   ``Erdos1960Challenge.theorem6_supercritical,
   ``Erdos1960Challenge.theorem7a_upper,
   ``Erdos1960Challenge.theorem7a_lower,
   ``Erdos1960Challenge.theorem7b,
   ``Erdos1960Challenge.theorem7b_from,
   ``Erdos1960Challenge.corollary7b,
   ``Erdos1960Challenge.theorem7c_upper,
   ``Erdos1960Challenge.theorem7c_lower,
   ``Erdos1960Challenge.theorem7d,
   ``Erdos1960Challenge.criticalMoment_one,
   ``Erdos1960Challenge.criticalLaw_not_poisson,
   ``Erdos1960Challenge.not_isPlanar_completeBipartiteGraph,
   ``Erdos1960Challenge.theorem8a_mean,
   ``Erdos1960Challenge.theorem8a,
   ``Erdos1960Challenge.theorem8a_not_poisson,
   ``Erdos1960Challenge.theorem8b_planar,
   ``Erdos1960Challenge.theorem8b_nonplanar,
   ``Erdos1960Challenge.tendsto_prob_isPlanar_zero,
   ``Erdos1960Challenge.theorem9a,
   ``Erdos1960Challenge.theorem9b,
   ``Erdos1960Challenge.theorem9c,
   ``Erdos1960Challenge.theorem10,
   ``Erdos1960Challenge.theorem10_poisson]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Erdos1960` (`Basic/`, `External/`, the
paper's library and the Solution), but not the Challenge, or of a library that this repository
requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  m != `Erdos1960.Challenge &&
    [`Erdos1960, `NetworkScience, `NetSciRandomGraphs, `ContinuumTheory,
      `GraphEnumeration].any (·.isPrefixOf m)

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
