module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

/-! # Erdős, Rényi 1960: the statements of record

P. Erdős and A. Rényi, *On the evolution of random graphs*, Publ. Math. Inst. Hung. Acad. Sci. 5
(1960) 17-61, <https://static.renyi.hu/~p_erdos/1960-10.pdf>.

The paper's main results, with `sorry` proofs, in Mathlib's vocabulary.

Conventions. `Γ_{n,N}` is a graph on the points `Fin n` chosen among those with `N` edges, all
equally probable, so that `prob n N A` is a proportion of graphs and `mean n N X` an average.
`N : ℕ → ℕ` gives the number of edges for each `n`; the hypothesis `Admissible N`, written only
where the other hypotheses do not imply it, says that graphs with `N(n)` edges exist for large `n`.
A tree "of order `k`" of the random graph is a component which is a tree with `k` points. The two
stages of the evolution in Theorems 9a and 9c are two graphs of one process, `Order.graph`, in which
the edges are chosen one after another.

Where a statement of the paper is false as printed, its closest correct version is stated, and its
docstring says what the paper prints. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace Erdos1960

open Filter Finset Topology

/-! ### The random graph `Γ_{n,N}` -/

open Classical in
/-- The graphs `G_{n,N}` with the vertices `Fin n` and `N` edges. -/
noncomputable def graphs (n N : ℕ) : Finset (SimpleGraph (Fin n)) :=
  {G | G.edgeSet.ncard = N}

open Classical in
/-- `P_{n,N}(A)`: the proportion of the graphs with `n` vertices and `N` edges that have the
property `A`. -/
noncomputable def prob (n N : ℕ) (A : SimpleGraph (Fin n) → Prop) : ℝ :=
  (#{G ∈ graphs n N | A G} : ℝ) / #(graphs n N)

/-- `M_{n,N}(X)`: the mean of `X` over the graphs with `n` vertices and `N` edges. -/
noncomputable def mean (n N : ℕ) (X : SimpleGraph (Fin n) → ℝ) : ℝ :=
  (∑ G ∈ graphs n N, X G) / #(graphs n N)

/-- A number of edges for each number of vertices, at most the number of pairs of vertices from
some point on, so that `Γ_{n,N(n)}` exists. -/
def Admissible (N : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, N n ≤ n.choose 2

/-! ### Threshold functions -/

/-- The two limits (1) of a threshold function `A(n)` of the property `P`. -/
structure HasThreshold (P : ∀ n, SimpleGraph (Fin n) → Prop) (A : ℕ → ℝ) : Prop where
  /-- Below the threshold the property has a probability that tends to `0`. -/
  zero : ∀ N : ℕ → ℕ, Admissible N → Tendsto (fun n => N n / A n) atTop (𝓝 0) →
    Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 0)
  /-- Above the threshold the property has a probability that tends to `1`. -/
  one : ∀ N : ℕ → ℕ, Admissible N → Tendsto (fun n => N n / A n) atTop atTop →
    Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 1)

/-- `A(n)` is a threshold function of the property `P`: it tends monotonically to `+∞`, and (1)
holds. -/
structure IsThreshold (P : ∀ n, SimpleGraph (Fin n) → Prop) (A : ℕ → ℝ) : Prop extends
    HasThreshold P A where
  /-- `A(n)` is monotone. -/
  monotone : Monotone A
  /-- `A(n)` tends to `+∞`. -/
  tendsto_atTop : Tendsto A atTop atTop

/-! ### Graphs -/

/-- A graph is balanced when none of its subgraphs has a larger degree `2N/n` than itself. -/
def IsBalanced {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ H : G.Subgraph, H.verts.Nonempty →
    (2 * H.edgeSet.ncard : ℝ) / H.verts.ncard ≤ 2 * G.edgeSet.ncard / Nat.card V

/-- The random graph contains a subgraph isomorphic with some element of the class `B`. -/
def ContainsSome {k : ℕ} (B : Set (SimpleGraph (Fin k))) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ H ∈ B, H.IsContained G

/-- The number of edges of the component `C` of `G`. -/
noncomputable def edgesOf {V : Type*} {G : SimpleGraph V} (C : G.ConnectedComponent) : ℕ :=
  (G.induce C.supp).edgeSet.ncard

/-- `τ_k`: the number of isolated trees of order `k` in `G`, the components that are trees with `k`
vertices. -/
noncomputable def treeCount {V : Type*} (k : ℕ) (G : SimpleGraph V) : ℕ :=
  {C : G.ConnectedComponent | C.supp.ncard = k ∧ (G.induce C.supp).IsTree}.ncard

/-- `γ_k`: the number of cycles of order `k ≥ 3` contained in `G`. -/
noncomputable def cycleCount {V : Type*} [Finite V] (k : ℕ) (G : SimpleGraph V) : ℕ :=
  {H : G.Subgraph | Nonempty (SimpleGraph.cycleGraph k ≃g H.coe)}.ncard

/-- The number of components of `G` with `k` vertices and `l` edges. -/
noncomputable def componentCount {V : Type*} (k l : ℕ) (G : SimpleGraph V) : ℕ :=
  {C : G.ConnectedComponent | C.supp.ncard = k ∧ edgesOf C = l}.ncard

/-- `V_{n,N}`: the number of vertices of `G` that belong to isolated trees. -/
noncomputable def treePoints {V : Type*} (G : SimpleGraph V) : ℕ :=
  {v : V | (G.induce (G.connectedComponentMk v).supp).IsTree}.ncard

/-- `ϱ_{n,N}`: the number of vertices of the greatest component of `G`. -/
noncomputable def greatestComponent {V : Type*} (G : SimpleGraph V) : ℕ :=
  ⨆ C : G.ConnectedComponent, C.supp.ncard

/-- `G` is planar: it can be drawn on the plane, with a point for every vertex and a simple arc for
every edge, so that no two of its edges intersect except in a common endpoint. -/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (p : V → ℂ) (a : G.edgeSet → C(unitInterval, ℂ)), Function.Injective p ∧
    (∀ e, Function.Injective (a e)) ∧ (∀ e, s(a e 0, a e 1) = (e : Sym2 V).map p) ∧
    (∀ e t v, a e t = p v → t = 0 ∨ t = 1) ∧
    ∀ e f, e ≠ f → ∀ s t, a e s = a f t → (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)

/-- `x(c)`, as the sum of the series (4.5). -/
noncomputable def x (c : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ k / (k + 1).factorial * (2 * c * Real.exp (-2 * c)) ^ (k + 1)

/-! ### The class of Theorem 1 -/

/-- A class `𝓑_{k,l}` of the theorem: not empty, and made of connected balanced graphs with `k`
points and `l` edges. -/
structure IsBalancedClass {k : ℕ} (l : ℕ) (B : Set (SimpleGraph (Fin k))) : Prop where
  /-- The class is not empty. -/
  nonempty : B.Nonempty
  /-- Its graphs are connected. -/
  connected : ∀ H ∈ B, H.Connected
  /-- Its graphs are balanced. -/
  balanced : ∀ H ∈ B, IsBalanced H
  /-- Its graphs have `l` edges. -/
  edges : ∀ H ∈ B, H.edgeSet.ncard = l

/-! ### Isolated trees -/

/-- `T_k^{(n)}`: the trees of order `k` that are subgraphs of the complete graph on `n` points. -/
def trees (k n : ℕ) : Set (⊤ : SimpleGraph (Fin n)).Subgraph :=
  {S | S.coe.IsTree ∧ S.verts.ncard = k}

/-- `S` is an isolated subgraph of `G`: the edges of `G` with an endpoint in `S` are the edges of
`S`. -/
def IsIsolated {n : ℕ} (S : (⊤ : SimpleGraph (Fin n)).Subgraph) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ e : Sym2 (Fin n), (∃ v ∈ S.verts, v ∈ e) → (e ∈ G.edgeSet ↔ e ∈ S.edgeSet)

/-- `V_{n,N}(r)`: the number of points of `G` that belong to isolated trees of order at least
`r`. -/
noncomputable def treePointsFrom {V : Type*} (r : ℕ) (G : SimpleGraph V) : ℕ :=
  {v : V | r ≤ (G.connectedComponentMk v).supp.ncard ∧
    (G.induce (G.connectedComponentMk v).supp).IsTree}.ncard

/-- `τ_{n,N}(r)`: the number of isolated trees of order at least `r` contained in `G`. -/
noncomputable def treeCountFrom {V : Type*} (r : ℕ) (G : SimpleGraph V) : ℕ :=
  {C : G.ConnectedComponent | r ≤ C.supp.ncard ∧ (G.induce C.supp).IsTree}.ncard

/-- `Δ_{n,N}`: the number of points of the greatest tree which is a component of `G`, and `0` when
no component is a tree. -/
noncomputable def greatestTree {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k | 0 < treeCount k G}

/-- `m_k(t) = k^{k-2} t^{k-1} e^{-kt} / k!`. -/
noncomputable def m (k : ℕ) (t : ℝ) : ℝ :=
  (k : ℝ) ^ (k - 2) * t ^ (k - 1) * Real.exp (-(k * t)) / k.factorial

/-- **(2.22)** (`eq:2.22`). `M_{n,N} = n (k^{k-2} / k!) (2N / n)^{k-1} e^{-2kN/n}`, which is
`n m_k(2N / n)`. -/
noncomputable def treeMean (k n N : ℕ) : ℝ :=
  n * m k (2 * N / n)

/-- **(2.2)** (`eq:2.2`). `λ = (2ϱ)^{k-1} k^{k-2} / k!`. -/
noncomputable def treeParameter (k : ℕ) (ϱ : ℝ) : ℝ :=
  (2 * ϱ) ^ (k - 1) * (k : ℝ) ^ (k - 2) / k.factorial

/-- **(2.23)** (`eq:2.23`). The normal distribution function. -/
noncomputable def Phi (x : ℝ) : ℝ :=
  1 / √(2 * Real.pi) * ∫ u in Set.Iic x, Real.exp (-u ^ 2 / 2)

/-- `s_k(t)²`, the limit of the quotient of the variance and of the mean of the number of isolated
trees of order `k`, for `t = 2N / n`. -/
noncomputable def varianceRatio (k : ℕ) (t : ℝ) : ℝ :=
  1 - m k t * ((k : ℝ) ^ 2 * t ^ 2 - (3 * (k : ℝ) ^ 2 - 4 * k) * t + 2 * ((k : ℝ) - 1) ^ 2) / t

/-- **(2.19)** (`eq:2.19`). -/
def Condition2_19 (k : ℕ) (N : ℕ → ℕ) : Prop :=
  Tendsto (fun n => N n / (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) atTop atTop

/-- **(2.20)** (`eq:2.20`). -/
def Condition2_20 (k : ℕ) (N : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ => (N n - 1 / (2 * k) * n * Real.log n -
    (k - 1 : ℝ) / (2 * k) * n * Real.log (Real.log n)) / n) atTop atBot

/-- **(2.31)** (`eq:2.31`). `N(n) = n log n / 2k + ((k-1)/2k) n log log n + yn + o(n)`. -/
def Condition2_31 (k : ℕ) (y : ℝ) (N : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ => (N n - 1 / (2 * k) * n * Real.log n -
    (k - 1 : ℝ) / (2 * k) * n * Real.log (Real.log n)) / n) atTop (𝓝 y)

/-! ### Cycles -/

/-- `γ*_k`: the number of isolated cycles of order `k ≥ 3` in `G`, the components that are cycles
with `k` points. -/
noncomputable def isolatedCycleCount {V : Type*} (k : ℕ) (G : SimpleGraph V) : ℕ :=
  {C : G.ConnectedComponent | C.supp.ncard = k ∧
    Nonempty (SimpleGraph.cycleGraph k ≃g G.induce C.supp)}.ncard

/-- **(3.7)** (`eq:3.7`). The limit of the mean number of components with `k` points and `k` edges,
when `N ~ cn`. -/
noncomputable def unicyclicParameter (k : ℕ) (c : ℝ) : ℝ :=
  (2 * c * Real.exp (-(2 * c))) ^ k / (2 * k) * ∑ j ∈ range (k - 2), (k : ℝ) ^ j / j.factorial

/-- `H_{n,N}`: the number of all cycles contained in `G`. -/
noncomputable def allCycles {V : Type*} (G : SimpleGraph V) : ℕ :=
  {H : G.Subgraph | ∃ k, 3 ≤ k ∧ Nonempty (SimpleGraph.cycleGraph k ≃g H.coe)}.ncard

/-- `H*_{n,N}`: the number of points of `G` that belong to some cycle. -/
noncomputable def cyclePoints {V : Type*} (G : SimpleGraph V) : ℕ :=
  {v : V | ∃ p : G.Walk v v, p.IsCycle}.ncard

/-- `ϑ_{n,N}`: the number of points of `G` that belong to components containing exactly one cycle,
which are the components with as many edges as points. -/
noncomputable def unicyclicPoints {V : Type*} (G : SimpleGraph V) : ℕ :=
  {v : V | edgesOf (G.connectedComponentMk v) = (G.connectedComponentMk v).supp.ncard}.ncard

/-- The sum of the series in (5.9). -/
noncomputable def unicyclicSeries (c : ℝ) : ℝ :=
  1 / 2 * ∑' k : ℕ, (2 * c * Real.exp (-(2 * c))) ^ (k + 3) *
    ∑ j ∈ range (k + 1), ((k + 3 : ℕ) : ℝ) ^ j / j.factorial

/-- The diagonals of a subgraph `H` in `G`: the edges of `G` between points of `H` that are not
edges of `H`. -/
def diagonals {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | (∀ v ∈ e, v ∈ H.verts) ∧ e ∉ H.edgeSet}

/-- `χ_{n,N}(d)`: the number of cycles of arbitrary order contained in `G` which are such that
exactly `d` diagonals of the cycle belong also to `G`. -/
noncomputable def diagonalCycles {V : Type*} (d : ℕ) (G : SimpleGraph V) : ℕ :=
  {H : G.Subgraph | (∃ k, 3 ≤ k ∧ Nonempty (SimpleGraph.cycleGraph k ≃g H.coe)) ∧
    (diagonals H).ncard = d}.ncard

/-- **(8.2)** (`eq:8.2`). `ϱ = (1 / (2 · 8^d d!)) ∫ y^{2d-1} e^{λy/2 - y²/2} dy`, over `y ≥ 0`. The
paper prints `6^d` for `8^d` and `λy/√3` for `λy/2`. -/
noncomputable def diagonalMean (d : ℕ) (l : ℝ) : ℝ :=
  1 / (2 * 8 ^ d * d.factorial) *
    ∫ y in Set.Ioi (0 : ℝ), y ^ (2 * d - 1) * Real.exp (l * y / 2 - y ^ 2 / 2)

/-! ### Components -/

/-- `ζ_{n,N}`: the number of components of `G`. -/
noncomputable def components {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

/-- **(7.3)** (`eq:7.3`). `α = 2c - 1 - log 2c`. -/
noncomputable def alpha (c : ℝ) : ℝ :=
  2 * c - 1 - Real.log (2 * c)

/-- `(1/a) (log n - (5/2) log log n)`. -/
noncomputable def treeSize (a : ℝ) (n : ℕ) : ℝ :=
  1 / a * (Real.log n - 5 / 2 * Real.log (Real.log n))

/-- The limit of the `r`-th binomial moment of the number of isolated trees of order at least
`μ n^{2/3}`: `(1/r!) ∫ ∏ (x_i^{-5/2} / √(2π)) exp(-(x_1 + … + x_r)³ / 6)`, over `x_i ≥ μ`. -/
noncomputable def criticalMoment (r : ℕ) (μ : ℝ) : ℝ :=
  1 / r.factorial * ∫ y in Set.univ.pi fun _ : Fin r => Set.Ici μ,
    (∏ i, y i ^ (-(5 / 2) : ℝ) / √(2 * Real.pi)) * Real.exp (-(∑ i, y i) ^ 3 / 6)

/-- The limit distribution of the number of isolated trees of order at least `μ n^{2/3}`. -/
noncomputable def criticalLaw (μ : ℝ) (j : ℕ) : ℝ :=
  ∑' i : ℕ, (-1 : ℝ) ^ i * ((i + j).choose j : ℝ) * criticalMoment (i + j) μ

/-- `𝓗_{n,N}(A)`: the set of those points of `G` which belong to components of size greater than
`A`. -/
def largePoints {V : Type*} (A : ℝ) (G : SimpleGraph V) : Set V :=
  {v | A < (G.connectedComponentMk v).supp.ncard}

/-- **(9.1)** (`eq:9.1`). `G(c) = 1 - x(c) / 2c`. -/
noncomputable def giant (c : ℝ) : ℝ :=
  1 - x c / (2 * c)

/-! ### The evolution -/

/-- The `binom(n, 2)` possible edges. -/
noncomputable def pairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset

/-- An order in which the pairs of `Fin n` are chosen. -/
abbrev Order (n : ℕ) : Type := Fin (n.choose 2) ≃ pairs n

/-- The graph after `N` steps. -/
def Order.graph {n : ℕ} (σ : Order n) (N : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e | ∃ i : Fin (n.choose 2), i.val < N ∧ (σ i : Sym2 (Fin n)) = e}

open Classical in
/-- The probability of an event of the evolution. -/
noncomputable def probOrder (n : ℕ) (A : Order n → Prop) : ℝ :=
  (#{σ : Order n | A σ} : ℝ) / Fintype.card (Order n)

/-! ### Degrees -/

/-- `D_{n,N}(P)`: the degree of the point `v` in `G`. -/
noncomputable def deg {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  (G.neighborSet v).ncard

/-- The least degree `min D_{n,N}(P_k)` of the points of `G`. -/
noncomputable def minDeg {V : Type*} (G : SimpleGraph V) : ℕ := ⨅ v, deg G v

/-- The greatest degree `max D_{n,N}(P_k)` of the points of `G`. -/
noncomputable def maxDeg {V : Type*} (G : SimpleGraph V) : ℕ := ⨆ v, deg G v

end Erdos1960
-- END SHARED DEFINITIONS

namespace Erdos1960Challenge

open Erdos1960 Filter Finset Topology Asymptotics

variable {k l : ℕ} {c : ℝ} {N : ℕ → ℕ}

/-! ### The model -/

/-- **Introduction** (`process`). After `N` steps the graph of the evolution is the random graph
`Γ_{n,N}`. -/
theorem process {n N : ℕ} (h : N ≤ n.choose 2) (A : SimpleGraph (Fin n) → Prop) :
    probOrder n (fun σ => A (σ.graph N)) = prob n N A := by
  sorry

/-! ### Section 1. Thresholds for subgraphs of given type -/

/-- **Theorem 1** (`thm:1`), the limits (1). Let `k ≥ 2`, and let `𝓑_{k,l}` be a nonempty class of
connected balanced graphs with `k` points and `l` edges. The threshold function of the property that
the random graph contains a subgraph isomorphic with some element of `𝓑_{k,l}` is `n^{2 - k/l}`. -/
theorem theorem1 {B : Set (SimpleGraph (Fin k))} (hk : 2 ≤ k) (hB : IsBalancedClass l B) :
    HasThreshold (ContainsSome B) fun n => (n : ℝ) ^ (2 - (k : ℝ) / l) := by
  sorry

/-- **Corollary 1** (`cor:1`). The threshold function for the property that the random graph
contains a tree of order `k ≥ 3` is `n^{(k-2)/(k-1)}`. -/
theorem corollary1 (hk : 3 ≤ k) :
    IsThreshold (fun _ G => ∃ T : SimpleGraph (Fin k), T.IsTree ∧ T.IsContained G)
      fun n => (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1)) := by
  sorry

/-- **Corollary 2** (`cor:2`). The threshold function for the property that the random graph
contains a connected subgraph with `k ≥ 3` points and `k` edges is `n`. -/
theorem corollary2 (hk : 3 ≤ k) :
    IsThreshold (fun _ G => ∃ H : SimpleGraph (Fin k), (H.Connected ∧ H.edgeSet.ncard = k) ∧
      H.IsContained G) fun n => (n : ℝ) := by
  sorry

/-- **Corollary 3** (`cor:3`). The threshold function for the property that the random graph
contains a cycle of order `k ≥ 3` is `n`. -/
theorem corollary3 (hk : 3 ≤ k) :
    IsThreshold (fun _ G => (SimpleGraph.cycleGraph k).IsContained G) fun n => (n : ℝ) := by
  sorry

/-- **Corollary 4** (`cor:4`). The threshold function for the property that the random graph
contains a complete subgraph of order `k ≥ 3` is `n^{2(1 - 1/(k-1))}`. -/
theorem corollary4 (hk : 3 ≤ k) :
    IsThreshold (fun _ G => (⊤ : SimpleGraph (Fin k)).IsContained G)
      fun n => (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ))) := by
  sorry

/-- **Corollary 5** (`cor:5`). The threshold function for the property that the random graph
contains a saturated even subgraph of type `(a, b)`, `a` and `b` not both `1`, is
`n^{2 - (a+b)/ab}`. For `a = b = 1` the function is constant. -/
theorem corollary5 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 3 ≤ a + b) :
    IsThreshold (fun _ G => (completeBipartiteGraph (Fin a) (Fin b)).IsContained G)
      fun n => (n : ℝ) ^ (2 - (a + b : ℝ) / (a * b)) := by
  sorry

/-! ### Section 2. Trees -/

/-- `τ_k = ∑ ε(S)`: the number of components that are trees of order `k` is the number of the trees
of `T_k^{(n)}` that are isolated subgraphs. -/
theorem treeCount_eq {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) :
    treeCount k G = {S ∈ trees k n | IsIsolated S G}.ncard := by
  sorry

/-- **Theorem 2a** (`thm:2a`). If `N(n) / n^{(k-2)/(k-1)}` tends to `ϱ > 0`, where `k ≥ 3`, and
`τ_k` denotes the number of isolated trees of order `k` in `Γ_{n,N(n)}`, then the distribution of
`τ_k` tends to the Poisson distribution with mean value `λ = (2ϱ)^{k-1} k^{k-2} / k!`. The paper
does not restrict `k`; for `k = 2` the number of edges is a constant and the limit is not a Poisson
distribution. -/
theorem theorem2a (hk : 3 ≤ k) {ϱ : ℝ} (hϱ : 0 < ϱ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => N n / (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) atTop (𝓝 ϱ)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => treeCount k G = j) atTop
      (𝓝 (treeParameter k ϱ ^ j * Real.exp (-treeParameter k ϱ) / j.factorial)) := by
  sorry

/-- **Theorem 2b** (`thm:2b`). If (2.19) and (2.20) hold, then the number `τ_k` of isolated trees of
order `k` in `Γ_{n,N(n)}` is asymptotically normal, with the mean value `M_{n,N}` of (2.22) and the
variance `s_k(2N/n)² M_{n,N}`. The paper normalizes by `√M_{n,N}`, without the factor `s_k`. For
`k = 1` and `k = 2` the condition (2.19) is replaced by `N(n) / √n → ∞`: at `N(n) ~ c√n` the limit
is not normal. -/
theorem theorem2b (hk : 1 ≤ k) {N : ℕ → ℕ}
    (h19 : (3 ≤ k ∧ Condition2_19 k N) ∨
      (k ≤ 2 ∧ Tendsto (fun n : ℕ => (N n : ℝ) / √n) atTop atTop))
    (h20 : Condition2_20 k N) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G => ((treeCount k G : ℝ) - treeMean k n (N n)) /
      √(varianceRatio k (2 * N n / n) * treeMean k n (N n)) < x) atTop (𝓝 (Phi x)) := by
  sorry

/-- **Theorem 2b** (`thm:2b:sparse`), with the normalization of the paper, when `N(n) / n` tends to
`0` and `k ≥ 3`. -/
theorem theorem2b_sparse (hk : 3 ≤ k) {N : ℕ → ℕ} (h19 : Condition2_19 k N)
    (h0 : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G =>
      ((treeCount k G : ℝ) - treeMean k n (N n)) / √(treeMean k n (N n)) < x) atTop
      (𝓝 (Phi x)) := by
  sorry

/-- **Theorem 2b** (`thm:2b:dense`), with the normalization of the paper, when `N(n) / n` tends to
infinity. -/
theorem theorem2b_dense (hk : 1 ≤ k) {N : ℕ → ℕ} (h20 : Condition2_20 k N)
    (hinf : Tendsto (fun n => (N n : ℝ) / n) atTop atTop) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G =>
      ((treeCount k G : ℝ) - treeMean k n (N n)) / √(treeMean k n (N n)) < x) atTop
      (𝓝 (Phi x)) := by
  sorry

/-- **Theorem 2c** (`thm:2c`). Under the condition (2.31), the distribution of the number `τ_k` of
isolated trees of order `k` in `Γ_{n,N(n)}` tends to the Poisson distribution with mean value
`λ = e^{-2ky} / (k · k!)`. -/
theorem theorem2c (hk : 1 ≤ k) {y : ℝ} {N : ℕ → ℕ} (hN : Condition2_31 k y N) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => treeCount k G = j) atTop
      (𝓝 ((Real.exp (-2 * k * y) / (k * k.factorial)) ^ j *
        Real.exp (-(Real.exp (-2 * k * y) / (k * k.factorial))) / j.factorial)) := by
  sorry

/-- **(6)** (`eq:6`), the theorem of [7]. If `N(n) = (1/2) n log n + yn + o(n)`, the probability
that the random graph is connected tends to `e^{-e^{-2y}}`. -/
theorem equation6 {y : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ => (N n - 1 / 2 * n * Real.log n) / n) atTop (𝓝 y)) :
    Tendsto (fun n => prob n (N n) SimpleGraph.Connected) atTop
      (𝓝 (Real.exp (-Real.exp (-2 * y)))) := by
  sorry

/-! ### Section 3. Cycles -/

/-- **Theorem 3a** (`thm:3a`). If `N(n) ~ cn` with `c > 0`, and `γ_k` denotes the number of cycles
of order `k` contained in `Γ_{n,N}`, then the distribution of `γ_k` tends to the Poisson
distribution with mean value `λ = (2c)^k / 2k`. -/
theorem theorem3a (hk : 3 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => cycleCount k G = j) atTop
      (𝓝 (((2 * c) ^ k / (2 * k)) ^ j * Real.exp (-((2 * c) ^ k / (2 * k))) / j.factorial)) := by
  sorry

/-- **Theorem 3b** (`thm:3b`). If `N(n) ~ cn` with `c > 0`, and `γ*_k` denotes the number of
isolated cycles of order `k` contained in `Γ_{n,N}`, then the distribution of `γ*_k` tends to the
Poisson distribution with mean value `μ = (2c e^{-2c})^k / 2k`. -/
theorem theorem3b (hk : 3 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => isolatedCycleCount k G = j) atTop
      (𝓝 (((2 * c * Real.exp (-(2 * c))) ^ k / (2 * k)) ^ j *
        Real.exp (-((2 * c * Real.exp (-(2 * c))) ^ k / (2 * k))) / j.factorial)) := by
  sorry

/-- **Theorem 3c** (`thm:3c`). If `N(n) ~ cn` with `c > 0`, and `δ_k` denotes the number of
components of `Γ_{n,N}` that consist of `k ≥ 3` points and `k` edges, then the distribution of `δ_k`
tends to the Poisson distribution with mean value
`ω = ((2c e^{-2c})^k / 2k) (1 + k + k²/2! + … + k^{k-3} / (k-3)!)`. -/
theorem theorem3c (hk : 3 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => componentCount k k G = j) atTop
      (𝓝 (unicyclicParameter k c ^ j * Real.exp (-unicyclicParameter k c) / j.factorial)) := by
  sorry

/-! ### Section 4. The total number of points belonging to trees -/

/-- **Theorem 4a** (`thm:4a`). If `N = o(n)`, the graph `Γ_{n,N}` is, with probability tending to
`1`, the union of disjoint trees. -/
theorem theorem4a {N : ℕ → ℕ}
    (h : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ)) :
    Tendsto (fun n => prob n (N n) fun G => G.IsAcyclic) atTop (𝓝 1) := by
  sorry

/-- **(4.4)** (`eq:4.4`). For `c ≠ 1/2`, `x(c)` is the only root satisfying `0 < x < 1` of the
equation `x e^{-x} = 2c e^{-2c}`. -/
theorem x_eq_root (hc : 0 < c) (hc' : c ≠ 1 / 2) :
    (0 < x c ∧ x c < 1 ∧ x c * Real.exp (-x c) = 2 * c * Real.exp (-2 * c)) ∧
      ∀ y : ℝ, 0 < y → y < 1 → y * Real.exp (-y) = 2 * c * Real.exp (-2 * c) → y = x c := by
  sorry

/-- **Theorem 4b** (`thm:4b`). Let `V_{n,N}` denote the number of those points of `Γ_{n,N}` which
belong to an isolated tree. If `N(n) / n` tends to `c > 0`, then `M(V_{n,N(n)}) / n` tends to `1`
for `c ≤ 1/2`, and to `x(c) / 2c` for `c > 1/2`. -/
theorem theorem4b (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) fun G => (treePoints G : ℝ)) / n) atTop
      (𝓝 (if c ≤ 1 / 2 then 1 else x c / (2 * c))) := by
  sorry

/-- **Theorem 4c** (`thm:4c`). If `N(n) / n` tends to `c`, `0 < c < 1/2`, and `ω_n` tends
arbitrarily slowly to infinity, then `V_{n,N(n)} ≥ n - ω_n` with probability tending to `1`. -/
theorem theorem4c (_hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => (n : ℝ) - ω n ≤ treePoints G) atTop (𝓝 1) := by
  sorry

/-- **Theorem 4d** (`thm:4d`). If `N(n) / n` tends to `c > 1/2`, and `ω_n` tends arbitrarily slowly
to infinity, then the probability of `|V_{n,N(n)} - (n² / 2N(n)) x(N(n)/n)| > √n ω_n` tends to `0`.
-/
theorem theorem4d (hc : 1 / 2 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G =>
      √n * ω n < |(treePoints G : ℝ) - (n : ℝ) ^ 2 / (2 * N n) * x (N n / n)|) atTop (𝓝 0) := by
  sorry

/-- **Theorem 4e** (`thm:4e:points`), (4.23). If `N(n) ~ n/2`, then for any `δ > 0` the quotient
`V_{n,N(n)}(r) / n` differs from `∑_{k ≥ r} k^{k-1} e^{-k} / k!` by less than `δ`, with probability
tending to `1`. -/
theorem theorem4e_points (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) {r : ℕ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => prob n (N n) fun G => |(treePointsFrom r G : ℝ) / n -
      ∑' k : ℕ, ((k + r : ℕ) : ℝ) ^ (k + r - 1) / (k + r).factorial *
        Real.exp (-((k + r : ℕ) : ℝ))| < δ) atTop (𝓝 1) := by
  sorry

/-- **Theorem 4e** (`thm:4e:trees`), (4.24). If `N(n) ~ n/2`, then for any `δ > 0` the quotient
`τ_{n,N(n)}(r) / n` differs from `∑_{k ≥ r} k^{k-2} e^{-k} / k!` by less than `δ`, with probability
tending to `1`. -/
theorem theorem4e_trees (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) {r : ℕ}
    (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => prob n (N n) fun G => |(treeCountFrom r G : ℝ) / n -
      ∑' k : ℕ, ((k + r : ℕ) : ℝ) ^ (k + r - 2) / (k + r).factorial *
        Real.exp (-((k + r : ℕ) : ℝ))| < δ) atTop (𝓝 1) := by
  sorry

/-! ### Section 5. The total number of points belonging to cycles -/

/-- **Theorem 5a** (`thm:5a`), (5.1). If `N(n) ~ cn` with `0 < c < 1/2`, then the mean number of all
cycles contained in `Γ_{n,N}` tends to `(1/2) log (1 / (1 - 2c)) - c - c²`. -/
theorem theorem5a (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => mean n (N n) fun G => (allCycles G : ℝ)) atTop
      (𝓝 (1 / 2 * Real.log (1 / (1 - 2 * c)) - c - c ^ 2)) := by
  sorry

/-- **Theorem 5a** (`thm:5a:critical`), (5.2). For `N = n/2 + O(√n)` the mean number of all cycles
is asymptotically `(log n) / 4`. The paper assumes only `N ~ n/2`. -/
theorem theorem5a_critical (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => √n) :
    (fun n => mean n (N n) fun G => (allCycles G : ℝ)) ~[atTop] fun n : ℕ =>
      1 / 4 * Real.log n := by
  sorry

/-- **(5.5)** (`eq:5.5`). For `N = n/2 + O(n^{2/3})` the number of all cycles, divided by `log n`,
tends to `1/6` in probability. The paper prints `1/4`, the constant of the mean value, and assumes
only `N ~ n/2`. -/
theorem equation5_5
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => prob n (N n) fun G => |(allCycles G : ℝ) / Real.log n - 1 / 6| < ε) atTop
      (𝓝 1) := by
  sorry

/-- **Theorem 5b** (`thm:5b`). Let `K` denote the property that a graph contains at least one cycle.
If `N(n) ~ cn` with `0 < c ≤ 1/2`, then the probability of `K` tends to `1 - √(1-2c) e^{c+c²}`. -/
theorem theorem5b (hc : 0 < c) (hc' : c ≤ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => ¬ G.IsAcyclic) atTop
      (𝓝 (1 - √(1 - 2 * c) * Real.exp (c + c ^ 2))) := by
  sorry

/-- **Theorem 5c** (`thm:5c`). If `N(n) ~ cn` with `0 < c < 1/2`, then the mean number of points
which belong to some cycle tends to `4c³ / (1 - 2c)`. -/
theorem theorem5c (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => mean n (N n) fun G => (cyclePoints G : ℝ)) atTop
      (𝓝 (4 * c ^ 3 / (1 - 2 * c))) := by
  sorry

/-- **Theorem 5d** (`thm:5d`), (5.9). If `N(n) ~ cn` with `c > 0`, `c ≠ 1/2`, then the mean number
of those points which belong to components containing exactly one cycle tends to
`(1/2) ∑_{k ≥ 3} (2c e^{-2c})^k (1 + k/1! + k²/2! + … + k^{k-3} / (k-3)!)`. -/
theorem theorem5d (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => mean n (N n) fun G => (unicyclicPoints G : ℝ)) atTop
      (𝓝 (unicyclicSeries c)) := by
  sorry

/-- **Theorem 5d** (`thm:5d:critical`), (5.10). For `N = n/2 + o(n^{2/3})` the mean number of those
points which belong to components containing exactly one cycle is asymptotically
`(6^{1/3} Γ(1/3) / 12) n^{2/3}`. The paper prints `Γ(1/3) / 12`, without the factor `6^{1/3}`, and
assumes only `N ~ n/2`. -/
theorem theorem5d_critical
    (hN : (fun n => (N n : ℝ) - n / 2) =o[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) :
    (fun n => mean n (N n) fun G => (unicyclicPoints G : ℝ)) ~[atTop] fun n : ℕ =>
      (6 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3) / 12 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  sorry

/-- **Theorem 5e** (`thm:5e`). For `N(n) ~ cn` with `0 < c < 1/2` all components of `Γ_{n,N(n)}`
are, with probability tending to `1`, either trees or components containing exactly one cycle. -/
theorem theorem5e (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => ∀ C : G.ConnectedComponent,
      (G.induce C.supp).IsTree ∨ edgesOf C = C.supp.ncard) atTop (𝓝 1) := by
  sorry

/-! ### Section 6. The number of components -/

/-- **Theorem 6** (`thm:6`), (6.1). For `N / n` below a number less than `1/2`, the mean number of
components is `n - N + O(1)`, with a bound that depends only on this number. -/
theorem theorem6 {b : ℝ} (hb : b < 1 / 2) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    (N : ℝ) / n ≤ b →
      |mean n N (fun G => (components G : ℝ)) - ((n : ℝ) - N)| ≤ C := by
  sorry

/-- **Theorem 6** (`thm:6:critical`), (6.2). For `N ≤ n/2 + O(n^{2/3} (log n)^{1/3})` the mean
number of components is `n - N + O(log n)`.

The paper assumes only `N ~ n/2`. Then (6.2) is false (the library proves this as
`Erdos1960.theorem6_critical_fails`): the limit in (6.3) is greater than `1 - c` for `c > 1/2`, so
that the difference is of the order `n` for `N ~ cn`, and it is not `O(log n)` if `N / n` tends to
`1/2` from above slowly enough. For `N = n/2 + s` the formula (6.3) gives about `(16/3) s³/n²` when
`s/n` is small, and this is `O(log n)` only for `s = O(n^{2/3} (log n)^{1/3})`. -/
theorem theorem6_critical {a : ℝ}
    (hN : ∀ᶠ n in atTop, (N n : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log n ^ (1 / 3 : ℝ)) :
    (fun n => mean n (N n) (fun G => (components G : ℝ)) - ((n : ℝ) - N n)) =O[atTop]
      fun n : ℕ => Real.log n := by
  sorry

/-- **Theorem 6** (`thm:6:supercritical`), (6.3). If `N(n) ~ cn` with `c > 1/2`, then
`M(ζ_{n,N(n)}) / n` tends to `(1 / 2c) (x(c) - x(c)² / 2)`. -/
theorem theorem6_supercritical (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) fun G => (components G : ℝ)) / n) atTop
      (𝓝 (1 / (2 * c) * (x c - x c ^ 2 / 2))) := by
  sorry

/-! ### Section 7. The size of the greatest tree -/

/-- **Theorem 7a** (`thm:7a:upper`), (7.1). Suppose `N(n) ~ cn` with `c > 0`, `c ≠ 1/2`, and let
`α_n = α(N(n)/n)`. If `ω_n` tends arbitrarily slowly to infinity, then the probability that the
greatest tree which is a component of `Γ_{n,N(n)}` has at least
`(1/α_n) (log n - (5/2) log log n) + ω_n` points tends to `0`. The paper has `α(c)` in the place of
`α_n`. -/
theorem theorem7a_upper (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G =>
      treeSize (alpha (N n / n)) n + ω n ≤ greatestTree G) atTop (𝓝 0) := by
  sorry

/-- **Theorem 7a** (`thm:7a:lower`), (7.2). With the same assumptions, the probability that the
greatest tree has at least `(1/α_n) (log n - (5/2) log log n) - ω_n` points tends to `1`. The paper
has `α(c)` in the place of `α_n`. -/
theorem theorem7a_lower (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G =>
      treeSize (alpha (N n / n)) n - ω n ≤ greatestTree G) atTop (𝓝 1) := by
  sorry

/-- **Theorem 7b** (`thm:7b`). If `N(n) ~ cn` with `c > 0`, `c ≠ 1/2`, then the number of isolated
trees of order `h = (1/α_n) (log n - (5/2) log log n) + l_n`, where `l_n` is bounded, has for large
`n` approximately a Poisson distribution with mean value `λ = α^{5/2} e^{-α l_n} / (2c √(2π))`. The
paper has `α(c)` in the place of `α_n = α(N(n)/n)` in `h`. -/
theorem theorem7b (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {h : ℕ → ℕ} {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) (j : ℕ) :
    Tendsto (fun n => (prob n (N n) fun G => treeCount (h n) G = j) -
      (alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) / (2 * c * √(2 * Real.pi))) ^ j *
        Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
          (2 * c * √(2 * Real.pi)))) / j.factorial) atTop (𝓝 0) := by
  sorry

/-- **Theorem 7b** (`thm:7b:from`). The number of isolated trees of order at least `h` has for large
`n` approximately a Poisson distribution with mean value
`μ = α^{5/2} e^{-α l_n} / (2c √(2π) (1 - e^{-α}))`. The paper has `α(c)` in the place of
`α_n = α(N(n)/n)` in `h`. -/
theorem theorem7b_from (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {h : ℕ → ℕ} {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) (j : ℕ) :
    Tendsto (fun n => (prob n (N n) fun G => treeCountFrom (h n) G = j) -
      (alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
        (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c)))) ^ j *
        Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
          (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c))))) / j.factorial) atTop (𝓝 0) := by
  sorry

/-- **Corollary** of Theorem 7b (`cor:7b`). The probability that `Γ_{n,N(n)}` does not contain an
isolated tree of order at least `h` is for large `n` approximately
`exp(-α^{5/2} e^{-α l_n} / (2c √(2π) (1 - e^{-α})))`. The paper has `α(c)` in the place of
`α_n = α(N(n)/n)` in `h`, and does not repeat the condition of Theorem 7b that `h` is an integer,
which is needed: for a fixed number `l` in the place of `l_n` the probability oscillates. -/
theorem corollary7b (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {h : ℕ → ℕ} {l : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) :
    Tendsto (fun n => (prob n (N n) fun G => ¬ h n ≤ greatestTree G) -
      Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l n)) /
        (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c)))))) atTop (𝓝 0) := by
  sorry

/-- **Theorem 7c** (`thm:7c:upper`), (7.11). If `N ~ n/2`, and `Δ_{n,N}` denotes the number of
points of the greatest isolated tree, then for any sequence `ω_n` tending to infinity the
probability of `Δ_{n,N} ≥ n^{2/3} ω_n` tends to `0`. -/
theorem theorem7c_upper (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => (n : ℝ) ^ (2 / 3 : ℝ) * ω n ≤ greatestTree G) atTop
      (𝓝 0) := by
  sorry

/-- **Theorem 7c** (`thm:7c:lower`), (7.12). If `N = n/2 + O(n^{2/3})`, then for any sequence `ω_n`
tending to infinity the probability of `Δ_{n,N} ≥ n^{2/3} / ω_n` tends to `1`. The paper assumes
only `N ~ n/2`. -/
theorem theorem7c_lower
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => (n : ℝ) ^ (2 / 3 : ℝ) / ω n ≤ greatestTree G) atTop
      (𝓝 1) := by
  sorry

/-- **Theorem 7d** (`thm:7d`). Let `τ(μ)` denote the number of isolated trees of order at least
`μ n^{2/3}` contained in `Γ_{n,N(n)}`, where `μ > 0` and `N(n) = n/2 + o(n^{2/3})`. The distribution
of `τ(μ)` tends to the law with the binomial moments
`(1/r!) ∫ ∏ (x_i^{-5/2} / √(2π)) exp(-(x_1 + … + x_r)³ / 6)`. The paper assumes only `N ~ n/2`, and
asserts a Poisson distribution, which this law is not. -/
theorem theorem7d {μ : ℝ} (hμ : 0 < μ)
    (hN : (fun n => (N n : ℝ) - n / 2) =o[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => treeCountFrom ⌈μ * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ G = j) atTop
      (𝓝 (criticalLaw μ j)) := by
  sorry

/-- **(7.16)** (`eq:7.16`). The limit of the mean value of the number of isolated trees of order at
least `μ n^{2/3}` is `(1 / 3√(12π)) ∫ e^{-x} x^{-3/2} dx`, over `x ≥ μ³/6`. The paper prints it
without the factor `1/3`. -/
theorem criticalMoment_one {μ : ℝ} (hμ : 0 < μ) :
    criticalMoment 1 μ = 1 / (3 * √(12 * Real.pi)) *
      ∫ y in Set.Ici (μ ^ 3 / 6), Real.exp (-y) / y ^ (3 / 2 : ℝ) := by
  sorry

/-- **Theorem 7d** (`thm:7d:not-poisson`). The limit distribution of `τ(μ)` is not a Poisson
distribution. -/
theorem criticalLaw_not_poisson {μ : ℝ} (hμ : 0 < μ) :
    ¬ ∃ a : ℝ, ∀ j : ℕ, criticalLaw μ j = a ^ j * Real.exp (-a) / j.factorial := by
  sorry

/-! ### Section 8. When is `Γ_{n,N}` a planar graph? -/

/-- The saturated even graph of type `(3, 3)` is not planar: it is a cycle of order `6` with its
three longest diagonals. -/
theorem not_isPlanar_completeBipartiteGraph :
    ¬ IsPlanar (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  sorry

/-- **Theorem 8a** (`thm:8a:mean`), (8.5). If `N(n) = (n + λ√n)/2 + o(√n)`, then the mean number of
cycles with exactly `d ≥ 1` diagonals tends to `ϱ`. The constants of `ϱ` differ from those that the
paper prints (`diagonalMean`). -/
theorem theorem8a_mean {d : ℕ} (hd : 1 ≤ d) {l : ℝ}
    (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2))) :
    Tendsto (fun n => mean n (N n) fun G => (diagonalCycles d G : ℝ)) atTop
      (𝓝 (diagonalMean d l)) := by
  sorry

/-- **Theorem 8a** (`thm:8a`), and the second half of the remark that follows it
(`s8:remark:below`). If `N ≤ n/2 + O(n^{2/3})`, then with probability tending to `1` no cycle
contained in `Γ_{n,N(n)}` has a diagonal. The paper asserts, for `N(n) = (n + λ√n)/2 + o(√n)`, that
the number of cycles with exactly `d` diagonals has in the limit the Poisson distribution with mean
value `ϱ`, which is false: the mean value comes from rare events. -/
theorem theorem8a {a : ℝ}
    (hN : ∀ᶠ n in atTop, (N n : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ)) :
    Tendsto (fun n => prob n (N n) fun G => ∃ d, 1 ≤ d ∧ 0 < diagonalCycles d G) atTop (𝓝 0) := by
  sorry

/-- **Theorem 8a** (`thm:8a:not-poisson`). For `N(n) = (n + λ√n)/2 + o(√n)` the number of cycles
with exactly `d ≥ 1` diagonals does not have in the limit a Poisson distribution with a positive
mean value. -/
theorem theorem8a_not_poisson {d : ℕ} (hd : 1 ≤ d) {l : ℝ}
    (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2))) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ¬ ∀ j : ℕ, Tendsto (fun n => prob n (N n) fun G => diagonalCycles d G = j) atTop
      (𝓝 (ϱ ^ j * Real.exp (-ϱ) / j.factorial)) := by
  sorry

/-- **Theorem 8b** (`thm:8b:planar`), first part. If `N(n) ~ cn` with `0 < c < 1/2`, the probability
that the graph `Γ_{n,N(n)}` is planar tends to `1`. -/
theorem theorem8b_planar (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) IsPlanar) atTop (𝓝 1) := by
  sorry

/-- **Theorem 8b** (`thm:8b:nonplanar`), second part. If `N(n) ~ cn` with `c > 1/2`, the probability
that the graph `Γ_{n,N(n)}` is planar tends to `0`. -/
theorem theorem8b_nonplanar (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) IsPlanar) atTop (𝓝 0) := by
  sorry

/-- **Section 8** (`s8:planar:above`). If `(N(n) - n/2) / n^{2/3}` tends to infinity, the
probability that `Γ_{n,N(n)}` is planar tends to `0`. The paper asserts it for `N(n) = n/2 + ω_n √n`
with `ω_n → ∞`, which is false: for `N = n/2 + O(n^{2/3})` the random graph is a union of trees and
of components with one cycle with a probability that does not tend to `0`. -/
theorem tendsto_prob_isPlanar_zero (hN : Admissible N)
    (h : Tendsto (fun n => ((N n : ℝ) - n / 2) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop) :
    Tendsto (fun n => prob n (N n) IsPlanar) atTop (𝓝 0) := by
  sorry

/-! ### Section 9. On the growth of the greatest component -/

/-- **Theorem 9a** (`thm:9a`). Let `N₁(n) ~ (c - ε) n` and `N₂(n) ~ cn`, where `ε > 0` and
`c - ε ≥ 1/2`. For any `δ` with `0 < δ < 1`, provided that `A ≥ 50 / (ε² δ²)`, with probability
tending to `1` more than `(1 - δ) H_{n,N₁(n)}(A)` of the points of `𝓗_{n,N₁(n)}(A)` are contained in
the same component of `Γ_{n,N₂(n)}`. -/
theorem theorem9a {c ε δ A : ℝ} (hε : 0 < ε) (hc : 1 / 2 ≤ c - ε) (hδ : 0 < δ) (hδ' : δ < 1)
    (hA : 50 / (ε ^ 2 * δ ^ 2) ≤ A) {N₁ N₂ : ℕ → ℕ}
    (h₁ : Tendsto (fun n => (N₁ n : ℝ) / n) atTop (𝓝 (c - ε)))
    (h₂ : Tendsto (fun n => (N₂ n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => probOrder n fun σ => ∃ C : (σ.graph (N₂ n)).ConnectedComponent,
      (1 - δ) * (largePoints A (σ.graph (N₁ n))).ncard <
        (largePoints A (σ.graph (N₁ n)) ∩ C.supp).ncard) atTop (𝓝 1) := by
  sorry

/-- **Theorem 9b** (`thm:9b`). Let `ϱ_{n,N}` denote the size of the greatest component of `Γ_{n,N}`.
If `N(n) ~ cn` with `c > 1/2`, then for any `η > 0` the quotient `ϱ_{n,N(n)} / n` differs from
`G(c) = 1 - x(c) / 2c` by less than `η`, with probability tending to `1`. -/
theorem theorem9b (hc : 1 / 2 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {η : ℝ}
    (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => |(greatestComponent G : ℝ) / n - giant c| < η) atTop
      (𝓝 1) := by
  sorry

/-- **Theorem 9c** (`thm:9c`). If `N₁(n) ~ cn` with `c > 0` and `N₂(n) ~ (c + t) n` with `t > 0`,
the probability that an isolated tree of order `k` which is present in `Γ_{n,N₁(n)}` still remains
an isolated tree in `Γ_{n,N₂(n)}` tends to `e^{-2kt}`. Thus the life-time of the tree, divided by
`n`, has in the limit the exponential distribution with mean value `1/2k`. The limit does not depend
on `c`. The probability depends neither on the age of the tree nor on the rest of the graph (the
library proves this as `Erdos1960.probNew_isIsolated`). -/
theorem theorem9c (hk : 1 ≤ k) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) {N₁ N₂ : ℕ → ℕ}
    (h₁ : Tendsto (fun n => (N₁ n : ℝ) / n) atTop (𝓝 c))
    (h₂ : Tendsto (fun n => (N₂ n : ℝ) / n) atTop (𝓝 (c + t))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S ∈ trees k n,
      |probOrder n (fun σ => IsIsolated S (σ.graph (N₁ n)) ∧ IsIsolated S (σ.graph (N₂ n))) /
        probOrder n (fun σ => IsIsolated S (σ.graph (N₁ n))) - Real.exp (-2 * k * t)| < ε := by
  sorry

/-! ### Section 10. Remarks and some unsolved problems -/

/-- **Theorem 10** (`thm:10`), (10.2). If `N(n) / (n log n)` tends to infinity, then for any `ε > 0`
the least degree of the points of `Γ_{n,N(n)}` is positive, and its quotient with the greatest one
differs from `1` by less than `ε`, with probability tending to `1`. -/
theorem theorem10 (hN : Admissible N)
    (h : Tendsto (fun n : ℕ => N n / (n * Real.log n)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => prob n (N n) fun G => 0 < minDeg G ∧
      |(maxDeg G : ℝ) / minDeg G - 1| < ε) atTop (𝓝 1) := by
  sorry

/-- **Theorem 10** (`thm:10:poisson`), (10.3). For `N(n) ~ cn` with `c > 0`, the degree of any given
point has in the limit the Poisson distribution with mean value `2c`. -/
theorem theorem10_poisson (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (j : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : Fin n, |prob n (N n) (fun G => deg G v = j) -
      (2 * c) ^ j * Real.exp (-(2 * c)) / j.factorial| < ε := by
  sorry

end Erdos1960Challenge
