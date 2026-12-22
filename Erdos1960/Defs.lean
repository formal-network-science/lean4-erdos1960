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

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Erdos1960/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean and Mathlib, and nothing from this
project or from any other repository of the collection. -/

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

/-- `D²_{n,N}(X)`: the variance of `X` over the graphs with `n` vertices and `N` edges. -/
noncomputable def variance (n N : ℕ) (X : SimpleGraph (Fin n) → ℝ) : ℝ :=
  mean n N fun G => (X G - mean n N X) ^ 2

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

/-- `(A₁(n), A₂(n))` is a pair of sharp threshold functions of the property `P`: both tend
monotonically to `+∞`, `A₂(n) / A₁(n)` tends to `0`, and (3) holds. -/
structure IsSharpThreshold (P : ∀ n, SimpleGraph (Fin n) → Prop) (A₁ A₂ : ℕ → ℝ) : Prop where
  /-- `A₁(n)` is monotone. -/
  monotone₁ : Monotone A₁
  /-- `A₂(n)` is monotone. -/
  monotone₂ : Monotone A₂
  /-- `A₁(n)` tends to `+∞`. -/
  tendsto₁ : Tendsto A₁ atTop atTop
  /-- `A₂(n)` tends to `+∞`. -/
  tendsto₂ : Tendsto A₂ atTop atTop
  /-- `A₂(n)` is of smaller order than `A₁(n)`. -/
  ratio : Tendsto (fun n => A₂ n / A₁ n) atTop (𝓝 0)
  /-- Far below `A₁(n)`, on the scale `A₂(n)`, the probability tends to `0`. -/
  zero : ∀ N : ℕ → ℕ, Admissible N → Tendsto (fun n => (N n - A₁ n) / A₂ n) atTop atBot →
    Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 0)
  /-- Far above `A₁(n)`, on the scale `A₂(n)`, the probability tends to `1`. -/
  one : ∀ N : ℕ → ℕ, Admissible N → Tendsto (fun n => (N n - A₁ n) / A₂ n) atTop atTop →
    Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 1)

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

/-- `γ_k`: the number of cycles of order `k` contained in `G`. -/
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

/-- `Δ_{n,N}`: the number of points of the greatest tree which is a component of `G`. -/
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

/-- `γ*_k`: the number of isolated cycles of order `k` in `G`, the components that are cycles with
`k` points. -/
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

/-- **(8.2)** (`eq:8.2`). `ϱ = (1 / (2 · 8^d d!)) ∫ y^{2d-1} e^{λy/2 - y²/2} dy`, over `y ≥ 0`. -/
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
