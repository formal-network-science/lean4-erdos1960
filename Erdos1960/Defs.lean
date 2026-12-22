module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Erdos1960/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean and Mathlib, and nothing from this
project or from any other repository of the collection. -/

@[expose] public section

-- BEGIN shared definitions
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

end Erdos1960
-- END shared definitions
