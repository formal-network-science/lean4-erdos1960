module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

/-! # The cyclomatic number

C. Berge, *Théorie des graphes et ses applications*, Dunod, Paris, 1958 (the paper's [4]), p. 28 and
p. 29: the cyclomatic number of a graph is the maximal number of its independent cycles. This
generalizes Euler's theorem on polyhedra. -/

@[expose] public section

namespace External.Berge1958

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The vector of a closed walk: for every ordered pair `(a, b)`, how many times the walk goes from
`a` to `b` minus how many times it goes from `b` to `a`. -/
def cycleVector {v : V} (p : G.Walk v v) (e : V × V) : ℝ :=
  ((p.darts.map fun d => d.toProd).count e : ℝ) - (p.darts.map fun d => d.toProd).count e.swap

/-- **[4], p. 29** (`fn:2`). The cyclomatic number `N - n + ζ` of a graph with `n` points, `N` edges
and `ζ` components is the maximal number of independent cycles, that is, of cycles whose vectors are
linearly independent. -/
theorem cyclomaticNumber [Finite V] :
    IsGreatest {m | ∃ S : Finset (V × V → ℝ), #S = m ∧
      (∀ w ∈ S, ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ w = cycleVector p) ∧
      LinearIndependent ℝ (fun w : S => (w : V × V → ℝ))}
      (G.edgeSet.ncard + Nat.card G.ConnectedComponent - Nat.card V) := by
  sorry

end External.Berge1958
