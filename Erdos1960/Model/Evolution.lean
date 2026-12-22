module

public import Erdos1960.Model.Prob
public import Mathlib.Data.Fintype.Perm

/-! # The evolution of a random graph

The paper's second description of `Γ_{n,N}`: the edges are chosen one after another, each among the
pairs that are not yet edges, all of them equally probable. The process is the uniform law on the
orders in which the `binom(n, 2)` pairs can be chosen; its graph after `N` steps is `Γ_{n,N}`. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N : ℕ}

/-- An order in which the pairs of `Fin n` are chosen. -/
abbrev Order (n : ℕ) : Type := Fin (n.choose 2) ≃ pairs n

/-- The graph after `N` steps. -/
def Order.graph (σ : Order n) (N : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e | ∃ i : Fin (n.choose 2), i.val < N ∧ (σ i : Sym2 (Fin n)) = e}

open Classical in
/-- The probability of an event of the evolution. -/
noncomputable def probOrder (n : ℕ) (A : Order n → Prop) : ℝ :=
  (#{σ : Order n | A σ} : ℝ) / Fintype.card (Order n)

/-- **Introduction** (`process:step`). If `k` edges are fixed, each of the remaining
`binom(n, 2) - k` pairs has the same probability to be chosen as the next one. -/
theorem process_step (e : ℕ → Sym2 (Fin n)) {k : ℕ} (hk : k < n.choose 2)
    (he : ∀ i ≤ k, e i ∈ pairs n) (hinj : Set.InjOn e (Set.Iic k)) :
    probOrder n (fun σ => ∀ i : Fin (n.choose 2), i.val ≤ k → (σ i : Sym2 (Fin n)) = e i) =
      probOrder n (fun σ => ∀ i : Fin (n.choose 2), i.val < k → (σ i : Sym2 (Fin n)) = e i) /
        (n.choose 2 - k : ℕ) := by
  sorry

/-- **Introduction** (`process`). After `N` steps the graph of the evolution is the random graph
`Γ_{n,N}`. -/
theorem process (h : N ≤ n.choose 2) (A : SimpleGraph (Fin n) → Prop) :
    probOrder n (fun σ => A (σ.graph N)) = prob n N A := by
  sorry

/-- The graph of the evolution grows. -/
theorem Order.graph_mono (σ : Order n) : Monotone σ.graph := by
  sorry

/-- A property that more edges cannot destroy has a probability that increases with `N`. -/
theorem prob_mono_edges {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (h₂ : N₂ ≤ n.choose 2)
    {A : SimpleGraph (Fin n) → Prop} (hA : ∀ G H, G ≤ H → A G → A H) :
    prob n N₁ A ≤ prob n N₂ A := by
  sorry

end Erdos1960
