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

/-! ### The calculus of probabilities in the evolution -/

theorem probOrder_nonneg (A : Order n → Prop) : 0 ≤ probOrder n A := by
  sorry

theorem probOrder_le_one (A : Order n → Prop) : probOrder n A ≤ 1 := by
  sorry

theorem probOrder_mono {A B : Order n → Prop} (h : ∀ σ, A σ → B σ) :
    probOrder n A ≤ probOrder n B := by
  sorry

theorem probOrder_not (A : Order n → Prop) :
    probOrder n (fun σ => ¬ A σ) = 1 - probOrder n A := by
  sorry

theorem probOrder_or_le (A B : Order n → Prop) :
    probOrder n (fun σ => A σ ∨ B σ) ≤ probOrder n A + probOrder n B := by
  sorry

theorem probOrder_exists_le {ι : Type*} (s : Finset ι) (A : ι → Order n → Prop) :
    probOrder n (fun σ => ∃ i ∈ s, A i σ) ≤ ∑ i ∈ s, probOrder n (A i) := by
  sorry

/-- A property that more edges cannot destroy has a probability that increases with `N`. -/
theorem prob_mono_edges {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (h₂ : N₂ ≤ n.choose 2)
    {A : SimpleGraph (Fin n) → Prop} (hA : ∀ G H, G ≤ H → A G → A H) :
    prob n N₁ A ≤ prob n N₂ A := by
  sorry

/-- A number that more edges do not lower has a mean value that increases with `N`. -/
theorem mean_mono_edges {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (h₂ : N₂ ≤ n.choose 2)
    {X : SimpleGraph (Fin n) → ℝ} (hX : ∀ G H, G ≤ H → X G ≤ X H) :
    mean n N₁ X ≤ mean n N₂ X := by
  sorry

/-! ### New edges

When the graph after `N₁` steps is known, the edges of the steps from `N₁ + 1` to `N₂` are a set of
`N₂ - N₁` pairs among those that are not yet edges, and all these sets are equally probable. -/

open Classical in
/-- The pairs that are not yet edges of `G`. -/
noncomputable def newPairs (G : SimpleGraph (Fin n)) : Finset (Sym2 (Fin n)) :=
  {e ∈ pairs n | e ∉ G.edgeSet}

theorem card_newPairs {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N) :
    #(newPairs G) = n.choose 2 - N := by
  sorry

open Classical in
/-- The probability, when `G` is the graph after some steps, that the set `S` of the next `s` edges
has the property `B`. -/
noncomputable def probNew (s : ℕ) (G : SimpleGraph (Fin n))
    (B : Finset (Sym2 (Fin n)) → Prop) : ℝ :=
  (#{S ∈ (newPairs G).powersetCard s | B S} : ℝ) /
    #((newPairs G).powersetCard s)

/-- The joint law of the graphs after `N₁` and after `N₂` steps. -/
theorem probOrder_two_steps {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (h₂ : N₂ ≤ n.choose 2)
    (A : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop) :
    probOrder n (fun σ => A (σ.graph N₁) (σ.graph N₂)) = mean n N₁ fun G =>
      probNew (N₂ - N₁) G fun S => A G (G ⊔ SimpleGraph.fromEdgeSet S) := by
  sorry

theorem probNew_nonneg (s : ℕ) (G : SimpleGraph (Fin n)) (B : Finset (Sym2 (Fin n)) → Prop) :
    0 ≤ probNew s G B := by
  sorry

theorem probNew_le_one (s : ℕ) (G : SimpleGraph (Fin n)) (B : Finset (Sym2 (Fin n)) → Prop) :
    probNew s G B ≤ 1 := by
  sorry

theorem probNew_mono {s : ℕ} {G : SimpleGraph (Fin n)} {B C : Finset (Sym2 (Fin n)) → Prop}
    (h : ∀ S : Finset (Sym2 (Fin n)), #S = s → S ⊆ newPairs G → B S → C S) :
    probNew s G B ≤ probNew s G C := by
  sorry

theorem probNew_exists_le {ι : Type*} (t : Finset ι) (s : ℕ) (G : SimpleGraph (Fin n))
    (B : ι → Finset (Sym2 (Fin n)) → Prop) :
    probNew s G (fun S => ∃ i ∈ t, B i S) ≤ ∑ i ∈ t, probNew s G (B i) := by
  sorry

/-- The probability that none of the next `s` edges is in a given set `P` of pairs that are not yet
edges is at most `e^{-s |P| / binom(n, 2)}`. -/
theorem probNew_disjoint_le {G : SimpleGraph (Fin n)} {P : Finset (Sym2 (Fin n))}
    (hP : P ⊆ newPairs G) (s : ℕ) :
    probNew s G (fun S => Disjoint S P) ≤ Real.exp (-(s * #P / n.choose 2 : ℝ)) := by
  sorry

/-- The probability that the next `s` edges contain a given set `T` of pairs is at most
`(s / (binom(n, 2) - N))^{|T|}`, where `N` is the number of edges of `G`. -/
theorem probNew_subset_le {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N) {s : ℕ}
    (hs : N + s ≤ n.choose 2) (T : Finset (Sym2 (Fin n))) :
    probNew s G (fun S => T ⊆ S) ≤ ((s : ℝ) / (n.choose 2 - N)) ^ #T := by
  sorry

end Erdos1960
