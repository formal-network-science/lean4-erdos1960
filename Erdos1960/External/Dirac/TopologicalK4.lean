module

public import Erdos1960.Basic.Contraction
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Set.Card

/-! # Dirac's theorem on topological complete graphs of order 4

G. Dirac's result, which the paper quotes as unpublished: a graph with `n ≥ 2` points and at least
`2n - 2` edges contains a topological complete graph of order `4`. It was published in G. A. Dirac,
*In abstrakten Graphen vorhandene vollständige 4-Graphen und ihre Unterteilungen*, Mathematische
Nachrichten 22 (1960) 61-85. -/

@[expose] public section

/-- `G` contains a topological complete graph of order `k`: `k` points such that any two of them can
be connected by a path, and these paths do not intersect except in their endpoints. -/
def SimpleGraph.ContainsTopologicalComplete {V : Type*} (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ (φ : Fin k ↪ V) (p : ∀ i j, G.Walk (φ i) (φ j)), (∀ i j, i < j → (p i j).IsPath) ∧
    (∀ i j l, i < j → φ l ∈ (p i j).support → l = i ∨ l = j) ∧
    ∀ i j i' j', i < j → i' < j' → (i, j) ≠ (i', j') →
      ∀ v ∈ (p i j).support, v ∈ (p i' j').support → v ∈ Set.range φ

namespace External.Dirac

/-- A graph with `n ≥ 2` points and at least `2n - 2` edges contains a topological complete graph of
order `4`. -/
theorem _root_.SimpleGraph.containsTopologicalComplete_four {V : Type*} [Finite V]
    {G : SimpleGraph V} (hn : 2 ≤ Nat.card V) (h : 2 * Nat.card V - 2 ≤ G.edgeSet.ncard) :
    G.ContainsTopologicalComplete 4 := by
  classical
  obtain ⟨S, hS⟩ := SimpleGraph.exists_isModel_four _ G rfl hn h
  have hdeg : ∀ i, Nonempty ((⊤ : SimpleGraph (Fin 4)).neighborSet i ↪ Fin 3) := by
    intro i
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.complete_graph_degree]
    simp
  obtain ⟨φ, p, hφ, hp, hsupp, hmeet⟩ := hS.exists_paths hdeg
  have hS' : ∀ {i j v}, v ∈ S i → v ∈ S j → i = j := fun {i j v} hi hj => by
    by_contra hne
    exact Set.disjoint_left.1 (hS.disjoint i j hne) hi hj
  let q : ∀ i j, G.Walk (φ i) (φ j) := fun i j =>
    if h : i = j then SimpleGraph.Walk.nil.copy rfl (congrArg φ h) else p i j h
  have hq : ∀ i j (h : i < j), q i j = p i j h.ne := fun i j h => by simp [q, h.ne]
  refine ⟨⟨φ, fun i j hij => hS' (hφ i) (hij ▸ hφ j)⟩, q, fun i j hij => hq i j hij ▸ hp _ _ _,
    fun i j l hij hl => ?_, fun i j i' j' hij hij' hne v hv hv' => ?_⟩
  · rw [hq i j hij] at hl
    exact (hsupp _ _ _ _ hl).imp (hS' (hφ l)) (hS' (hφ l))
  · rw [hq i j hij] at hv
    rw [hq i' j' hij'] at hv'
    have hne' : s(i, j) ≠ s(i', j') := by
      intro h'
      rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hne rfl, hij.not_gt hij']
    obtain ⟨k, -, -, rfl⟩ := hmeet i j hij.ne i' j' hij'.ne hne' v hv hv'
    exact ⟨k, rfl⟩

/-- **Dirac** (`Dirac`). If `N ≥ 2n - 2`, where `n ≥ 2`, then every graph with `n` points and `N`
edges contains a topological complete graph of order `4`.

The argument is not taken from Dirac's paper. By induction on the number of points, such a graph has
four disjoint connected sets of points, any two of them joined by an edge: an edge whose end points
have at most one common neighbour is contracted, and if there is no such edge, the neighbours of a
point `x` contain three such sets, to which `{x}` is added. In each of the four sets, three paths
from one point lead to the ends of the three edges that leave the set; together they form the
topological complete graph. -/
theorem containsTopologicalComplete_four {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (h : 2 * n - 2 ≤ G.edgeSet.ncard) : G.ContainsTopologicalComplete 4 :=
  SimpleGraph.containsTopologicalComplete_four (by simpa using hn) (by simpa using h)

end External.Dirac
