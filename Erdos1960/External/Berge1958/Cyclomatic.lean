module

public import Erdos1960.External.Berge1958.AddEdge
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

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

/-! ### The vector of a walk -/

/-- The vector of one step from `a` to `b`. -/
private def stepVector (a b : V) (e : V × V) : ℝ :=
  (if e = (a, b) then 1 else 0) - if e = (b, a) then 1 else 0

private theorem stepVector_swap (a b : V) :
    (stepVector b a : V × V → ℝ) = -stepVector a b := by
  funext e
  simp [stepVector]

/-- The vector of a walk, closed or not. -/
private def walkVector {a b : V} (p : G.Walk a b) (e : V × V) : ℝ :=
  ((p.darts.map fun d => d.toProd).count e : ℝ) - (p.darts.map fun d => d.toProd).count e.swap

private theorem walkVector_nil (a : V) :
    (walkVector (.nil : G.Walk a a) : V × V → ℝ) = 0 := by
  funext e
  simp [walkVector]

private theorem walkVector_cons {a b c : V} (h : G.Adj a b) (p : G.Walk b c) :
    (walkVector (.cons h p) : V × V → ℝ) = stepVector a b + walkVector p := by
  funext e
  have h1 : (a, b) = e ↔ e = (a, b) := eq_comm
  have h2 : (a, b) = e.swap ↔ e = (b, a) := by
    rw [eq_comm, Prod.swap_eq_iff_eq_swap, Prod.swap_prod_mk]
  simp only [walkVector, stepVector, SimpleGraph.Walk.darts_cons, List.map_cons, List.count_cons,
    Pi.add_apply, beq_iff_eq, h1, h2]
  push_cast
  ring

private theorem walkVector_append {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    (walkVector (p.append q) : V × V → ℝ) = walkVector p + walkVector q := by
  induction p with
  | nil => rw [SimpleGraph.Walk.nil_append, walkVector_nil, zero_add]
  | cons h p ih =>
    rw [SimpleGraph.Walk.cons_append, walkVector_cons, walkVector_cons, ih, add_assoc]

private theorem walkVector_reverse {a b : V} (p : G.Walk a b) :
    (walkVector p.reverse : V × V → ℝ) = -walkVector p := by
  induction p with
  | nil => rw [SimpleGraph.Walk.reverse_nil, walkVector_nil, neg_zero]
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkVector_append, walkVector_cons, walkVector_cons,
      walkVector_nil, ih, stepVector_swap]
    abel

private theorem walkVector_transfer {G' : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (h : ∀ e ∈ p.edges, e ∈ G'.edgeSet) :
    (walkVector (p.transfer G' h) : V × V → ℝ) = walkVector p := by
  induction p with
  | nil => rfl
  | cons hab p ih =>
    have h1 := ih fun e he => h e (by simp [he])
    rw [walkVector_cons, ← h1]
    exact walkVector_cons (G := G') (h s(_, _) (by simp)) _

/-- The vector of a walk of `G` vanishes on the pairs that are not edges of `G`. -/
private theorem walkVector_apply_of_not_adj {a b : V} (p : G.Walk a b) {x y : V}
    (h : ¬ G.Adj x y) : walkVector p (x, y) = 0 := by
  induction p with
  | nil => rw [walkVector_nil]; rfl
  | @cons a b c hab p ih =>
    rw [walkVector_cons, Pi.add_apply, ih, add_zero, stepVector, ite_eq_right, ite_eq_right,
      sub_zero]
    · rintro h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      exact h hab.symm
    · rintro h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      exact h hab

/-! ### The space of the cycles -/

/-- The space that the vectors of the cycles of `G` span. -/
private def cycleSpace (G : SimpleGraph V) : Submodule ℝ (V × V → ℝ) :=
  Submodule.span ℝ {w | ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ w = cycleVector p}

/-- An edge `uv` and a path from `v` to `u` make a cycle, or the path is the edge itself. -/
private theorem stepVector_add_mem {a b : V} (h : G.Adj a b) (p : G.Walk b a) (hp : p.IsPath) :
    stepVector a b + walkVector p ∈ cycleSpace G := by
  by_cases he : s(a, b) ∈ p.edges
  · have h0 : stepVector a b + walkVector p = 0 := by
      cases p with
      | nil => exact absurd h (G.irrefl)
      | @cons _ c _ hbc q =>
        rw [SimpleGraph.Walk.cons_isPath_iff] at hp
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
        rcases he with he | he
        · have hc : c = a := by
            rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨h1, -⟩
            · rfl
            · exact h1.symm
          subst hc
          have hq := (SimpleGraph.Walk.isPath_iff_nil.1 hp.1)
          rw [walkVector_cons, SimpleGraph.Walk.eq_nil_iff_nil.2 hq, walkVector_nil,
            stepVector_swap]
          simp
        · exact absurd (SimpleGraph.Walk.snd_mem_support_of_mem_edges q he) hp.2
    rw [h0]
    exact Submodule.zero_mem _
  · rw [← walkVector_cons h p]
    exact Submodule.subset_span ⟨a, _, SimpleGraph.Path.cons_isCycle ⟨p, hp⟩ h he, rfl⟩

/-- When the points between two passages through the same point are left out of a walk, its vector
changes by a sum of vectors of cycles. -/
private theorem walkVector_sub_bypass_mem {a b : V} (p : G.Walk a b) :
    walkVector p - walkVector p.bypass ∈ cycleSpace G := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.bypass, sub_self]
    exact Submodule.zero_mem _
  | @cons a b c hab p ih =>
    dsimp only [SimpleGraph.Walk.bypass]
    split_ifs with hs
    · have h1 := stepVector_add_mem hab (p.bypass.takeUntil a hs)
        (p.bypass_isPath.takeUntil hs)
      have h2 : walkVector p.bypass = walkVector (p.bypass.takeUntil a hs) +
          walkVector (p.bypass.dropUntil a hs) := by
        rw [← walkVector_append, SimpleGraph.Walk.take_spec]
      have h3 := Submodule.add_mem _ h1 ih
      rw [h2] at h3
      rw [walkVector_cons]
      convert h3 using 1
      abel
    · rw [walkVector_cons, walkVector_cons, add_sub_add_left_eq_sub]
      exact ih

/-- The vector of every closed walk is a sum of vectors of cycles. -/
private theorem walkVector_mem_of_closed {a : V} (p : G.Walk a a) :
    walkVector p ∈ cycleSpace G := by
  have h := walkVector_sub_bypass_mem p
  rwa [SimpleGraph.Walk.eq_nil_iff_nil.2 p.nil_bypass, walkVector_nil, sub_zero] at h

private theorem cycleSpace_mono {G' : SimpleGraph V} (h : G ≤ G') :
    cycleSpace G ≤ cycleSpace G' := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v, p, -, rfl⟩
  have := walkVector_mem_of_closed (p.transfer G' fun e he =>
    SimpleGraph.edgeSet_mono h (p.edges_subset_edgeSet he))
  rwa [walkVector_transfer] at this

/-! ### Adding an edge -/

variable {u v : V}

/-- No cycle passes through a new edge that connects two components. -/
private theorem cycleSpace_sup_edge_of_not_reachable (h : ¬ G.Reachable u v) :
    cycleSpace (G ⊔ SimpleGraph.edge u v) = cycleSpace G := by
  refine le_antisymm (Submodule.span_le.2 ?_) (cycleSpace_mono le_sup_left)
  rintro _ ⟨a, p, hp, rfl⟩
  have h1 : s(u, v) ∉ p.edges := SimpleGraph.IsBridge.notMem_edges_of_isCycle
    (SimpleGraph.isBridge_sup_edge.2 (SimpleGraph.IsBridge.of_not_reachable h)) hp
  have h2 : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    intro e he
    have h3 := p.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_sup, SimpleGraph.edge, SimpleGraph.edgeSet_fromEdgeSet] at h3
    rcases h3 with h3 | h3
    · exact h3
    · exact absurd (h3.1 ▸ he) h1
  have := walkVector_mem_of_closed (p.transfer G h2)
  rwa [walkVector_transfer] at this

/-- When `q` is a walk from `v` to `u`, a walk that uses the new edge `uv` is replaced by a walk
of the old graph with the same ends, and its vector changes by a multiple of the vector of the
closed walk made of the new edge and of `q`. -/
private theorem exists_walk_sub_eq_smul (q : G.Walk v u) {a b : V}
    (p : (G ⊔ SimpleGraph.edge u v).Walk a b) : ∃ (r : G.Walk a b) (t : ℝ),
      (walkVector p : V × V → ℝ) = walkVector r + t • (stepVector u v + walkVector q) := by
  induction p with
  | nil => exact ⟨.nil, 0, by rw [walkVector_nil, walkVector_nil, zero_smul, zero_add]⟩
  | @cons a c b hac p ih =>
    obtain ⟨r, t, ih⟩ := ih
    have hac' := hac
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hac'
    rcases hac' with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    · exact ⟨.cons h r, t, by rw [walkVector_cons, walkVector_cons, ih, add_assoc]⟩
    · refine ⟨q.reverse.append r, t + 1, ?_⟩
      rw [walkVector_cons, walkVector_append, walkVector_reverse, ih, add_smul, one_smul]
      abel
    · refine ⟨q.append r, t - 1, ?_⟩
      rw [walkVector_cons, walkVector_append, ih, stepVector_swap, sub_smul, one_smul]
      abel

/-- A new edge `uv` between two points of one component adds one dimension: every vector of cycles
is the sum of a vector that comes from the old graph and of a multiple of the vector of a closed
walk through the new edge, and the latter does not come from the old graph, because it does not
vanish on the new edge. -/
private theorem finrank_cycleSpace_sup_edge_of_reachable [Finite V] (huv : u ≠ v)
    (hn : ¬ G.Adj u v) (h : G.Reachable u v) :
    Module.finrank ℝ (cycleSpace (G ⊔ SimpleGraph.edge u v)) =
      Module.finrank ℝ (cycleSpace G) + 1 := by
  obtain ⟨q⟩ := h.symm
  have hadj : (G ⊔ SimpleGraph.edge u v).Adj u v :=
    SimpleGraph.sup_adj .. |>.2 (Or.inr (SimpleGraph.edge_adj .. |>.2 ⟨Or.inl ⟨rfl, rfl⟩, huv⟩))
  have hle : G ≤ G ⊔ SimpleGraph.edge u v := le_sup_left
  have hw : stepVector u v + walkVector q ∉ cycleSpace G := by
    intro hw
    have h1 : ∀ w ∈ cycleSpace G, w (u, v) = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ rfl ?_ ?_ hw
      · rintro _ ⟨a, p, -, rfl⟩
        exact walkVector_apply_of_not_adj p hn
      · intro x y _ _ hx hy
        rw [Pi.add_apply, hx, hy, add_zero]
      · intro c x _ hx
        rw [Pi.smul_apply, hx, smul_zero]
    have h2 := h1 _ hw
    rw [Pi.add_apply, walkVector_apply_of_not_adj q hn, stepVector, ite_eq_left rfl,
      ite_eq_right fun h => huv (Prod.mk.inj h).1] at h2
    norm_num at h2
  rw [← Submodule.finrank_sup_span_singleton hw]
  suffices h1 : cycleSpace (G ⊔ SimpleGraph.edge u v) =
      cycleSpace G ⊔ Submodule.span ℝ {stepVector u v + walkVector q} by rw [h1]
  refine le_antisymm (Submodule.span_le.2 ?_) (sup_le (cycleSpace_mono hle) ?_)
  · rintro _ ⟨a, p, -, rfl⟩
    obtain ⟨r, t, hr⟩ := exists_walk_sub_eq_smul q p
    change walkVector p ∈ _
    rw [hr]
    exact Submodule.add_mem_sup (walkVector_mem_of_closed r)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · rw [Submodule.span_singleton_le_iff_mem]
    have := walkVector_mem_of_closed (SimpleGraph.Walk.cons hadj (q.transfer _ fun e he =>
      SimpleGraph.edgeSet_mono hle (q.edges_subset_edgeSet he)))
    rwa [walkVector_cons, walkVector_transfer] at this

/-- The dimension of the space of the cycles, by adding the edges one after another. -/
private theorem finrank_cycleSpace [Finite V] (G : SimpleGraph V) :
    Module.finrank ℝ (cycleSpace G) + Nat.card V =
      G.edgeSet.ncard + Nat.card G.ConnectedComponent := by
  refine edge_induction (P := fun G => Module.finrank ℝ (cycleSpace G) + Nat.card V =
    G.edgeSet.ncard + Nat.card G.ConnectedComponent) ?_ ?_ G
  · have h1 : cycleSpace (⊥ : SimpleGraph V) = ⊥ := by
      refine Submodule.span_eq_bot.2 ?_
      rintro _ ⟨a, p, hp, rfl⟩
      exact absurd hp (SimpleGraph.isAcyclic_bot p)
    have h2 := (SimpleGraph.isAcyclic_bot (V := V)).ncard_edgeSet_add_card_connectedComponent
    rw [h1, finrank_bot, h2, zero_add]
  · intro G u v huv hn ih
    rw [ncard_edgeSet_sup_edge huv hn]
    by_cases h : G.Reachable u v
    · rw [finrank_cycleSpace_sup_edge_of_reachable huv hn h,
        card_connectedComponent_sup_edge_of_reachable h]
      omega
    · have := card_connectedComponent_sup_edge_of_not_reachable h
      rw [cycleSpace_sup_edge_of_not_reachable h]
      omega

/-- **[4], p. 29** (`fn:2`). The cyclomatic number `N - n + ζ` of a graph with `n` points, `N` edges
and `ζ` components is the maximal number of independent cycles, that is, of cycles whose vectors are
linearly independent.

The edges are added one after another. A new edge that connects two components belongs to no cycle,
and the number `N - n + ζ` does not change. When a new edge joins two points of one component, the
number `N - n + ζ` increases by `1`, and so does the dimension of the space that the vectors of the
cycles span: a cycle through the new edge is independent of the old ones, and a vector of cycles
that vanishes on the new edge comes from the old graph. A maximal set of independent cycles is a
basis of this space. -/
theorem cyclomaticNumber [Finite V] :
    IsGreatest {m | ∃ S : Finset (V × V → ℝ), #S = m ∧
      (∀ w ∈ S, ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ w = cycleVector p) ∧
      LinearIndependent ℝ (fun w : S => (w : V × V → ℝ))}
      (G.edgeSet.ncard + Nat.card G.ConnectedComponent - Nat.card V) := by
  have h := finrank_cycleSpace G
  have h' : G.edgeSet.ncard + Nat.card G.ConnectedComponent - Nat.card V =
      Module.finrank ℝ (cycleSpace G) := by omega
  rw [h']
  constructor
  · obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℝ
      {w | ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ w = cycleVector p}
    obtain ⟨S, rfl⟩ := hli.setFinite.exists_finset_coe
    exact ⟨S, by rw [cycleSpace, ← hspan]; exact (finrank_span_finset_eq_card hli).symm,
      fun w hw => hb hw, hli⟩
  · rintro m ⟨S, rfl, hS, hli⟩
    rw [← finrank_span_finset_eq_card hli]
    exact Submodule.finrank_mono (Submodule.span_mono hS)

end External.Berge1958
