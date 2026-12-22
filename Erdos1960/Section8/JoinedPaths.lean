module

public import Erdos1960.Section8.CyclicOrder
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-! # Section 8: paths joined by new edges to a cycle

Some paths of a graph, each of them a shortest path between its endpoints and almost all of them in
different components, are joined by new edges in cyclic order. If no other new edge joins two of
their points, they form a cycle whose diagonals are the old edges between different paths. -/

@[expose] public section

namespace Erdos1960

variable {V : Type*} {G : SimpleGraph V}

open Classical in
/-- The points of a shortest path of `G` from `x` to `y`. -/
noncomputable def geodesic (G : SimpleGraph V) (x y : V) : ℕ → V :=
  if h : G.Reachable x y then h.exists_walk_length_eq_dist.choose.getVert else fun _ => x

/-- `geodesic G x y` passes through the points of a shortest path from `x` to `y`. -/
theorem geodesic_spec {x y : V} (h : G.Reachable x y) :
    ∃ p : G.Walk x y, p.length = G.dist x y ∧ geodesic G x y = p.getVert :=
  ⟨h.exists_walk_length_eq_dist.choose, h.exists_walk_length_eq_dist.choose_spec, by
    rw [geodesic, dite_eq_left h]⟩

/-- The first point of a shortest path. -/
theorem geodesic_zero {x y : V} (h : G.Reachable x y) : geodesic G x y 0 = x := by
  obtain ⟨p, -, hp⟩ := geodesic_spec h
  rw [hp, SimpleGraph.Walk.getVert_zero]

/-- The last point of a shortest path. -/
theorem geodesic_dist {x y : V} (h : G.Reachable x y) : geodesic G x y (G.dist x y) = y := by
  obtain ⟨p, hl, hp⟩ := geodesic_spec h
  rw [hp, ← hl, SimpleGraph.Walk.getVert_length]

/-- The points of a shortest path belong to the component of its first point. -/
theorem reachable_geodesic {x y : V} (h : G.Reachable x y) (r : ℕ) :
    G.Reachable x (geodesic G x y r) := by
  obtain ⟨p, hl, hp⟩ := geodesic_spec h
  rw [hp]
  exact ⟨p.take r⟩

/-- The point `r` of a shortest path has the distance `r` from its first point. -/
theorem dist_geodesic {x y : V} (h : G.Reachable x y) {r : ℕ} (hr : r ≤ G.dist x y) :
    G.dist x (geodesic G x y r) = r := by
  obtain ⟨p, hl, hp⟩ := geodesic_spec h
  rw [hp]
  have h1 : G.dist x (p.getVert r) ≤ r := by
    refine (SimpleGraph.dist_le (p.take r)).trans ?_
    rw [SimpleGraph.Walk.take_length]; omega
  have h2 : G.dist (p.getVert r) y ≤ G.dist x y - r := by
    refine (SimpleGraph.dist_le (p.drop r)).trans ?_
    rw [SimpleGraph.Walk.drop_length]; omega
  have h3 := SimpleGraph.Reachable.dist_triangle_left (⟨p.take r⟩ : G.Reachable x (p.getVert r)) y
  omega

/-- Two points of a shortest path are joined by an edge only if they are consecutive. -/
theorem geodesic_adj {x y : V} (h : G.Reachable x y) {r r' : ℕ} (hr : r ≤ G.dist x y)
    (hr' : r' ≤ G.dist x y) : G.Adj (geodesic G x y r) (geodesic G x y r') ↔
      r' = r + 1 ∨ r = r' + 1 := by
  have key : ∀ {r}, r + 1 ≤ G.dist x y →
      G.Adj (geodesic G x y r) (geodesic G x y (r + 1)) := by
    intro r hr
    obtain ⟨p, hl, hp⟩ := geodesic_spec h
    rw [hp]
    exact p.adj_getVert_succ (by omega)
  constructor
  · intro hadj
    have h1 := hadj.diff_dist_adj (u := x)
    rw [dist_geodesic h hr, dist_geodesic h hr'] at h1
    rcases h1 with h1 | h1 | h1
    · subst h1; exact absurd hadj (SimpleGraph.irrefl _)
    · exact Or.inl h1
    · right
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · obtain rfl : r' = 0 := by omega
        exact absurd hadj (SimpleGraph.irrefl _)
      · omega
  · rintro (rfl | rfl)
    · exact key hr'
    · exact (key hr).symm

/-- **Paths joined to a cycle.** In the graph `G`, the point `e k` can be reached from the point
`p k`, for `k = 0, …, M - 1`, and different `p k` are in different components, except for the pairs
of `Ch`, for which `p k = e k` and `p k' = e k'` are joined by an edge. The set `S` contains the
pairs `(e k, p (k + 1))`, and no other pair of points of the shortest paths from `p k` to `e k`.
Then these points form, in the graph with the new edges `S`, a cycle whose diagonals are the edges
that join `p k` to `p k'` for `Ch k k'`. -/
theorem exists_cycle_of_new_edges {M : ℕ} [NeZero M] (hM : 3 ≤ M) (p e : Fin M → V)
    (Ch : Fin M → Fin M → Prop) (S : Set (Sym2 V)) (h1 : ∀ k, G.Reachable (p k) (e k))
    (h2 : ∀ k k', k ≠ k' → G.Reachable (p k) (p k') → Ch k k')
    (h3 : ∀ k k', Ch k k' → G.Adj (p k) (p k') ∧ p k = e k ∧ p k' = e k')
    (h4 : ∀ k k', Ch k k' → k' ≠ k + 1 ∧ k ≠ k' + 1) (h5 : ∀ k, s(e k, p (k + 1)) ∈ S)
    (h6 : ∀ k r k' r', r ≤ G.dist (p k) (e k) → r' ≤ G.dist (p k') (e k') →
      s(geodesic G (p k) (e k) r, geodesic G (p k') (e k') r') ∈ S →
        ∃ k'', s(geodesic G (p k) (e k) r, geodesic G (p k') (e k') r') = s(e k'', p (k'' + 1))) :
    ∃ (g : SimpleGraph.cycleGraph (∑ k, (G.dist (p k) (e k) + 1)) →g
          G ⊔ SimpleGraph.fromEdgeSet S) (pos : Fin M → Fin (∑ k, (G.dist (p k) (e k) + 1))),
      Function.Injective g ∧ StrictMono pos ∧
        (∀ k k', Ch k k' → ¬ (SimpleGraph.cycleGraph _).Adj (pos k) (pos k')) ∧
        ∀ a b, (G ⊔ SimpleGraph.fromEdgeSet S).Adj (g a) (g b) ↔
          (SimpleGraph.cycleGraph _).Adj a b ∨ ∃ k k', a = pos k ∧ b = pos k' ∧ Ch k k' := by
  set D : Fin M → ℕ := fun k => G.dist (p k) (e k) with hD
  set γ : Fin M → ℕ → V := fun k => geodesic G (p k) (e k) with hγ
  have hD0 : ∀ {k k'}, Ch k k' → D k = 0 ∧ D k' = 0 := fun {k k'} h => by
    obtain ⟨-, h, h'⟩ := h3 k k' h
    simp only [hD]
    rw [← h, ← h']
    simp
  -- a common component means one path, or a pair of `Ch`
  have hreach : ∀ {k r k' r'}, r ≤ D k → r' ≤ D k' → G.Reachable (γ k r) (γ k' r') →
      k = k' ∨ (Ch k k' ∧ r = 0 ∧ r' = 0) := by
    intro k r k' r' hr hr' h
    by_cases hk : k = k'
    · exact Or.inl hk
    · have h7 := h2 k k' hk (((reachable_geodesic (h1 k) r).trans h).trans
        (reachable_geodesic (h1 k') r').symm)
      have h8 := hD0 h7
      exact Or.inr ⟨h7, by omega, by omega⟩
  have hinj : ∀ k r k' r', r ≤ D k → r' ≤ D k' → γ k r = γ k' r' → k = k' ∧ r = r' := by
    intro k r k' r' hr hr' h
    rcases hreach hr hr' (h ▸ SimpleGraph.Reachable.refl _) with rfl | ⟨h7, rfl, rfl⟩
    · refine ⟨rfl, ?_⟩
      have := congrArg (G.dist (p k)) h
      simp only [hγ] at this
      rwa [dist_geodesic (h1 k) hr, dist_geodesic (h1 k) hr'] at this
    · simp only [hγ] at h
      rw [geodesic_zero (h1 k), geodesic_zero (h1 k')] at h
      exact absurd (h ▸ (h3 k k' h7).1) (SimpleGraph.irrefl _)
  have hp : ∀ k, γ k 0 = p k := fun k => geodesic_zero (h1 k)
  have he : ∀ k, γ k (D k) = e k := fun k => geodesic_dist (h1 k)
  have hk1 : ∀ k : Fin M, k ≠ k + 1 := by
    intro k h
    have h7 : (1 : Fin M) = 0 := by simpa using h.symm
    have h8 := congrArg Fin.val h7
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at h8
    simp at h8
  refine exists_cycle_of_paths D γ Ch ?_ hinj ?_ h4
  · calc 3 ≤ M := hM
      _ = ∑ _k : Fin M, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => Nat.le_add_left _ _
  intro k r k' r' hr hr'
  rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro (h | ⟨h, -⟩)
    · rcases hreach hr hr' h.reachable with rfl | ⟨h7, rfl, rfl⟩
      · left
        rcases (geodesic_adj (h1 k) hr hr').1 h with h | h
        · exact Or.inl (Or.inl ⟨rfl, h⟩)
        · exact Or.inr (Or.inl ⟨rfl, h⟩)
      · exact Or.inr ⟨rfl, rfl, h7⟩
    · left
      obtain ⟨k'', h⟩ := h6 k r k' r' hr hr' h
      have h : s(γ k r, γ k' r') = s(e k'', p (k'' + 1)) := h
      rw [← he, ← hp] at h
      rcases Sym2.eq_iff.1 h with ⟨h7, h8⟩ | ⟨h7, h8⟩
      · obtain ⟨rfl, rfl⟩ := hinj _ _ _ _ hr le_rfl h7
        obtain ⟨rfl, rfl⟩ := hinj _ _ _ _ hr' (Nat.zero_le _) h8
        exact Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)
      · obtain ⟨rfl, rfl⟩ := hinj _ _ _ _ hr (Nat.zero_le _) h7
        obtain ⟨rfl, rfl⟩ := hinj _ _ _ _ hr' le_rfl h8
        exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  · have hstep : ∀ {k r k' r'}, r ≤ D k → r' ≤ D k' → CyclicStep D k r k' r' →
        G.Adj (γ k r) (γ k' r') ∨ (s(γ k r, γ k' r') ∈ S ∧ γ k r ≠ γ k' r') := by
      rintro k r k' r' hr hr' (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact Or.inl ((geodesic_adj (h1 k') hr hr').2 (Or.inl rfl))
      · right
        rw [he, hp]
        refine ⟨h5 k, fun h => ?_⟩
        rw [← he, ← hp] at h
        exact hk1 k (hinj _ _ _ _ le_rfl (Nat.zero_le _) h).1
    rintro ((h | h) | ⟨rfl, rfl, h⟩)
    · exact hstep hr hr' h
    · rcases hstep hr' hr h with h | ⟨h, h'⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨Sym2.eq_swap ▸ h, h'.symm⟩
    · left
      rw [hp, hp]
      exact (h3 k k' h).1

end Erdos1960
