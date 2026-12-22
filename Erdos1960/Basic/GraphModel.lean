module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! # Models of a graph and its subdivisions

* `SimpleGraph.IsModel K G S`: the sets `S i` are disjoint connected sets of points of `G`, one for
  every point `i` of `K`, and `G` has an edge between `S i` and `S j` whenever `i` and `j` are
  adjacent in `K`. In other words, `K` is a minor of `G`.
* `SimpleGraph.Connected.exists_tripod`: three points of a connected graph are the ends of three
  paths that start from one point and meet only there.
* `SimpleGraph.IsModel.exists_paths`: if every point of `K` has degree at most `3`, a model of `K`
  in `G` contains a subdivision of `K`: points `φ i`, and for adjacent `i` and `j` a path from `φ i`
  to `φ j`, such that two of these paths meet only in a common end point.
-/

@[expose] public section

namespace SimpleGraph

variable {V W ι : Type*}

/-- Disjoint connected sets `S i` of points of `G`, one for every point `i` of `K`, with an edge
between `S i` and `S j` when `i` and `j` are adjacent. -/
structure IsModel (K : SimpleGraph ι) (G : SimpleGraph V) (S : ι → Set V) : Prop where
  connected : ∀ i, (G.induce (S i)).Connected
  disjoint : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  adj : ∀ i j, K.Adj i j → ∃ a ∈ S i, ∃ b ∈ S j, G.Adj a b

/-- A graph is connected on a single point. -/
theorem connected_induce_singleton (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  have : Subsingleton ({v} : Set V) := by infer_instance
  exact ⟨fun a b => by rw [Subsingleton.elim a b]⟩

/-- The points `g a, g (a + 1), …, g b` of a sequence of points, each adjacent to the next one, form
a connected set. -/
theorem connected_induce_image_Icc {G : SimpleGraph V} {g : ℕ → V}
    (hg : ∀ t, G.Adj (g t) (g (t + 1))) {a b : ℕ} (hab : a ≤ b) :
    (G.induce (g '' Set.Icc a b)).Connected := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Set.Icc_self, Set.image_singleton]
    exact G.connected_induce_singleton _
  | succ b hab ih =>
    have : g '' Set.Icc a (b + 1) = g '' Set.Icc a b ∪ {g (b + 1)} := by
      rw [← Set.image_singleton, ← Set.image_union]
      congr 1
      ext t
      simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff]
      omega
    rw [this]
    exact connected_induce_union ih.preconnected
      (G.connected_induce_singleton _).preconnected ⟨b, by simpa using hab, rfl⟩ rfl (hg b)

/-- Three points of a connected graph are the ends of three paths that start from one point `c` and
meet only in `c`. -/
theorem Connected.exists_tripod {G : SimpleGraph V} (h : G.Connected) (x : Fin 3 → V) :
    ∃ (c : V) (l : ∀ t, G.Walk c (x t)), (∀ t, (l t).IsPath) ∧
      ∀ s t, s ≠ t → ∀ v ∈ (l s).support, v ∈ (l t).support → v = c := by
  classical
  obtain ⟨p, hp⟩ := h.exists_isPath (x 0) (x 1)
  obtain ⟨q, hq⟩ := h.exists_isPath (x 2) (x 1)
  obtain ⟨c, hcp, hcq, hc⟩ := q.exists_mem_support_forall_mem_support_imp_eq p.support.toFinset
    ⟨x 1, by simp⟩
  rw [List.mem_toFinset] at hcp
  have h01 : ∀ v ∈ (p.takeUntil c hcp).support, v ∈ (p.dropUntil c hcp).support → v = c := by
    intro v hv hv'
    by_contra hne
    rw [← p.take_spec hcp] at hp
    exact hp.ne_of_mem_support_of_append hne hv hv' rfl
  have h02 : ∀ v ∈ (p.takeUntil c hcp).support, v ∈ (q.takeUntil c hcq).support → v = c :=
    fun v hv hv' => hc v (List.mem_toFinset.2 (p.support_takeUntil_subset_support hcp hv)) hv'
  have h12 : ∀ v ∈ (p.dropUntil c hcp).support, v ∈ (q.takeUntil c hcq).support → v = c :=
    fun v hv hv' => hc v (List.mem_toFinset.2 (p.support_dropUntil_subset_support hcp hv)) hv'
  refine ⟨c, fun t => match t with
    | 0 => (p.takeUntil c hcp).reverse
    | 1 => p.dropUntil c hcp
    | 2 => (q.takeUntil c hcq).reverse, fun t => ?_, fun s t hst v hs ht => ?_⟩
  · match t with
    | 0 => exact (hp.takeUntil hcp).reverse
    | 1 => exact hp.dropUntil hcp
    | 2 => exact (hq.takeUntil hcq).reverse
  · match s, t with
    | 0, 0 => exact absurd rfl hst
    | 0, 1 => exact h01 v (by simpa using hs) (by simpa using ht)
    | 0, 2 => exact h02 v (by simpa using hs) (by simpa using ht)
    | 1, 0 => exact h01 v (by simpa using ht) (by simpa using hs)
    | 1, 1 => exact absurd rfl hst
    | 1, 2 => exact h12 v (by simpa using hs) (by simpa using ht)
    | 2, 0 => exact h02 v (by simpa using ht) (by simpa using hs)
    | 2, 1 => exact h12 v (by simpa using ht) (by simpa using hs)
    | 2, 2 => exact absurd rfl hst

namespace IsModel

variable {K : SimpleGraph ι} {G : SimpleGraph V} {S : ι → Set V}

/-- The ends of the edges of a model, one edge for every pair of adjacent points of `K`. -/
theorem exists_ends (h : K.IsModel G S) :
    ∃ x : ι → ι → V, (∀ i j, x i j ∈ S i) ∧ ∀ i j, K.Adj i j → G.Adj (x i j) (x j i) := by
  classical
  let := linearOrderOfSTO (WellOrderingRel (α := ι))
  have hne : ∀ i, (S i).Nonempty := fun i => Set.nonempty_coe_sort.1 (h.connected i).nonempty
  have h' : ∀ i j, ∃ a ∈ S i, ∃ b ∈ S j, K.Adj i j → G.Adj a b := by
    intro i j
    by_cases hij : K.Adj i j
    · obtain ⟨a, ha, b, hb, hab⟩ := h.adj i j hij
      exact ⟨a, ha, b, hb, fun _ => hab⟩
    · obtain ⟨a, ha⟩ := hne i
      obtain ⟨b, hb⟩ := hne j
      exact ⟨a, ha, b, hb, fun h => absurd h hij⟩
  choose a ha b hb hab using h'
  refine ⟨fun i j => if i < j then a i j else b j i, fun i j => ?_, fun i j hij => ?_⟩
  · dsimp only
    split_ifs
    exacts [ha i j, hb j i]
  · rcases lt_trichotomy i j with hlt | rfl | hlt
    · simpa [hlt, hlt.not_gt] using hab i j hij
    · exact absurd hij K.irrefl
    · simpa [hlt, hlt.not_gt] using (hab j i hij.symm).symm

/-- If every point of `K` has degree at most `3`, a model of `K` in `G` contains a subdivision of
`K`: points `φ i` of `S i`, and for adjacent `i` and `j` a path from `φ i` to `φ j` in the union of
`S i` and `S j`, such that two of these paths, for distinct edges of `K`, meet only in the point of
a common end of the two edges. -/
theorem exists_paths (h : K.IsModel G S) (hK : ∀ i, Nonempty (K.neighborSet i ↪ Fin 3)) :
    ∃ (φ : ι → V) (p : ∀ i j, K.Adj i j → G.Walk (φ i) (φ j)), (∀ i, φ i ∈ S i) ∧
      (∀ i j hij, (p i j hij).IsPath) ∧
      (∀ i j hij, ∀ v ∈ (p i j hij).support, v ∈ S i ∨ v ∈ S j) ∧
      ∀ i j hij i' j' hij', s(i, j) ≠ s(i', j') → ∀ v ∈ (p i j hij).support,
        v ∈ (p i' j' hij').support → ∃ k, (k = i ∨ k = j) ∧ (k = i' ∨ k = j') ∧ v = φ k := by
  obtain ⟨x, hxS, hx⟩ := h.exists_ends
  -- The legs in the set `S i`, from its point `φ i` to the ends of the edges that leave it.
  have hleg : ∀ i, ∃ (c : V) (l : ∀ j, K.Adj i j → G.Walk c (x i j)), c ∈ S i ∧
      (∀ j hj, (l j hj).IsPath) ∧ (∀ j hj, ∀ v ∈ (l j hj).support, v ∈ S i) ∧
      ∀ j hj j' hj', j ≠ j' → ∀ v ∈ (l j hj).support, v ∈ (l j' hj').support → v = c := by
    intro i
    obtain ⟨e⟩ := hK i
    obtain ⟨c, l, hl, hc⟩ := (h.connected i).exists_tripod
      (Function.extend e (fun j => ⟨x i j, hxS i j⟩) fun _ => ⟨x i i, hxS i i⟩)
    have hex : ∀ j hj, Function.extend e (fun j : K.neighborSet i => (⟨x i j, hxS i j⟩ : S i))
        (fun _ => ⟨x i i, hxS i i⟩) (e ⟨j, hj⟩) = ⟨x i j, hxS i j⟩ :=
      fun j hj => e.injective.extend_apply _ _ _
    let f : G.induce (S i) →g G := (Embedding.induce (S i)).toHom
    have hsupp : ∀ j hj, ∀ v, v ∈ (((l (e ⟨j, hj⟩)).copy rfl (hex j hj)).map f).support →
        ∃ hv : v ∈ S i, (⟨v, hv⟩ : S i) ∈ (l (e ⟨j, hj⟩)).support := by
      intro j hj v hv
      rw [Walk.support_map, List.mem_map, Walk.support_copy] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      exact ⟨w.2, hw⟩
    refine ⟨c, fun j hj => ((l (e ⟨j, hj⟩)).copy rfl (hex j hj)).map f, c.2, fun j hj => ?_,
      fun j hj v hv => (hsupp j hj v hv).1, fun j hj j' hj' hne v hv hv' => ?_⟩
    · exact Walk.IsPath.map Subtype.val_injective (by simpa using hl _)
    · obtain ⟨hvS, hv⟩ := hsupp j hj v hv
      obtain ⟨_, hv'⟩ := hsupp j' hj' v hv'
      exact congrArg Subtype.val (hc _ _ (fun he => hne (congrArg Subtype.val (e.injective he)))
        _ hv hv')
  choose φ l hφ hlp hlS hl using hleg
  have hS : ∀ {i j v}, v ∈ S i → v ∈ S j → i = j := fun {i j v} hi hj => by
    by_contra hne
    exact Set.disjoint_left.1 (h.disjoint i j hne) hi hj
  let p : ∀ i j, K.Adj i j → G.Walk (φ i) (φ j) := fun i j hij =>
    (l i j hij).append (Walk.cons (hx i j hij) (l j i hij.symm).reverse)
  have hp : ∀ i j hij v, v ∈ (p i j hij).support ↔
      v ∈ (l i j hij).support ∨ v ∈ (l j i hij.symm).support := by
    intro i j hij v
    simp only [p, Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append,
      Walk.support_reverse, List.mem_reverse]
  refine ⟨φ, p, hφ, fun i j hij => ?_, fun i j hij v hv => ?_, ?_⟩
  · refine (Walk.isPath_append _ _).2 ⟨hlp i j hij, by simpa using hlp j i hij.symm, ?_⟩
    intro v hv hv'
    simp only [Walk.support_cons, List.tail_cons, Walk.support_reverse, List.mem_reverse] at hv'
    exact hij.ne (hS (hlS _ _ _ _ hv) (hlS _ _ _ _ hv'))
  · exact ((hp i j hij v).1 hv).imp (hlS _ _ _ _) (hlS _ _ _ _)
  · -- Two legs at the same point meet only in this point.
    have key : ∀ i j hij i' j' hij', s(i, j) ≠ s(i', j') → ∀ v ∈ (l i j hij).support,
        v ∈ (l i' j' hij').support → i = i' ∧ v = φ i := by
      intro i j hij i' j' hij' hne v hv hv'
      obtain rfl := hS (hlS _ _ _ _ hv) (hlS _ _ _ _ hv')
      exact ⟨rfl, hl i j hij j' hij' (fun h => hne (h ▸ rfl)) v hv hv'⟩
    intro i j hij i' j' hij' hne v hv hv'
    rcases (hp _ _ _ _).1 hv with hv | hv <;> rcases (hp _ _ _ _).1 hv' with hv' | hv'
    · obtain ⟨h1, h2⟩ := key _ _ _ _ _ _ hne v hv hv'
      exact ⟨i, Or.inl rfl, Or.inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := key _ _ _ _ _ _ (by rwa [Sym2.eq_swap (a := j')]) v hv hv'
      exact ⟨i, Or.inl rfl, Or.inr h1, h2⟩
    · obtain ⟨h1, h2⟩ := key _ _ _ _ _ _ (by rwa [Sym2.eq_swap (a := j)]) v hv hv'
      exact ⟨j, Or.inr rfl, Or.inl h1, h2⟩
    · obtain ⟨h1, h2⟩ := key _ _ _ _ _ _
        (by rwa [Sym2.eq_swap (a := j), Sym2.eq_swap (a := j')]) v hv hv'
      exact ⟨j, Or.inr rfl, Or.inr h1, h2⟩

end IsModel

end SimpleGraph
