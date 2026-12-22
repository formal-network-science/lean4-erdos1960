module

public import Erdos1960.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Erdos1960.Basic.GraphModel
public import Erdos1960.Section8.PlaneArcs

/-! # Section 8: six joined groups of points

A graph with six disjoint connected groups of points, three of which are each joined to each of the
three others, contains a subdivision of the saturated even graph of type `(3, 3)`, and is not
planar. The graphs that the paper shows not to be planar are of this kind.

In a drawing of the graph, the paths of the subdivision give nine arcs of the plane that join three
points with three points and that meet only in common end points. There are no such arcs
(`not_isNineArcs_complex`). -/

@[expose] public section

namespace Erdos1960

/-- Six disjoint connected groups of points, `A 0, A 1, A 2` and `B 0, B 1, B 2`, with an edge
between every `A i` and every `B j`. -/
structure IsJoined {V : Type*} (G : SimpleGraph V) (A B : Fin 3 → Set V) : Prop where
  connected_left : ∀ i, (G.induce (A i)).Connected
  connected_right : ∀ i, (G.induce (B i)).Connected
  disjoint_left : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  disjoint_right : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  disjoint : ∀ i j, Disjoint (A i) (B j)
  adj : ∀ i j, ∃ a ∈ A i, ∃ b ∈ B j, G.Adj a b

/-! ### Drawings and paths -/

section Drawing

open Set

variable {V : Type*} {G : SimpleGraph V}

/-- A drawing of a graph: the points `P v` of the plane and the arcs `E e` of the edges, two of
which meet only in the point of a common end. -/
structure IsDrawing (G : SimpleGraph V) (P : V → ℂ) (E : Sym2 V → Set ℂ) : Prop where
  injective : Function.Injective P
  isArc : ∀ u v, G.Adj u v → IsArc (E s(u, v)) (P u) (P v)
  mem : ∀ e ∈ G.edgeSet, ∀ v, P v ∈ E e → v ∈ e
  exists_of_mem : ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f → ∀ x ∈ E e, x ∈ E f →
    ∃ v ∈ e, v ∈ f ∧ x = P v

/-- A planar graph has a drawing. -/
theorem IsPlanar.exists_isDrawing (h : IsPlanar G) :
    ∃ (P : V → ℂ) (E : Sym2 V → Set ℂ), IsDrawing G P E := by
  classical
  obtain ⟨P, a, hP, ha, hends, hv, hcross⟩ := h
  have hmem : ∀ (e : G.edgeSet) t v, a e t = P v → v ∈ (e : Sym2 V) := by
    intro e t v htv
    have : P v ∈ (e : Sym2 V).map P := by
      rw [← hends e, ← htv]
      rcases hv e t v htv with rfl | rfl
      exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
    obtain ⟨w, hw, hwv⟩ := Sym2.mem_map.1 this
    exact hP hwv ▸ hw
  refine ⟨P, fun e => if he : e ∈ G.edgeSet then range (a ⟨e, he⟩) else ∅, hP, fun u v huv => ?_,
    fun e he v hx => ?_, fun e he f hf hef x hx hx' => ?_⟩
  · have he : s(u, v) ∈ G.edgeSet := huv
    simp only [he, dite_eq_left]
    have h1 := hends ⟨s(u, v), he⟩
    rw [Sym2.map_mk, Sym2.eq_iff] at h1
    have h2 : IsArc (range (a ⟨s(u, v), he⟩)) (a ⟨s(u, v), he⟩ 0) (a ⟨s(u, v), he⟩ 1) :=
      Path.isArc_range ⟨a ⟨s(u, v), he⟩, rfl, rfl⟩ (ha ⟨s(u, v), he⟩)
    rcases h1 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rwa [h0, h1] at h2
    · rw [h0, h1] at h2
      exact h2.symm
  · simp only [he, dite_eq_left] at hx
    obtain ⟨t, ht⟩ := hx
    exact hmem ⟨e, he⟩ t v ht
  · simp only [he, hf, dite_eq_left] at hx hx'
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, ht⟩ := hx'
    have hs := (hcross ⟨e, he⟩ ⟨f, hf⟩ (fun h => hef (congrArg Subtype.val h)) s t ht.symm).1
    have : a ⟨e, he⟩ s ∈ e.map P := by
      rw [← hends ⟨e, he⟩]
      rcases hs with rfl | rfl
      exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
    obtain ⟨v, hve, hvs⟩ := Sym2.mem_map.1 this
    exact ⟨v, hve, hmem ⟨f, hf⟩ t v (ht.trans hvs.symm), hvs.symm⟩

/-- The part of the drawing that belongs to a walk: its points and the arcs of its edges. -/
def walkTrace (P : V → ℂ) (E : Sym2 V → Set ℂ) {u v : V} (w : G.Walk u v) : Set ℂ :=
  {x | (∃ y ∈ w.support, x = P y) ∨ ∃ e ∈ w.edges, x ∈ E e}

namespace IsDrawing

variable {P : V → ℂ} {E : Sym2 V → Set ℂ}

/-- The part of the drawing that belongs to a path with an edge is an arc. -/
theorem isArc_trace (h : IsDrawing G P E) {u v : V} (w : G.Walk u v) (hw : w.IsPath)
    (hne : u ≠ v) : IsArc (walkTrace P E w) (P u) (P v) := by
  induction w with
  | nil => exact absurd rfl hne
  | @cons u u' v huu' w ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hw
    have hE := h.isArc u u' huu'
    have htr : walkTrace P E (SimpleGraph.Walk.cons huu' w) = E s(u, u') ∪ walkTrace P E w := by
      ext x
      simp only [walkTrace, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons,
        List.mem_cons, mem_union, mem_ofPred_eq, exists_eq_or_imp]
      have : x = P u → x ∈ E s(u, u') := fun h => h ▸ hE.left_mem
      grind
    rw [htr]
    by_cases hu' : u' = v
    · subst hu'
      obtain rfl := SimpleGraph.Walk.isPath_iff_nil.1 hw.1 |>.eq_nil
      have : E s(u, u') ∪ walkTrace P E (SimpleGraph.Walk.nil : G.Walk u' u') = E s(u, u') := by
        refine union_eq_self_of_subset_right ?_
        rintro x (⟨y, hy, rfl⟩ | ⟨e, he, -⟩)
        · rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
          exact hy ▸ hE.right_mem
        · simp at he
      rwa [this]
    · refine hE.union (ih hw.1 hu') (Subset.antisymm ?_ ?_)
      · rintro x ⟨hx, ⟨y, hy, rfl⟩ | ⟨e, he, hxe⟩⟩
        · rcases Sym2.mem_iff.1 (h.mem _ huu' y hx) with rfl | rfl
          exacts [absurd hy hw.2, rfl]
        · have hne : s(u, u') ≠ e := fun h' =>
            hw.2 (w.fst_mem_support_of_mem_edges (h' ▸ he))
          obtain ⟨y, hy, hye, rfl⟩ :=
            h.exists_of_mem _ huu' e (w.edges_subset_edgeSet he) hne x hx hxe
          rcases Sym2.mem_iff.1 hy with rfl | rfl
          · exact absurd (SimpleGraph.Walk.mem_support_of_mem_edges he hye) hw.2
          · rfl
      · rintro x rfl
        exact ⟨hE.right_mem, Or.inl ⟨u', w.start_mem_support, rfl⟩⟩

/-- Two walks without a common edge meet, in the drawing, only in common points. -/
theorem exists_of_mem_trace (h : IsDrawing G P E) {u v u' v' : V} {w : G.Walk u v}
    {w' : G.Walk u' v'} (hd : ∀ e ∈ w.edges, e ∉ w'.edges) {x : ℂ} (hx : x ∈ walkTrace P E w)
    (hx' : x ∈ walkTrace P E w') : ∃ y ∈ w.support, y ∈ w'.support ∧ x = P y := by
  rcases hx with ⟨y, hy, rfl⟩ | ⟨e, he, hxe⟩
  · rcases hx' with ⟨y', hy', hyy'⟩ | ⟨e', he', hxe'⟩
    · exact ⟨y, hy, h.injective hyy' ▸ hy', rfl⟩
    · exact ⟨y, hy, SimpleGraph.Walk.mem_support_of_mem_edges he'
        (h.mem _ (w'.edges_subset_edgeSet he') y hxe'), rfl⟩
  · rcases hx' with ⟨y', hy', rfl⟩ | ⟨e', he', hxe'⟩
    · exact ⟨y', SimpleGraph.Walk.mem_support_of_mem_edges he
        (h.mem _ (w.edges_subset_edgeSet he) y' hxe), hy', rfl⟩
    · obtain ⟨y, hy, hy', rfl⟩ := h.exists_of_mem e (w.edges_subset_edgeSet he) e'
        (w'.edges_subset_edgeSet he') (fun h' => hd e he (h' ▸ he')) x hxe hxe'
      exact ⟨y, SimpleGraph.Walk.mem_support_of_mem_edges he hy,
        SimpleGraph.Walk.mem_support_of_mem_edges he' hy', rfl⟩

end IsDrawing

end Drawing

/-- Six joined groups of points are a model of the saturated even graph of type `(3, 3)`. -/
theorem IsJoined.isModel {V : Type*} {G : SimpleGraph V} {A B : Fin 3 → Set V}
    (h : IsJoined G A B) : (completeBipartiteGraph (Fin 3) (Fin 3)).IsModel G (Sum.elim A B) where
  connected := by
    rintro (i | i)
    exacts [h.connected_left i, h.connected_right i]
  disjoint := by
    rintro (i | i) (j | j) hij
    · exact h.disjoint_left i j fun h => hij (h ▸ rfl)
    · exact h.disjoint i j
    · exact (h.disjoint j i).symm
    · exact h.disjoint_right i j fun h => hij (h ▸ rfl)
  adj := by
    rintro (i | i) (j | j) hij
    · simp at hij
    · exact h.adj i j
    · obtain ⟨a, ha, b, hb, hab⟩ := h.adj j i
      exact ⟨b, hb, a, ha, hab.symm⟩
    · simp at hij

/-- A graph with six joined groups of points is not planar. It contains a subdivision of the
saturated even graph of type `(3, 3)`, and a drawing of it would give nine arcs in the plane that
join three points with three points and that meet only in common end points. -/
theorem IsJoined.not_isPlanar {V : Type*} {G : SimpleGraph V} {A B : Fin 3 → Set V}
    (h : IsJoined G A B) : ¬ IsPlanar G := by
  intro hG
  obtain ⟨P, E, hD⟩ := hG.exists_isDrawing
  have hdeg : ∀ i, Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet i ↪ Fin 3) := by
    rintro (i | i)
    all_goals
      refine ⟨⟨fun j => Sum.elim id id j.1, ?_⟩⟩
      rintro ⟨j | j, hj⟩ ⟨j' | j', hj'⟩ hjj'
      all_goals
        rw [SimpleGraph.mem_neighborSet] at hj hj'
        simp_all
  obtain ⟨φ, p, hφ, hp, -, hmeet⟩ := h.isModel.exists_paths hdeg
  have hadj : ∀ i j, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl i) (.inr j) := by simp
  have hmeet' : ∀ i j i' j', (i, j) ≠ (i', j') → ∀ y ∈ (p _ _ (hadj i j)).support,
      y ∈ (p _ _ (hadj i' j')).support → (i = i' ∧ y = φ (.inl i)) ∨ (j = j' ∧ y = φ (.inr j)) := by
    intro i j i' j' hne y hy hy'
    obtain ⟨k, hk, hk', rfl⟩ := hmeet _ _ (hadj i j) _ _ (hadj i' j') (by simpa using hne) y hy hy'
    rcases hk with rfl | rfl <;> simp_all
  refine not_isNineArcs_complex (C := fun i j => walkTrace P E (p _ _ (hadj i j)))
    (a := fun i => P (φ (.inl i))) (b := fun j => P (φ (.inr j))) ⟨fun i j => ?_, ?_⟩
  · exact hD.isArc_trace _ (hp _ _ _) fun he =>
      Set.disjoint_left.1 (h.disjoint i j) (hφ (.inl i)) (he ▸ hφ (.inr j))
  · intro i j i' j' hne x hx hx'
    have hd : ∀ e ∈ (p _ _ (hadj i j)).edges, e ∉ (p _ _ (hadj i' j')).edges := by
      intro e he he'
      induction e using Sym2.ind with | _ y z =>
      have hyz : y ≠ z := ((p _ _ (hadj i j)).edges_subset_edgeSet he).ne
      have h1 := hmeet' i j i' j' hne y (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he)
        (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he')
      have h2 := hmeet' i j i' j' hne z (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he)
        (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he')
      grind
    obtain ⟨y, hy, hy', rfl⟩ := hD.exists_of_mem_trace hd hx hx'
    exact (hmeet' i j i' j' hne y hy hy').imp (And.imp_right (congrArg P))
      (And.imp_right (congrArg P))

/-- A part of a planar graph is planar. -/
theorem IsPlanar.mono {V : Type*} {G H : SimpleGraph V} (h : G ≤ H) (hH : IsPlanar H) :
    IsPlanar G := by
  obtain ⟨P, a, hP, ha, hends, hv, hcross⟩ := hH
  let i : G.edgeSet → H.edgeSet := fun e => ⟨e, SimpleGraph.edgeSet_mono h e.2⟩
  have hi : Function.Injective i := fun e f hef => Subtype.ext (congrArg Subtype.val hef :)
  exact ⟨P, fun e => a (i e), hP, fun e => ha _, fun e => hends (i e), fun e => hv _,
    fun e f hef => hcross _ _ (hi.ne hef)⟩

end Erdos1960
