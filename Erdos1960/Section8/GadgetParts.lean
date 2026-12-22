module

public import Erdos1960.Section8.CycleParts
public import Erdos1960.Section8.GadgetMoments

/-! # Section 8: the parts of the cycle from isolated trees

The parts of a cycle with crossing diagonals are present as soon as the graph has enough isolated
trees of two kinds: trees which consist of an edge and of four branches, for the diagonals, and
larger trees, for the families. -/

@[expose] public section

namespace Erdos1960

open Finset

/-- An isolated tree of `G` with an edge between two branching points, seen in `G`: its component
`C`; the graph `F` of its parts; the part `c v` of each of its points; and the points `x p`. -/
private structure Gadget {n : ℕ} (G : SimpleGraph (Fin n)) (b : ℕ) where
  C : G.ConnectedComponent
  F : SimpleGraph (Fin n)
  c : Fin n → Fin 6
  x : Fin 6 → Fin n
  mk_x : ∀ p, G.connectedComponentMk (x p) = C
  c_x : ∀ p, c (x p) = p
  le : F ≤ G
  c_adj : ∀ {u v}, F.Adj u v → c u = c v
  reachable : ∀ v, G.connectedComponentMk v = C → F.Reachable (x (c v)) v
  adj : ∀ {u v}, G.connectedComponentMk u = C → G.Adj u v →
    F.Adj u v ∨ ∃ p p', PartsJoined p p' ∧ u = x p ∧ v = x p'
  adj_x : ∀ {p p'}, PartsJoined p p' → G.Adj (x p) (x p')
  le_ncard : ∀ p, p ≠ 4 → p ≠ 5 → b ≤ {v | G.connectedComponentMk v = C ∧ c v = p}.ncard
  ncard_le : 4 * C.supp.ncard ≤ 20 * b + 8

private theorem exists_gadget {n b : ℕ} {G : SimpleGraph (Fin n)}
    {S : (⊤ : SimpleGraph (Fin n)).Subgraph} (hS : IsGadget b S.coe) (hi : IsIsolated S G) :
    ∃ g : Gadget G b, g.C.supp = S.verts := by
  classical
  have hcard := hS.card_le.2
  obtain ⟨hT, F, c, x, h⟩ := hS
  have hsupp : ∀ {v}, v ∈ S.verts → (G.connectedComponentMk v).supp = S.verts := fun {v} hv => by
    have := hi.eq_compSubgraph hT.connected hv
    exact (congrArg SimpleGraph.Subgraph.verts this).symm
  set C := G.connectedComponentMk (x 4).1 with hC
  have hCS : C.supp = S.verts := hsupp (x 4).2
  have hmk : ∀ {v}, G.connectedComponentMk v = C ↔ v ∈ S.verts := fun {v} => by
    rw [← hCS]; exact Iff.rfl
  let F' : SimpleGraph (Fin n) := F.map (Function.Embedding.subtype _)
  let c' : Fin n → Fin 6 := fun v => if hv : v ∈ S.verts then c ⟨v, hv⟩ else 4
  have hc' : ∀ v : S.verts, c' v.1 = c v := fun v => dite_eq_left v.2
  have hF' : ∀ {u v}, F'.Adj u v ↔ ∃ u' v' : S.verts, F.Adj u' v' ∧ u'.1 = u ∧ v'.1 = v := by
    intro u v
    rw [SimpleGraph.map_adj]
    exact Iff.rfl
  refine ⟨⟨C, F', c', fun p => (x p).1, fun p => hmk.2 (x p).2, fun p => ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩, hCS⟩
  · rw [hc', h.part_point]
  · intro u v huv
    obtain ⟨u, v, h1, rfl, rfl⟩ := hF'.1 huv
    exact (hi.adj_iff u.2).2 ((h.adj_iff u v).2 (Or.inl h1))
  · intro u v huv
    obtain ⟨u, v, h1, rfl, rfl⟩ := hF'.1 huv
    rw [hc', hc', h.part_adj h1]
  · intro v hv
    have hv' := hmk.1 hv
    have h1 := h.reachable ⟨v, hv'⟩
    rw [show c' v = c ⟨v, hv'⟩ from hc' ⟨v, hv'⟩]
    exact h1.map (⟨Subtype.val, fun {a b} hab => hF'.2 ⟨a, b, hab, rfl, rfl⟩⟩ : F →g F')
  · intro u v hu huv
    have hu' := hmk.1 hu
    have h1 := (hi.adj_iff hu').1 huv
    have hv' := S.edge_vert h1.symm
    rcases (h.adj_iff ⟨u, hu'⟩ ⟨v, hv'⟩).1 h1 with h2 | ⟨p, p', hp, h2, h3⟩
    · exact Or.inl (hF'.2 ⟨_, _, h2, rfl, rfl⟩)
    · exact Or.inr ⟨p, p', hp, congrArg Subtype.val h2, congrArg Subtype.val h3⟩
  · intro p p' hp
    exact (hi.adj_iff (x p).2).2 ((h.adj_iff _ _).2 (Or.inr ⟨p, p', hp, rfl, rfl⟩))
  · intro p h4 h5
    refine (h.le_ncard p h4 h5).trans ?_
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hmk.2 v.2, (hc' v).trans hv⟩
  · rw [hCS, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact hcard

/-- The branch at the endpoint `σ`, in the direction `c`. -/
private def branch (σ c : Fin 2) : Fin 6 := ![![0, 1], ![2, 3]] σ c

/-- The endpoint `σ` of the edge. -/
private def endpoint (σ : Fin 2) : Fin 6 := ![4, 5] σ

/-- **The parts of the cycle.** They are taken from isolated trees with an edge between two
branching points, and from larger isolated trees. -/
theorem nonempty_cycleParts {n d M b q : ℕ} {G : SimpleGraph (Fin n)} [NeZero d]
    (h1 : d ≤ isolatedCount (IsGadget b) G) (h2 : 2 * d * M ≤ treeCountFrom q G)
    (hbq : 20 * b + 8 < 4 * q) : Nonempty (CycleParts G d M b q) := by
  classical
  -- the trees for the diagonals
  obtain ⟨g, hg⟩ : ∃ g : Fin d → Gadget G b, Function.Injective fun j => (g j).C := by
    rw [isolatedCount, Set.ncard_eq_toFinset_card', ← Fintype.card_fin d, ← Fintype.card_coe] at h1
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h1
    have hf : ∀ j, IsGadget b (f j).1.coe ∧ IsIsolated (f j).1 G := fun j =>
      Set.mem_toFinset.1 (f j).2
    choose g hg using fun j => exists_gadget (hf j).1 (hf j).2
    refine ⟨g, fun j j' h => f.injective (Subtype.ext ?_)⟩
    have h3 : (f j).1.verts = (f j').1.verts := by
      rw [← hg, ← hg]; exact congrArg SimpleGraph.ConnectedComponent.supp h
    obtain ⟨⟨v, hv⟩⟩ := (hf j).1.1.connected.nonempty
    rw [(hf j).2.eq_compSubgraph (hf j).1.1.connected hv,
      (hf j').2.eq_compSubgraph (hf j').1.1.connected (h3 ▸ hv)]
  -- the trees for the families
  obtain ⟨t, ht, htq⟩ : ∃ t : Fin (2 * d) × Fin M → G.ConnectedComponent,
      Function.Injective t ∧ ∀ p, q ≤ (t p).supp.ncard := by
    rw [treeCountFrom, Set.ncard_eq_toFinset_card'] at h2
    have h3 : Fintype.card (Fin (2 * d) × Fin M) = 2 * d * M := by simp
    rw [← h3, ← Fintype.card_coe] at h2
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h2
    exact ⟨fun p => (f p).1, fun p p' h => f.injective (Subtype.ext h),
      fun p => (Set.mem_toFinset.1 (f p).2).1⟩
  have hgt : ∀ j p, (g j).C ≠ t p := fun j p h => by
    have h3 := (g j).ncard_le
    have h4 := htq p
    rw [← h] at h4
    omega
  let a : Fin (2 * d) → Fin n := fun i => (g i.modNat).x (endpoint i.divNat)
  let x : Fin (2 * d) → Fin 2 → Fin n := fun i c => (g i.modNat).x (branch i.divNat c)
  let D : Set (Sym2 (Fin n)) := {e | ∃ i c, e = s(a i, x i c)}
  have hEB : ∀ σ c, PartsJoined (endpoint σ) (branch σ c) := by decide
  have hBne : ∀ σ c, branch σ c ≠ 4 ∧ branch σ c ≠ 5 := by decide
  -- the edges between different parts of the same tree
  have hjoined : ∀ {p p'}, PartsJoined p p' → (p = 4 ∨ p = 5) ∧ (p' = 4 ∨ p' = 5) ∨
      ∃ σ c, p = endpoint σ ∧ p' = branch σ c ∨ p' = endpoint σ ∧ p = branch σ c := by decide
  have hindex : ∀ (j : Fin d) (σ : Fin 2), ∃ i : Fin (2 * d), i.modNat = j ∧ i.divNat = σ :=
    fun j σ => ⟨finProdFinEquiv (σ, j),
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (σ, j)),
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (σ, j))⟩
  let H : SimpleGraph (Fin n) := G.deleteEdges D
  have hHG : H ≤ G := SimpleGraph.deleteEdges_le _
  have hH : ∀ {u v}, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ D := SimpleGraph.deleteEdges_adj
  have hHC : ∀ {u v}, H.connectedComponentMk u = H.connectedComponentMk v →
      G.connectedComponentMk u = G.connectedComponentMk v := fun h =>
    SimpleGraph.ConnectedComponent.sound ((SimpleGraph.ConnectedComponent.exact h).mono hHG)
  -- the edges of the parts are edges of `H`
  have hFH : ∀ j {u v}, G.connectedComponentMk u = (g j).C → (g j).F.Adj u v → H.Adj u v := by
    intro j u v hu huv
    refine hH.2 ⟨(g j).le huv, ?_⟩
    rintro ⟨i, c, he⟩
    have hc := (g j).c_adj huv
    have hj : ∀ p, u = (g i.modNat).x p → i.modNat = j := fun p hp =>
      hg (((g i.modNat).mk_x p).symm.trans (hp ▸ hu))
    rcases Sym2.eq_iff.1 he with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have h5 := hj _ h3
      simp only [a, x, h5] at h3 h4
      rw [h3, h4, (g j).c_x, (g j).c_x] at hc
      exact (hEB _ _).ne hc
    · have h5 := hj _ h3
      simp only [a, x, h5] at h3 h4
      rw [h3, h4, (g j).c_x, (g j).c_x] at hc
      exact (hEB _ _).ne hc.symm
  have hFr : ∀ j v, G.connectedComponentMk v = (g j).C → H.Reachable ((g j).x ((g j).c v)) v := by
    intro j v hv
    obtain ⟨p⟩ := (g j).reachable v hv
    have : ∀ {u w}, (g j).F.Walk u w → G.connectedComponentMk u = (g j).C → H.Reachable u w := by
      intro u w p
      induction p with
      | nil => exact fun _ => SimpleGraph.Reachable.refl _
      | cons hadj _ ih =>
        intro hu
        have h3 := hFH j hu hadj
        exact h3.reachable.trans (ih ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          (hHG h3)).symm.trans hu))
    exact this p ((g j).mk_x _)
  -- the parts of one tree are not joined in `H`, except for the two endpoints
  let ρ : Fin 6 → Fin 6 := fun p => if p = 5 then 4 else p
  have hρ : ∀ j {u v}, H.Reachable u v → G.connectedComponentMk u = (g j).C →
      ρ ((g j).c u) = ρ ((g j).c v) := by
    rintro j u v ⟨p⟩
    induction p with
    | nil => exact fun _ => rfl
    | cons hadj _ ih =>
      intro hu
      obtain ⟨hG, hD⟩ := hH.1 hadj
      refine Eq.trans ?_ (ih ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        hG).symm.trans hu))
      rcases (g j).adj hu hG with h3 | ⟨p, p', hp, rfl, rfl⟩
      · rw [(g j).c_adj h3]
      · rw [(g j).c_x, (g j).c_x]
        rcases hjoined hp with ⟨h3, h4⟩ | ⟨σ, c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> rfl
        · obtain ⟨i, hi, hi'⟩ := hindex j σ
          exact absurd ⟨i, c, by simp only [a, x, hi, hi']⟩ hD
        · obtain ⟨i, hi, hi'⟩ := hindex j σ
          exact absurd ⟨i, c, by simp only [a, x, hi, hi']; exact Sym2.eq_swap⟩ hD
  -- the trees for the families are components of `H`
  have htr : ∀ p {u v}, G.connectedComponentMk u = t p → G.Reachable u v → H.Reachable u v := by
    rintro p u v hu ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih =>
      have h3 := (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hu
      refine (SimpleGraph.Adj.reachable (hH.2 ⟨hadj, ?_⟩)).trans (ih h3)
      rintro ⟨i, c, he⟩
      rcases Sym2.eq_iff.1 he with ⟨h4, -⟩ | ⟨h4, -⟩
      · exact hgt i.modNat p (((g i.modNat).mk_x _).symm.trans (h4 ▸ hu))
      · exact hgt i.modNat p (((g i.modNat).mk_x _).symm.trans (h4 ▸ hu))
  -- sets of the prescribed numbers of points
  have hBex : ∀ (i : Fin (2 * d)) (c : Fin 2), ∃ B : Finset (Fin n), #B = b ∧ ∀ v ∈ B,
      G.connectedComponentMk v = (g i.modNat).C ∧ (g i.modNat).c v = branch i.divNat c := by
    intro i c
    have h3 := (g i.modNat).le_ncard _ (hBne i.divNat c).1 (hBne i.divNat c).2
    rw [Set.ncard_eq_toFinset_card'] at h3
    obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq h3
    exact ⟨B, hBc, fun v hv => by simpa using hB hv⟩
  have hTex : ∀ (i : Fin (2 * d)) (k : Fin M), ∃ T : Finset (Fin n), #T = q ∧ ∀ v ∈ T,
      G.connectedComponentMk v = t (i, k) := by
    intro i k
    have h3 := htq (i, k)
    rw [Set.ncard_eq_toFinset_card'] at h3
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq h3
    exact ⟨T, hTc, fun v hv => by simpa using hT hv⟩
  choose B hBc hB using hBex
  choose T hTc hT using hTex
  have hrep : ∀ p, ∃ v, G.connectedComponentMk v = t p := fun p => (t p).exists_rep
  choose r hr using hrep
  -- the edges between the endpoints of the diagonals
  have hE : ∀ j, H.Adj ((g j).x 4) ((g j).x 5) := by
    intro j
    refine hH.2 ⟨(g j).adj_x (by decide), ?_⟩
    rintro ⟨i, c, he⟩
    have key : ∀ {p p'}, (g j).x p = (g i.modNat).x p' → p = p' := fun {p p'} h => by
      have h3 : i.modNat = j := hg (((g i.modNat).mk_x p').symm.trans (h ▸ (g j).mk_x p))
      rw [h3] at h
      rw [← (g j).c_x p, h, (g j).c_x]
    rcases Sym2.eq_iff.1 he with ⟨-, h4⟩ | ⟨h3, -⟩
    · exact (hBne i.divNat c).2 (key h4).symm
    · exact (hBne i.divNat c).1 (key h3).symm
  -- the components of the parts for the diagonals
  let pos : Fin d ⊕ (Fin (2 * d) × Fin 2) → Fin d × Fin 6 :=
    Sum.elim (fun j => (j, 4)) fun p => (p.1.modNat, branch p.1.divNat p.2)
  have hpos : Function.Injective pos := by
    have hb : ∀ σ c σ' c', branch σ c = branch σ' c' → σ = σ' ∧ c = c' := by decide
    rintro (j | ⟨i, c⟩) (j' | ⟨i', c'⟩) h
    · rw [(Prod.mk.inj h).1]
    · exact absurd (Prod.mk.inj h).2.symm (hBne _ _).1
    · exact absurd (Prod.mk.inj h).2 (hBne _ _).1
    · obtain ⟨h3, h4⟩ := Prod.mk.inj h
      obtain ⟨h4, h5⟩ := hb _ _ _ _ h4
      exact congrArg Sum.inr (Prod.ext (CyclePoints.ext_divNat h4 h3) h5)
  let pt : Fin d ⊕ (Fin (2 * d) × Fin 2) → Fin n := fun p => (g (pos p).1).x (pos p).2
  have hpt : ∀ p p', H.connectedComponentMk (pt p) = H.connectedComponentMk (pt p') → p = p' := by
    intro p p' h
    have h3 : (pos p).1 = (pos p').1 :=
      hg (((g _).mk_x _).symm.trans ((hHC h).trans ((g _).mk_x _)))
    have h4 := hρ (pos p).1 (SimpleGraph.ConnectedComponent.exact h) ((g _).mk_x _)
    simp only [pt] at h4
    rw [← h3, (g _).c_x, (g _).c_x] at h4
    have h5 : ∀ p, (pos p).2 ≠ 5 := by
      rintro (j | ⟨i, c⟩)
      · exact (by decide : (4 : Fin 6) ≠ 5)
      · exact (hBne i.divNat c).2
    simp only [ρ, h5, ite_false] at h4
    exact hpos (Prod.ext h3 h4)
  let comp : Fin d ⊕ (Fin (2 * d) × Fin 2) ⊕ (Fin (2 * d) × Fin M) → H.ConnectedComponent :=
    Sum.elim (fun j => H.connectedComponentMk (pt (.inl j)))
      (Sum.elim (fun p => H.connectedComponentMk (pt (.inr p)))
        fun p => H.connectedComponentMk (r p))
  have hptr : ∀ p p', H.connectedComponentMk (pt p) ≠ H.connectedComponentMk (r p') := fun p p' h =>
    hgt (pos p).1 p' (((g _).mk_x _).symm.trans ((hHC h).trans (hr p')))
  refine ⟨{
    H := H
    a := a
    x := x
    B := B
    T := T
    comp := comp
    comp_injective := ?_
    sup_eq := ?_
    adj := ?_
    comp_a := ?_
    comp_x := fun _ _ => rfl
    comp_B := ?_
    comp_T := ?_
    card_B := hBc
    card_T := hTc }⟩
  · rintro (j | p | p) (j' | p' | p') h
    · rw [Sum.inl.inj (hpt _ _ h)]
    · exact absurd (hpt _ _ h) (by simp)
    · exact absurd h (hptr _ _)
    · exact absurd (hpt _ _ h) (by simp)
    · rw [Sum.inr.inj (hpt _ _ h)]
    · exact absurd h (hptr _ _)
    · exact absurd h.symm (hptr _ _)
    · exact absurd h.symm (hptr _ _)
    · rw [ht ((hr p).symm.trans ((hHC h).trans (hr p')))]
  · ext u v
    rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
    constructor
    · intro huv
      by_cases h : s(u, v) ∈ D
      · exact Or.inr ⟨h, huv.ne⟩
      · exact Or.inl (hH.2 ⟨huv, h⟩)
    · rintro (h | ⟨⟨i, c, h⟩, -⟩)
      · exact hHG h
      · rw [← SimpleGraph.mem_edgeSet, h]
        exact (g _).adj_x (hEB _ _)
  · intro i i' h h'
    have h3 : i.divNat ≠ i'.divNat := fun h3 => h' (CyclePoints.ext_divNat h3 h)
    simp only [a]
    rw [h]
    revert h3
    generalize i.divNat = σ
    generalize i'.divNat = σ'
    intro h3
    fin_cases σ <;> fin_cases σ'
    · exact absurd rfl h3
    · exact hE _
    · exact (hE _).symm
    · exact absurd rfl h3
  · intro i
    change H.connectedComponentMk ((g i.modNat).x (endpoint i.divNat)) =
      H.connectedComponentMk ((g i.modNat).x 4)
    generalize i.divNat = σ
    fin_cases σ
    · rfl
    · exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (hE _)).symm
  · intro i c v hv
    obtain ⟨h3, h4⟩ := hB i c v hv
    have h5 := hFr i.modNat v h3
    rw [h4] at h5
    exact (SimpleGraph.ConnectedComponent.sound h5).symm
  · intro i k v hv
    exact SimpleGraph.ConnectedComponent.sound (htr (i, k) (hT i k v hv)
      (SimpleGraph.ConnectedComponent.exact ((hT i k v hv).trans (hr (i, k)).symm)))

end Erdos1960
