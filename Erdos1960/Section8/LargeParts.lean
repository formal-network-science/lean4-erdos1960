module

public import Erdos1960.Section8.CycleParts
public import Erdos1960.Section9.Theorem9a

/-! # Section 8: the large parts of a cycle, and the edges that lead to them

New edges join more than half of the sets of each family, except with a small probability: this is
the argument of Theorem 9a, by which otherwise the sets of a family could be divided, by Lemma 2,
into two parts of comparable size that no new edge joins. Further new edges lead from each branch to
a large part. -/

@[expose] public section

namespace Erdos1960

open Finset

namespace CycleParts

variable {n d M b q : ℕ} {G : SimpleGraph (Fin n)} (P : CycleParts G d M b q)

/-- After the new edges `I` in the families, more than half of the sets of each family are in one
component. -/
def IsLarge (I : Finset (Sym2 (Fin n))) : Prop :=
  ∀ i, ∃ A : Finset (Fin M), (M : ℝ) / 2 < #A ∧ ∀ k ∈ A, ∀ k' ∈ A, ∀ u ∈ P.T i k, ∀ v ∈ P.T i k',
    (P.joined I).Reachable u v

/-- The points of some of the sets of a family. -/
theorem card_biUnion_T (i : Fin (2 * d)) (A : Finset (Fin M)) :
    #(A.biUnion (P.T i)) = #A * q := by
  rw [card_biUnion]
  · simp [P.card_T]
  · intro k _ k' _ hk
    refine disjoint_left.2 fun v hv hv' => hk ?_
    have := P.comp_injective ((P.comp_T i k v hv).symm.trans (P.comp_T i k' v hv'))
    simpa using this

/-- The pairs between two sets of points in different components of `H`, one of them in a family. -/
theorem between_subset {i : Fin (2 * d)} {A B : Finset (Fin n)} (hB : B ⊆ P.family i)
    (h : ∀ u ∈ A, ∀ v ∈ B, P.H.connectedComponentMk u ≠ P.H.connectedComponentMk v) :
    between A B ⊆ newPairs G ∧ #(between A B) = #A * #B := by
  refine ⟨fun e he => ?_, card_between (disjoint_left.2 fun u hu hu' => h u hu u hu' rfl)⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_between.1 he
  exact P.mem_newPairs_of_family (hB hv) (h u hu v hv)

theorem biUnion_subset_family (i : Fin (2 * d)) (A : Finset (Fin M)) :
    A.biUnion (P.T i) ⊆ P.family i := biUnion_subset_biUnion_of_subset_left _ (subset_univ _)

/-- **The large parts.** After `s` new edges more than half of the sets of each family are in one
component, except with a small probability. -/
theorem probNew_not_isLarge_le (hM : 1 ≤ M) {s : ℕ} (hs : s ≤ #(newPairs G)) :
    probNew s G (fun S => ¬ P.IsLarge (S ∩ P.inside)) ≤
      2 * d * 2 ^ M * Real.exp (-(s * ((M * q : ℝ) ^ 2 / 16) / n.choose 2)) := by
  classical
  have : NeZero M := ⟨by omega⟩
  have h := probNew_add_le (G := G) (s := 0) (s' := s) (by omega) (P := fun _ => True)
    (Q := fun S => P.IsLarge (S ∩ P.inside)) (K := 2 * d * 2 ^ M) (ϱ := (M * q : ℝ) ^ 2 / 16) ?_
    (by positivity)
  · refine (zero_add s ▸ h).trans (le_of_eq ?_)
    rw [probNew_eq]
    simp
  intro S _ _ _
  let R : Fin (2 * d) × Finset (Fin M) → Finset (Sym2 (Fin n)) := fun p =>
    between (p.2.biUnion (P.T p.1)) ((p.2)ᶜ.biUnion (P.T p.1))
  have hR : ∀ p, R p ⊆ newPairs G ∧ #(R p) = #p.2 * q * (#(p.2)ᶜ * q) := by
    intro p
    have h1 := P.between_subset (A := p.2.biUnion (P.T p.1)) (P.biUnion_subset_family p.1 (p.2)ᶜ)
      fun u hu v hv => by
        obtain ⟨k, hk, hu⟩ := mem_biUnion.1 hu
        obtain ⟨k', hk', hv⟩ := mem_biUnion.1 hv
        rw [P.comp_T _ _ _ hu, P.comp_T _ _ _ hv]
        intro h2
        have := P.comp_injective h2
        simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
        exact mem_compl.1 hk' (this ▸ hk)
    rwa [P.card_biUnion_T, P.card_biUnion_T] at h1
  refine ⟨(univ.filter fun p : Fin (2 * d) × Finset (Fin M) =>
    (M : ℝ) / 4 ≤ #p.2 ∧ (M : ℝ) / 4 ≤ #(p.2)ᶜ).image R, ?_, ?_, ?_⟩
  · refine (Nat.cast_le.2 (card_image_le.trans (card_filter_le _ _))).trans (le_of_eq ?_)
    simp
  · intro E hE
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hE
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
    refine ⟨(hR p).1, ?_⟩
    rw [(hR p).2]
    push_cast
    calc (M * q : ℝ) ^ 2 / 16 = M / 4 * q * (M / 4 * q) := by ring
      _ ≤ _ := by gcongr
  · intro S' hS' _ hmeet i
    set K := P.joined (S' ∩ P.inside) with hK
    -- the sets of the family as points of a graph
    let Γ : SimpleGraph (Fin M) := SimpleGraph.fromRel fun k k' =>
      ∃ u ∈ P.T i k, ∃ v ∈ P.T i k', K.Reachable u v
    have hTr : ∀ k, ∀ u ∈ P.T i k, ∀ v ∈ P.T i k, K.Reachable u v := fun k u hu v hv =>
      (SimpleGraph.ConnectedComponent.exact
        ((P.comp_T i k u hu).trans (P.comp_T i k v hv).symm)).mono (P.le_joined _)
    have hΓ : ∀ {k k'}, Γ.Reachable k k' → ∀ u ∈ P.T i k, ∀ v ∈ P.T i k', K.Reachable u v := by
      rintro k k' ⟨p⟩
      induction p with
      | nil => exact hTr _
      | cons hadj _ ih =>
        intro u hu v hv
        rw [SimpleGraph.fromRel_adj] at hadj
        obtain ⟨-, ⟨u', hu', v', hv', h1⟩ | ⟨u', hu', v', hv', h1⟩⟩ := hadj
        · exact ((hTr _ u hu u' hu').trans h1).trans (ih v' hv' v hv)
        · exact ((hTr _ u hu v' hv').trans h1.symm).trans (ih u' hu' v hv)
    by_contra hne
    push Not at hne
    have hsmall : ∀ C : Γ.ConnectedComponent, (C.supp.ncard : ℝ) ≤
        (1 - 1 / 2) * Nat.card (Fin M) := by
      intro C
      by_contra hC
      push Not at hC
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_eq_toFinset_card'] at hC
      obtain ⟨k, hk, k', hk', u, hu, v, hv, h1⟩ := hne C.supp.toFinset (by linarith)
      rw [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at hk hk'
      exact h1 (hΓ (SimpleGraph.ConnectedComponent.exact (hk.trans hk'.symm)) u hu v hv)
    obtain ⟨A, hA, ⟨h1, -⟩, h2, -⟩ :=
      Section9.exists_split_of_components_le Γ (by norm_num : (0 : ℝ) < 1 / 2) hsmall
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_eq_toFinset_card'] at h1 h2
    have h3 : (Aᶜ).toFinset = (A.toFinset)ᶜ := by simp
    rw [h3] at h2
    refine hmeet (R (i, A.toFinset)) (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _,
      by simp only; linarith, by simp only; linarith⟩)) (disjoint_left.2 fun e he he' => ?_)
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_between.1 he'
    have huf := P.biUnion_subset_family i _ hu
    have hvf := P.biUnion_subset_family i _ hv
    obtain ⟨k, hk, hu⟩ := mem_biUnion.1 hu
    obtain ⟨k', hk', hv⟩ := mem_biUnion.1 hv
    have hkk : k ≠ k' := fun h => mem_compl.1 hk' (h ▸ hk)
    have hin : s(u, v) ∈ S' ∩ P.inside := mem_inter.2 ⟨he, P.mem_inside.2 ⟨hS' he, i, by
      intro w hw
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact huf
      · exact hvf⟩⟩
    have huv : u ≠ v := by
      rintro rfl
      have := (mem_newPairs.1 (hS' he)).1
      simp at this
    have hadj : K.Adj u v := Or.inr ((SimpleGraph.fromEdgeSet_adj _).2 ⟨mem_coe.2 hin, huv⟩)
    have h4 := hA k k' ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hkk, Or.inl ⟨u, hu, v, hv,
      hadj.reachable⟩⟩)
    rw [mem_compl, Set.mem_toFinset] at hk'
    exact hk' (h4.1 (Set.mem_toFinset.1 hk))

variable [NeZero d]

/-- The new edges `S` contain pairs `y i c`, `z i c` from the branches to the families, and in each
family the two points in question are joined by new edges in the family. -/
def HasLinks (S : Finset (Sym2 (Fin n))) : Prop :=
  ∃ y z : Fin (2 * d) → Fin 2 → Fin n, (∀ i c, y i c ∈ P.B i c) ∧
    (∀ i c, z i c ∈ P.family (CyclePoints.target i c)) ∧ (∀ i c, s(y i c, z i c) ∈ S) ∧
      ∀ i, (P.joined (S ∩ P.inside)).Reachable (z i 0) (z (i + 1) 1)

/-- **The links.** After `s'` further edges there are new edges from every branch to the large part
to which it leads, except with a small probability. -/
theorem probNew_not_hasLinks_le (hM : 1 ≤ M) {s s' : ℕ} (hs : s + s' ≤ #(newPairs G)) :
    probNew (s + s') G (fun S => ¬ P.HasLinks S) ≤
      2 * d * 2 ^ M * Real.exp (-(s * ((M * q : ℝ) ^ 2 / 16) / n.choose 2)) +
        4 * d * Real.exp (-(s' * (b * (M / 2 * q)) / n.choose 2)) := by
  classical
  refine (probNew_add_le (P := fun S => P.IsLarge (S ∩ P.inside)) (K := 4 * d)
    (ϱ := b * (M / 2 * q)) hs ?_ (by positivity)).trans
    (add_le_add_left (P.probNew_not_isLarge_le hM (by omega)) _)
  intro S _ _ hS
  choose A hA hreach using hS
  let R : Fin (2 * d) × Fin 2 → Finset (Sym2 (Fin n)) := fun p =>
    between (P.B p.1 p.2) ((A (CyclePoints.target p.1 p.2)).biUnion
      (P.T (CyclePoints.target p.1 p.2)))
  have hR : ∀ p, R p ⊆ newPairs G ∧ #(R p) = b * (#(A (CyclePoints.target p.1 p.2)) * q) := by
    intro p
    have h1 := P.between_subset (A := P.B p.1 p.2)
      (P.biUnion_subset_family (CyclePoints.target p.1 p.2) (A (CyclePoints.target p.1 p.2)))
      fun u hu v hv => by
        obtain ⟨k, -, hv⟩ := mem_biUnion.1 hv
        rw [P.comp_B _ _ _ hu, P.comp_T _ _ _ hv]
        exact fun h2 => by simpa using P.comp_injective h2
    rwa [P.card_biUnion_T, P.card_B] at h1
  refine ⟨univ.image R, ?_, ?_, ?_⟩
  · refine (Nat.cast_le.2 card_image_le).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast; ring
  · intro E hE
    obtain ⟨p, -, rfl⟩ := mem_image.1 hE
    refine ⟨(hR p).1, ?_⟩
    rw [(hR p).2]
    push_cast
    have := (hA (CyclePoints.target p.1 p.2)).le
    gcongr
  · intro S' _ hSS' hmeet
    have h1 : ∀ (i : Fin (2 * d)) (c : Fin 2), ∃ y ∈ P.B i c, ∃ z,
        (∃ k ∈ A (CyclePoints.target i c), z ∈ P.T (CyclePoints.target i c) k) ∧ s(y, z) ∈ S' := by
      intro i c
      obtain ⟨e, he, he'⟩ := not_disjoint_iff.1 (hmeet _ (mem_image_of_mem _ (mem_univ (i, c))))
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_between.1 he'
      obtain ⟨k, hk, hv⟩ := mem_biUnion.1 hv
      exact ⟨u, hu, v, ⟨k, hk, hv⟩, he⟩
    choose y hy z hz hyz using h1
    refine ⟨y, z, hy, fun i c => ?_, hyz, fun i => ?_⟩
    · obtain ⟨k, -, hk⟩ := hz i c
      exact P.mem_family.2 ⟨k, hk⟩
    · obtain ⟨k, hk, hzk⟩ := hz i 0
      obtain ⟨k', hk', hzk'⟩ := hz (i + 1) 1
      have ht : CyclePoints.target (i + 1) 1 = i := by simp [CyclePoints.target]
      have ht' : CyclePoints.target i 0 = i := by simp [CyclePoints.target]
      rw [ht'] at hk hzk
      rw [ht] at hk' hzk'
      exact (hreach i k hk k' hk' _ hzk _ hzk').mono
        (P.joined_mono (inter_subset_inter_right hSS'))

end CycleParts

end Erdos1960
