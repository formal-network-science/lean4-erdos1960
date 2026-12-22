module

public import Erdos1960.Model.Prob
public import Erdos1960.Model.Subgraphs
public import Mathlib.Data.Fintype.CardEmbedding

/-! # The probability that given subgraphs are isolated

The probability that given connected subgraphs without common points are isolated subgraphs of
`Γ_{n,N}`, and the factorial moments of the number of components of a given type. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N k : ℕ}

/-- The probability that subgraphs without common points, with `v` points and `e` edges together,
are isolated subgraphs of `Γ_{n,N}`. The binomial coefficient is `0` when `N < e`. -/
noncomputable def isoProb (n N v e : ℕ) : ℝ :=
  if e ≤ N then (((n - v).choose 2).choose (N - e) : ℝ) / (n.choose 2).choose N else 0

theorem isoProb_nonneg (n N v e : ℕ) : 0 ≤ isoProb n N v e := by
  unfold isoProb; split_ifs <;> positivity

open Classical in
/-- The pairs with an endpoint in `A`. -/
noncomputable def touching (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  {e ∈ pairs n | ∃ v ∈ A, v ∈ e}

theorem card_touching (A : Finset (Fin n)) :
    #(touching A) + (n - #A).choose 2 = n.choose 2 := by
  classical
  have h : (pairs n).filter (fun e => ¬ ∃ v ∈ A, v ∈ e) = (Aᶜ).offDiag.image Sym2.mk.uncurry := by
    ext e
    induction e with
    | _ u v =>
      simp only [mem_filter, mem_pairs, mem_image, mem_offDiag, mem_compl, Sym2.mk_isDiag_iff,
        Sym2.mem_iff, Prod.exists, Function.uncurry_apply_pair]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨u, v, ⟨fun h => h2 ⟨u, h, Or.inl rfl⟩, fun h => h2 ⟨v, h, Or.inr rfl⟩, h1⟩, rfl⟩
      · rintro ⟨a, b, ⟨ha, hb, hab⟩, h⟩
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hab, by rintro ⟨w, hw, rfl | rfl⟩ <;> contradiction⟩
        · exact ⟨hab.symm, by rintro ⟨w, hw, rfl | rfl⟩ <;> contradiction⟩
  have h2 := card_filter_add_card_filter_not (s := pairs n) fun e => ∃ v ∈ A, v ∈ e
  rw [h, card_pairs] at h2
  rw [← h2, touching]
  congr 1
  have := Sym2.card_image_offDiag (Aᶜ)
  rw [card_compl, Fintype.card_fin] at this
  exact this.symm

/-- **(2.13), (2.14)** (`eq:2.14:general`), the exact value. The probability that given subgraphs
without common points are isolated subgraphs of `Γ_{n,N}`. -/
theorem prob_forall_isIsolated {ι : Type*} (t : Finset ι)
    (S : ι → (⊤ : SimpleGraph (Fin n)).Subgraph)
    (hd : (t : Set ι).Pairwise fun i j => Disjoint (S i).verts (S j).verts) :
    prob n N (fun G => ∀ i ∈ t, IsIsolated (S i) G) =
      isoProb n N (∑ i ∈ t, (S i).verts.ncard) (∑ i ∈ t, (S i).edgeSet.ncard) := by
  classical
  let A : Finset (Fin n) := t.biUnion fun i => (S i).verts.toFinset
  let E : Finset (Sym2 (Fin n)) := t.biUnion fun i => (S i).edgeSet.toFinset
  have hmA : ∀ {v}, v ∈ A ↔ ∃ i ∈ t, v ∈ (S i).verts := by simp [A]
  have hmE : ∀ {e}, e ∈ E ↔ ∃ i ∈ t, e ∈ (S i).edgeSet := by simp [E]
  have hend : ∀ {i} {e : Sym2 (Fin n)}, e ∈ (S i).edgeSet → ∀ v ∈ e, v ∈ (S i).verts :=
    fun he v hv => SimpleGraph.Subgraph.mem_verts_of_mem_edge he hv
  have hEp : E ⊆ pairs n := fun e he => by
    obtain ⟨i, -, hi⟩ := hmE.1 he
    rw [pairs, SimpleGraph.mem_edgeFinset]
    exact (S i).edgeSet_subset hi
  have hET : E ⊆ touching A := fun e he => by
    obtain ⟨i, hi, hie⟩ := hmE.1 he
    refine mem_filter.2 ⟨hEp he, ?_⟩
    induction e with
    | _ u v => exact ⟨u, hmA.2 ⟨i, hi, hend hie u (by simp)⟩, by simp⟩
  have hA : #A = ∑ i ∈ t, (S i).verts.ncard := by
    rw [card_biUnion fun i hi j hj hij => Set.disjoint_toFinset.2 (hd hi hj hij)]
    exact sum_congr rfl fun i _ => (Set.ncard_eq_toFinset_card' _).symm
  have hE : #E = ∑ i ∈ t, (S i).edgeSet.ncard := by
    rw [card_biUnion fun i hi j hj hij => Set.disjoint_toFinset.2 <| Set.disjoint_left.2
      fun e he he' => by
        induction e with
        | _ u v => exact Set.disjoint_left.1 (hd hi hj hij) (hend he u (by simp))
                    (hend he' u (by simp))]
    exact sum_congr rfl fun i _ => (Set.ncard_eq_toFinset_card' _).symm
  -- all are isolated when the edges with an endpoint in one of them are the edges of them
  have key : ∀ G : SimpleGraph (Fin n), (∀ i ∈ t, IsIsolated (S i) G) ↔
      (E : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
        Disjoint ((touching A \ E : Finset _) : Set (Sym2 (Fin n))) G.edgeSet := by
    intro G
    constructor
    · intro h
      refine ⟨fun e he => ?_, Set.disjoint_left.2 fun e he heG => ?_⟩
      · obtain ⟨i, hi, hie⟩ := hmE.1 (mem_coe.1 he)
        induction e with
        | _ u v => exact (h i hi _ ⟨u, hend hie u (by simp), by simp⟩).2 hie
      · obtain ⟨he, heE⟩ := mem_sdiff.1 (mem_coe.1 he)
        obtain ⟨-, v, hv, hve⟩ := mem_filter.1 he
        obtain ⟨i, hi, hvi⟩ := hmA.1 hv
        exact heE (hmE.2 ⟨i, hi, (h i hi e ⟨v, hvi, hve⟩).1 heG⟩)
    · rintro ⟨h1, h2⟩ i hi e ⟨v, hv, hve⟩
      refine ⟨fun heG => ?_, fun he => h1 (mem_coe.2 (hmE.2 ⟨i, hi, he⟩))⟩
      by_contra hne
      have heE : e ∈ E := by
        by_contra heE
        refine Set.disjoint_left.1 h2 (mem_coe.2 (mem_sdiff.2 ⟨mem_filter.2 ⟨?_, v,
          hmA.2 ⟨i, hi, hv⟩, hve⟩, heE⟩)) heG
        exact mem_coe.1 (edgeSet_subset_pairs G heG)
      obtain ⟨j, hj, hje⟩ := hmE.1 heE
      have hij : i ≠ j := by rintro rfl; exact hne hje
      exact Set.disjoint_left.1 (hd hi hj hij) hv (hend hje v hve)
  rw [prob_congr fun G _ => key G, ← hA, ← hE, isoProb]
  split_ifs with hN
  · have hTp : touching A \ E ⊆ pairs n := fun e he => (mem_filter.1 (mem_sdiff.1 he).1).1
    rw [prob_edges hEp hTp disjoint_sdiff hN, card_sdiff_of_subset hET]
    have h1 := card_touching A
    have h2 := card_le_card hET
    congr 3
    omega
  · refine le_antisymm ((prob_mono fun G _ h => h.1).trans_eq
      (prob_subset_eq_zero (not_le.1 hN))) (prob_nonneg _)

/-- The probability that a given subgraph is an isolated subgraph of `Γ_{n,N}`. -/
theorem prob_isIsolated (S : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    prob n N (IsIsolated S) = isoProb n N S.verts.ncard S.edgeSet.ncard := by
  have := prob_forall_isIsolated (N := N) (univ : Finset (Fin 1)) (fun _ => S)
    fun i _ j _ hij => absurd (Subsingleton.elim i j) hij
  simpa using this

/-! ### Factorial moments -/

theorem ncard_edgeSet_coe (S : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    S.coe.edgeSet.ncard = S.edgeSet.ncard := by
  rw [← S.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective)]

/-- The `r`-tuples of subgraphs of the class `𝒮` without common points. -/
noncomputable def disjointTuples (r : ℕ) (𝒮 : Set (⊤ : SimpleGraph (Fin n)).Subgraph) :
    Finset (Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph) :=
  (Set.toFinite {S | (∀ i, S i ∈ 𝒮) ∧
    Pairwise fun i j => Disjoint (S i).verts (S j).verts}).toFinset

theorem mem_disjointTuples {r : ℕ} {𝒮 : Set (⊤ : SimpleGraph (Fin n)).Subgraph}
    {S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph} : S ∈ disjointTuples r 𝒮 ↔
      (∀ i, S i ∈ 𝒮) ∧ Pairwise fun i j => Disjoint (S i).verts (S j).verts := by
  simp [disjointTuples]

/-- The factorial moments of the number of isolated subgraphs of a class of connected graphs: the
sum over the tuples of subgraphs without common points. -/
theorem mean_descFactorial_isolated (𝒮 : Set (⊤ : SimpleGraph (Fin n)).Subgraph)
    (h𝒮 : ∀ S ∈ 𝒮, S.coe.Connected) (r : ℕ) :
    mean n N (fun G => ({S ∈ 𝒮 | IsIsolated S G}.ncard.descFactorial r : ℝ)) =
      ∑ S ∈ disjointTuples r 𝒮,
        isoProb n N (∑ i, (S i).verts.ncard) (∑ i, (S i).edgeSet.ncard) := by
  classical
  have h1 : ∀ G : SimpleGraph (Fin n), {S ∈ 𝒮 | IsIsolated S G}.ncard.descFactorial r =
      #{S ∈ disjointTuples r 𝒮 | ∀ i ∈ (univ : Finset (Fin r)), IsIsolated (S i) G} := by
    intro G
    have h2 := Fintype.card_embedding_eq (α := Fin r) (β := {S ∈ 𝒮 | IsIsolated S G})
    rw [Fintype.card_fin, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card'] at h2
    rw [← h2, ← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun f => ⟨fun i => (f i).1, ?_⟩,
      fun S => ⟨fun i => ⟨S.1 i, ?_⟩, ?_⟩, fun f => rfl, fun S => rfl⟩
    · refine mem_filter.2 ⟨mem_disjointTuples.2 ⟨fun i => (f i).2.1, fun i j hij => ?_⟩,
        fun i _ => (f i).2.2⟩
      by_contra hd
      exact hij (f.injective (Subtype.ext ((f i).2.2.eq_of_not_disjoint (f j).2.2
        (h𝒮 _ (f i).2.1) (h𝒮 _ (f j).2.1) hd)))
    · have := mem_filter.1 S.2
      exact ⟨(mem_disjointTuples.1 this.1).1 i, this.2 i (mem_univ i)⟩
    · intro i j hij
      by_contra hne
      have := mem_disjointTuples.1 (mem_filter.1 S.2).1
      have hS : S.1 i = S.1 j := congrArg Subtype.val hij
      obtain ⟨⟨v, hv⟩⟩ := (h𝒮 _ (this.1 i)).nonempty
      exact Set.disjoint_left.1 (this.2 hne) hv (hS ▸ hv)
  simp_rw [h1]
  have h2 := mean_card (n := n) (N := N) (disjointTuples r 𝒮)
    fun S G => ∀ i ∈ (univ : Finset (Fin r)), IsIsolated (S i) G
  refine Eq.trans (mean_congr fun G _ => by congr!) (h2.trans ?_)
  exact sum_congr rfl fun S hS => prob_forall_isIsolated univ S
    fun i _ j _ hij => (mem_disjointTuples.1 hS).2 hij

/-- The factorial moments of the number of the isolated subgraphs of one type, with `k` points and
`l` edges, of which there are `T` on `k` labelled points. -/
theorem mean_descFactorial_type (P : ∀ {V : Type}, SimpleGraph V → Prop)
    (hP : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, (G ≃g H) → P G → P H)
    {l : ℕ} (hc : ∀ {V : Type} {G : SimpleGraph V}, P G → G.Connected)
    (hl : ∀ {H : SimpleGraph (Fin k)}, P H → H.edgeSet.ncard = l) (r : ℕ) :
    mean n N (fun G => ({S : (⊤ : SimpleGraph (Fin n)).Subgraph |
      (S.verts.ncard = k ∧ P S.coe) ∧ IsIsolated S G}.ncard.descFactorial r : ℝ)) =
      ({H : SimpleGraph (Fin k) | P H}.ncard / k.factorial : ℝ) ^ r * n.descFactorial (r * k) *
        isoProb n N (r * k) (r * l) := by
  classical
  have hE : ∀ S : (⊤ : SimpleGraph (Fin n)).Subgraph, S.verts.ncard = k → P S.coe →
      S.edgeSet.ncard = l := by
    intro S hS hPS
    let e : Fin k ≃ S.verts := (Fintype.equivFinOfCardEq (by
      rw [← hS, Set.ncard_eq_toFinset_card', Set.toFinset_card])).symm
    have φ := SimpleGraph.Iso.comap e S.coe
    have h1 := Nat.card_congr φ.mapEdgeSet
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ncard_edgeSet_coe] at h1
    rw [← h1, hl (hP φ.symm hPS)]
  have h := mean_descFactorial_isolated (N := N)
    {S : (⊤ : SimpleGraph (Fin n)).Subgraph | S.verts.ncard = k ∧ P S.coe} (fun S hS => hc hS.2) r
  simp only [Set.mem_ofPred_eq] at h
  rw [h]
  have h1 : ∀ S ∈ disjointTuples r
      {S : (⊤ : SimpleGraph (Fin n)).Subgraph | S.verts.ncard = k ∧ P S.coe},
      isoProb n N (∑ i, (S i).verts.ncard) (∑ i, (S i).edgeSet.ncard) =
        isoProb n N (r * k) (r * l) := by
    intro S hS
    have hS := (mem_disjointTuples.1 hS).1
    rw [sum_congr rfl fun i _ => (hS i).1, sum_congr rfl fun i _ => hE _ (hS i).1 (hS i).2]
    simp
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
  congr 1
  have h2 := ncard_disjoint_tuples (r := r) (fun _ => P) (fun _ => hP) (fun _ => k)
    (univ : Finset (Fin n))
  have h3 : #(disjointTuples r
      {S : (⊤ : SimpleGraph (Fin n)).Subgraph | S.verts.ncard = k ∧ P S.coe}) =
      {S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph |
        (∀ i, (S i).verts ⊆ (univ : Finset (Fin n)) ∧ (S i).verts.ncard = k ∧ P (S i).coe) ∧
          Pairwise fun i j => Disjoint (S i).verts (S j).verts}.ncard := by
    rw [disjointTuples, ← Set.ncard_eq_toFinset_card]
    congr 1
    ext S
    simp
  rw [← h3] at h2
  simp only [prod_const, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have hk : ((k.factorial : ℕ) : ℝ) ^ r ≠ 0 := by positivity
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff hk]
  have h4 : ((#(disjointTuples r {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
      S.verts.ncard = k ∧ P S.coe}) * k.factorial ^ r : ℕ) : ℝ) =
      ((n.descFactorial (r * k) * {H : SimpleGraph (Fin k) | P H}.ncard ^ r : ℕ) : ℝ) :=
    congrArg _ h2
  push_cast at h4
  rw [h4]; ring

/-! ### Cycles -/

/-- Cycles are connected. -/
theorem connected_cycleGraph {k : ℕ} (hk : 3 ≤ k) : (SimpleGraph.cycleGraph k).Connected := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact SimpleGraph.connected_cycleGraph_add_one

/-- A cycle of order `k ≥ 3` has `k` edges. -/
theorem ncard_edgeSet_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.cycleGraph k).edgeSet.ncard = k := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := (SimpleGraph.cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

end Erdos1960
