module

public import Erdos1960.Model.Isolated
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fintype.Perm

/-! # Section 3: the subgraphs of `Γ_{n,N}` of a given type

The number of the subgraphs of `Γ_{n,N}` that belong to a class of subgraphs of the complete graph:
its mean value and its binomial moments, as sums over the class. The graphs on `k` labelled points
that are isomorphic with a given graph are counted by its automorphisms. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N k : ℕ}

/-! ### The cycles on `k` labelled points -/

section Automorphisms

open scoped Fin.CommRing Fin.NatCast

/-- The rotations and the reflections of a cycle. -/
private def cycleAut (m : ℕ) (p : Bool × Fin (m + 3)) :
    SimpleGraph.cycleGraph (m + 3) ≃g SimpleGraph.cycleGraph (m + 3) where
  toEquiv := if p.1 then Equiv.addLeft p.2 else Equiv.subLeft p.2
  map_rel_iff' := by
    intro u v
    rcases p with ⟨b, a⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.subLeft_apply,
        SimpleGraph.cycleGraph_adj]
      rw [show a - u - (a - v) = v - u by abel, show a - v - (a - u) = u - v by abel]
      exact or_comm
    · simp only [↓reduceIte, Equiv.coe_addLeft, SimpleGraph.cycleGraph_adj,
        add_sub_add_left_eq_sub]

private theorem two_ne_zero_fin (m : ℕ) : (1 : Fin (m + 3)) + 1 ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.reduceAdd] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

private theorem cycleAut_bijective (m : ℕ) : Function.Bijective (cycleAut m) := by
  constructor
  · rintro ⟨b, a⟩ ⟨b', a'⟩ h
    have h0 : cycleAut m (b, a) 0 = cycleAut m (b', a') 0 := by rw [h]
    have h1 : cycleAut m (b, a) 1 = cycleAut m (b', a') 1 := by rw [h]
    cases b <;> cases b' <;> simp [cycleAut] at h0 h1 <;> subst h0
    · rfl
    · exact absurd (by linear_combination -h1) (two_ne_zero_fin m)
    · exact absurd (by linear_combination h1) (two_ne_zero_fin m)
    · rfl
  · intro φ
    have hadj : ∀ x : Fin (m + 3), φ (x + 1) = φ x + 1 ∨ φ (x + 1) = φ x - 1 := by
      intro x
      have : (SimpleGraph.cycleGraph (m + 3)).Adj (φ (x + 1)) (φ x) :=
        φ.map_rel_iff.2 (by rw [SimpleGraph.cycleGraph_adj]; left; abel)
      rw [SimpleGraph.cycleGraph_adj] at this
      rcases this with h | h
      · left; linear_combination h
      · right; linear_combination -h
    have hne : ∀ x : Fin (m + 3), φ (x + 1 + 1) ≠ φ x := by
      intro x h
      have := φ.injective h
      exact two_ne_zero_fin m (by linear_combination this)
    rcases hadj 0 with h | h
    · refine ⟨(true, φ 0), ?_⟩
      have key : ∀ j : ℕ, φ (j : Fin (m + 3)) = φ 0 + j ∧
          φ ((j : Fin (m + 3)) + 1) = φ 0 + j + 1 := by
        intro j
        induction j with
        | zero => simpa using h
        | succ j ih =>
          push_cast
          refine ⟨by rw [ih.2]; abel, ?_⟩
          rcases hadj (j + 1) with h' | h'
          · rw [h', ih.2]; abel
          · refine absurd ?_ (hne j)
            rw [h', ih.2, ih.1]; abel
      ext x
      have := (key x.val).1
      rw [Fin.cast_val_eq_self] at this
      simp [cycleAut, this]
    · refine ⟨(false, φ 0), ?_⟩
      have key : ∀ j : ℕ, φ (j : Fin (m + 3)) = φ 0 - j ∧
          φ ((j : Fin (m + 3)) + 1) = φ 0 - j - 1 := by
        intro j
        induction j with
        | zero => simpa using h
        | succ j ih =>
          push_cast
          refine ⟨by rw [ih.2]; abel, ?_⟩
          rcases hadj (j + 1) with h' | h'
          · refine absurd ?_ (hne j)
            rw [h', ih.2, ih.1]; abel
          · rw [h', ih.2]; abel
      ext x
      have := (key x.val).1
      rw [Fin.cast_val_eq_self] at this
      simp [cycleAut, this]

/-- A cycle of order `k ≥ 3` has `2k` automorphisms: `k` rotations and `k` reflections. -/
theorem card_aut_cycleGraph (hk : 3 ≤ k) :
    Nat.card (SimpleGraph.cycleGraph k ≃g SimpleGraph.cycleGraph k) = 2 * k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← Nat.card_congr (Equiv.ofBijective _ (cycleAut_bijective m)), Nat.card_prod]
  simp

end Automorphisms

/-- The number of graphs on `k` labelled points that are isomorphic with `F`, times the number of
automorphisms of `F`, is `k!`. -/
theorem ncard_iso_mul_card_aut (F : SimpleGraph (Fin k)) :
    {H : SimpleGraph (Fin k) | Nonempty (F ≃g H)}.ncard * Nat.card (F ≃g F) = k.factorial := by
  classical
  have hb : Function.Bijective
      fun p : (Σ H : {H : SimpleGraph (Fin k) | Nonempty (F ≃g H)}, F ≃g H.1) => p.2.toEquiv := by
    constructor
    · rintro ⟨⟨H, hH⟩, φ⟩ ⟨⟨H', hH'⟩, φ'⟩ h
      have h' : ∀ x, φ x = φ' x := fun x => congrArg (fun σ : Equiv.Perm (Fin k) => σ x) h
      obtain rfl : H = H' := by
        ext u v
        obtain ⟨a, rfl⟩ := φ.surjective u
        obtain ⟨b, rfl⟩ := φ.surjective v
        have h1 := φ.map_rel_iff (a := a) (b := b)
        have h2 := φ'.map_rel_iff (a := a) (b := b)
        rw [← h' a, ← h' b] at h2
        exact h1.trans h2.symm
      congr 1
      exact RelIso.ext h'
    · intro σ
      exact ⟨⟨⟨F.map σ.toEmbedding, ⟨SimpleGraph.Iso.map σ F⟩⟩, SimpleGraph.Iso.map σ F⟩, rfl⟩
  have h1 := Nat.card_congr (Equiv.ofBijective _ hb)
  have : ∀ H : {H : SimpleGraph (Fin k) | Nonempty (F ≃g H)}, Finite (F ≃g H.1) := fun H =>
    Finite.of_injective (fun φ => φ.toEquiv) RelIso.toEquiv_injective
  rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin k)), Fintype.card_perm,
    Fintype.card_fin] at h1
  rw [← h1, Finset.sum_congr rfl (g := fun _ => Nat.card (F ≃g F)) fun H _ => ?_]
  · rw [sum_const, smul_eq_mul, card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  · obtain ⟨φ⟩ := H.2
    exact Nat.card_congr ⟨fun ψ => ψ.trans φ.symm, fun ψ => ψ.trans φ,
      fun ψ => by ext; simp, fun ψ => by ext; simp⟩

/-! ### Subgraphs of a graph and of the complete graph -/

/-- A subgraph of `G` as a subgraph of the complete graph. -/
def inComplete {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    (⊤ : SimpleGraph V).Subgraph where
  verts := H.verts
  Adj := H.Adj
  adj_sub h := (H.adj_sub h).ne
  edge_vert := H.edge_vert
  symm := H.symm

theorem inComplete_injective {V : Type*} {G : SimpleGraph V} :
    Function.Injective (inComplete : G.Subgraph → _) := fun _ _ h =>
  SimpleGraph.Subgraph.ext
    (congrArg (fun S : (⊤ : SimpleGraph V).Subgraph => S.verts) h)
    (congrArg (fun S : (⊤ : SimpleGraph V).Subgraph => S.Adj) h)

theorem inComplete_coe {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    (inComplete H).coe = H.coe := rfl

theorem edgeSet_inComplete {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    (inComplete H).edgeSet = H.edgeSet := by
  ext e
  induction e with
  | _ u v => rfl

/-- The subgraphs of `G` are the subgraphs of the complete graph whose edges are edges of `G`. -/
theorem range_inComplete {V : Type*} (G : SimpleGraph V) :
    Set.range (inComplete : G.Subgraph → _) = {S | S.edgeSet ⊆ G.edgeSet} := by
  ext S
  constructor
  · rintro ⟨H, rfl⟩
    rw [Set.mem_ofPred_eq, edgeSet_inComplete]
    exact H.edgeSet_subset
  · intro h
    exact ⟨⟨S.verts, S.Adj, fun {u v} huv => h (a := s(u, v)) huv, S.edge_vert, S.symm⟩, rfl⟩

/-- The number of the subgraphs of `G` with a property, counted in the complete graph. -/
theorem ncard_inComplete {V : Type*} (Q : (⊤ : SimpleGraph V).Subgraph → Prop)
    (G : SimpleGraph V) :
    {H : G.Subgraph | Q (inComplete H)}.ncard =
      {S : (⊤ : SimpleGraph V).Subgraph | Q S ∧ S.edgeSet ⊆ G.edgeSet}.ncard := by
  rw [← Set.ncard_image_of_injective _ inComplete_injective]
  congr 1
  ext S
  constructor
  · rintro ⟨H, hH, rfl⟩
    exact ⟨hH, (range_inComplete G).le ⟨H, rfl⟩⟩
  · rintro ⟨hQ, hS⟩
    obtain ⟨H, rfl⟩ := (range_inComplete G).ge hS
    exact ⟨H, hQ, rfl⟩

/-- The edges of the subgraphs of a family. -/
def unionEdges {ι : Type*} (t : Finset ι) (S : ι → (⊤ : SimpleGraph (Fin n)).Subgraph) :
    Set (Sym2 (Fin n)) :=
  ⋃ i ∈ t, (S i).edgeSet

/-- The probability that `Γ_{n,N}` contains the subgraphs of a family. -/
theorem prob_forall_edgeSet_subset {ι : Type*} (t : Finset ι)
    (S : ι → (⊤ : SimpleGraph (Fin n)).Subgraph) :
    prob n N (fun G => ∀ i ∈ t, (S i).edgeSet ⊆ G.edgeSet) =
      edgeProb n N (unionEdges t S).ncard := by
  classical
  have hfin : (unionEdges t S).Finite := Set.toFinite _
  have hsub : hfin.toFinset ⊆ pairs n := fun e he => by
    obtain ⟨i, -, hi⟩ := Set.mem_iUnion₂.1 (hfin.mem_toFinset.1 he)
    rw [pairs, SimpleGraph.mem_edgeFinset]
    exact (S i).edgeSet_subset hi
  have h := prob_subset_eq_edgeProb (N := N) hsub
  rw [Set.ncard_eq_toFinset_card _ hfin, ← h]
  refine prob_congr fun G _ => ?_
  rw [hfin.coe_toFinset, unionEdges, Set.iUnion₂_subset_iff]

open Classical in
/-- The binomial moments of the number of the subgraphs of `Γ_{n,N}` from a class: the sum over the
sets of `r` subgraphs of the class. -/
theorem mean_choose_ncard_subgraphs (𝒮 : Set (⊤ : SimpleGraph (Fin n)).Subgraph) (r : ℕ) :
    mean n N (fun G => ({S ∈ 𝒮 | S.edgeSet ⊆ G.edgeSet}.ncard.choose r : ℝ)) =
      ∑ t ∈ (Set.toFinite 𝒮).toFinset.powersetCard r, edgeProb n N (unionEdges t id).ncard := by
  have h := mean_choose_card (n := n) (N := N) (Set.toFinite 𝒮).toFinset
    (fun S G => S.edgeSet ⊆ G.edgeSet) r
  rw [← sum_congr rfl fun t _ => prob_forall_edgeSet_subset (N := N) t id]
  refine Eq.trans (mean_congr fun G _ => ?_) h
  congr 2
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  congr 1
  ext S
  simp

/-- The mean number of the subgraphs of `Γ_{n,N}` from a class. -/
theorem mean_ncard_subgraphs (𝒮 : Set (⊤ : SimpleGraph (Fin n)).Subgraph) :
    mean n N (fun G => ({S ∈ 𝒮 | S.edgeSet ⊆ G.edgeSet}.ncard : ℝ)) =
      ∑ S ∈ (Set.toFinite 𝒮).toFinset, edgeProb n N S.edgeSet.ncard := by
  classical
  have h := mean_choose_ncard_subgraphs (N := N) 𝒮 1
  simp only [Nat.choose_one_right] at h
  rw [h, powersetCard_one, sum_map]
  refine sum_congr rfl fun S _ => ?_
  simp [unionEdges]

/-- Isomorphic graphs have the same number of edges. -/
theorem ncard_edgeSet_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr φ.mapEdgeSet

/-- The mean number of the subgraphs of `Γ_{n,N}` of a type with `k` points and `l` edges, of which
there are `T` on `k` labelled points. -/
theorem mean_ncard_type (P : ∀ {V : Type}, SimpleGraph V → Prop)
    (hP : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, (G ≃g H) → P G → P H) {l : ℕ}
    (hl : ∀ {H : SimpleGraph (Fin k)}, P H → H.edgeSet.ncard = l) :
    mean n N (fun G => ({S : (⊤ : SimpleGraph (Fin n)).Subgraph |
      (S.verts.ncard = k ∧ P S.coe) ∧ S.edgeSet ⊆ G.edgeSet}.ncard : ℝ)) =
      n.choose k * {H : SimpleGraph (Fin k) | P H}.ncard * edgeProb n N l := by
  have h := mean_ncard_subgraphs (N := N)
    {S : (⊤ : SimpleGraph (Fin n)).Subgraph | S.verts.ncard = k ∧ P S.coe}
  simp only [Set.mem_ofPred_eq] at h
  rw [h, sum_congr rfl (g := fun _ => edgeProb n N l) fun S hS => ?_, sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card, ncard_subgraphs P hP n k]
  · push_cast; ring
  · obtain ⟨hc, hS⟩ := (Set.Finite.mem_toFinset _).1 hS
    let e : Fin k ≃ S.verts := (Finite.equivFinOfCardEq (by
      rw [← hc, Nat.card_coe_set_eq])).symm
    have φ := SimpleGraph.Iso.comap e S.coe
    rw [← ncard_edgeSet_coe, ← ncard_edgeSet_eq_of_iso φ, hl (hP φ.symm hS)]

theorem connected_cycleGraph (hk : 3 ≤ k) : (SimpleGraph.cycleGraph k).Connected := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact SimpleGraph.connected_cycleGraph_add_one

/-- In a cycle every point has two neighbours. -/
theorem ncard_neighborSet_cycleGraph (hk : 3 ≤ k) (v : Fin k) :
    ((SimpleGraph.cycleGraph k).neighborSet v).ncard = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← SimpleGraph.cycleGraph_degree_three_le (v := v), Set.ncard_eq_toFinset_card',
    ← SimpleGraph.card_neighborFinset_eq_degree]
  rfl

/-- A cycle of order `k ≥ 3` has `k` edges. -/
theorem ncard_edgeSet_cycleGraph (hk : 3 ≤ k) : (SimpleGraph.cycleGraph k).edgeSet.ncard = k := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := (SimpleGraph.cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

end Erdos1960
