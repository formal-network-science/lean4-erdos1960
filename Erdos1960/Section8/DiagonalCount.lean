module

public import Erdos1960.Section3.Moments
public import Erdos1960.Model.Subgraphs
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 8: counting the cycles with diagonals

A cycle with exactly `d` diagonals is a cycle of the complete graph together with `d` of its
diagonals, such that `Γ_{n,N}` contains the edges of the cycle and these diagonals and none of the
others. This gives (8.3). -/

@[expose] public section

namespace Erdos1960.Diagonal

open Finset

variable {n N d k : ℕ}

/-- A subgraph of `G` as a subgraph of the complete graph. -/
def topSubgraph {G : SimpleGraph (Fin n)} (H : G.Subgraph) :
    (⊤ : SimpleGraph (Fin n)).Subgraph where
  verts := H.verts
  Adj := H.Adj
  adj_sub h := (H.adj_sub h).ne
  edge_vert h := H.edge_vert h
  symm := H.symm

theorem topSubgraph_injective {G : SimpleGraph (Fin n)} :
    Function.Injective (topSubgraph : G.Subgraph → _) := fun _ _ h =>
  SimpleGraph.Subgraph.ext
    (congrArg (fun S : (⊤ : SimpleGraph (Fin n)).Subgraph => S.verts) h)
    (congrArg (fun S : (⊤ : SimpleGraph (Fin n)).Subgraph => S.Adj) h)

theorem topSubgraph_edgeSet {G : SimpleGraph (Fin n)} (H : G.Subgraph) :
    (topSubgraph H).edgeSet = H.edgeSet := by
  ext e
  induction e with
  | _ u v => exact Iff.rfl

theorem exists_topSubgraph_eq {G : SimpleGraph (Fin n)} {S : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (h : S.edgeSet ⊆ G.edgeSet) : ∃ H : G.Subgraph, topSubgraph H = S :=
  ⟨⟨S.verts, S.Adj, fun {u v} huv => h (show s(u, v) ∈ S.edgeSet from huv),
    fun h => S.edge_vert h, S.symm⟩, rfl⟩

/-- `S` is a cycle of arbitrary order. -/
def IsCycleSubgraph {V : Type*} {G : SimpleGraph V} (S : G.Subgraph) : Prop :=
  ∃ k, 3 ≤ k ∧ Nonempty (SimpleGraph.cycleGraph k ≃g S.coe)

open Classical in
/-- The pairs of points of `S` that are not edges of `S`: when `S` is a cycle, its diagonals. -/
noncomputable def chords (S : (⊤ : SimpleGraph (Fin n)).Subgraph) : Finset (Sym2 (Fin n)) :=
  {e ∈ pairs n | (∀ v ∈ e, v ∈ S.verts) ∧ e ∉ S.edgeSet}

/-- A cycle has as many edges as points. -/
theorem ncard_edgeSet_of_cycle {G : SimpleGraph (Fin n)} {H : G.Subgraph} (hk : 3 ≤ k)
    (hH : Nonempty (SimpleGraph.cycleGraph k ≃g H.coe)) :
    H.verts.ncard = k ∧ H.edgeSet.ncard = k := by
  obtain ⟨φ⟩ := hH
  constructor
  · have := Nat.card_congr φ.toEquiv
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at this
    exact this.symm
  · have h1 := Nat.card_congr φ.mapEdgeSet
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h1
    rw [← H.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
      (Sym2.map.injective Subtype.val_injective), ← h1]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have h2 := (SimpleGraph.cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
    simp only [SimpleGraph.cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at h2
    rw [Set.ncard_eq_toFinset_card']
    change #(SimpleGraph.cycleGraph (m + 3)).edgeFinset = _
    omega

/-- A cycle of order `k` has `k (k - 3) / 2` diagonals. -/
theorem card_chords {S : (⊤ : SimpleGraph (Fin n)).Subgraph} (hk : 3 ≤ k)
    (hS : Nonempty (SimpleGraph.cycleGraph k ≃g S.coe)) :
    #(chords S) + k = k.choose 2 ∧ #(chords S) = k * (k - 3) / 2 := by
  classical
  obtain ⟨hv, he⟩ := ncard_edgeSet_of_cycle hk hS
  have h1 : #(chords S) + k = k.choose 2 := by
    let A : Finset (Fin n) := S.verts.toFinset
    have hA : #A = k := by rw [← hv, Set.ncard_eq_toFinset_card']
    have h2 : A.offDiag.image Sym2.mk.uncurry = chords S ∪ S.edgeSet.toFinset := by
      ext e
      induction e with
      | _ u v =>
        simp only [mem_image, mem_offDiag, Prod.exists, Function.uncurry_apply_pair, mem_union,
          chords, mem_filter, mem_pairs, Sym2.mk_isDiag_iff, Sym2.mem_iff, A, Set.mem_toFinset,
          SimpleGraph.Subgraph.mem_edgeSet]
        constructor
        · rintro ⟨a, b, ⟨ha, hb, hab⟩, h⟩
          by_cases hadj : S.Adj u v
          · exact Or.inr hadj
          · refine Or.inl ⟨?_, ?_, hadj⟩
            · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [hab, hab.symm]
            · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rintro w (rfl | rfl) <;>
                assumption
        · rintro (⟨h, h', -⟩ | h)
          · exact ⟨u, v, ⟨h' u (Or.inl rfl), h' v (Or.inr rfl), h⟩, rfl⟩
          · exact ⟨u, v, ⟨S.edge_vert h, S.edge_vert h.symm, h.ne⟩, rfl⟩
    have h3 := Sym2.card_image_offDiag A
    rw [h2, card_union_of_disjoint, hA, ← Set.ncard_eq_toFinset_card', he] at h3
    · exact h3
    · rw [disjoint_left]
      intro e h h'
      exact (mem_filter.1 h).2.2 (Set.mem_toFinset.1 h')
  refine ⟨h1, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  rw [Nat.choose_two_right, show m + 3 - 1 = m + 2 by omega] at h1
  rw [show m + 3 - 3 = m by omega]
  have h4 : (m + 3) * (m + 2) = (m + 3) * m + 2 * (m + 3) := by ring
  omega

/-- The diagonals of `H` in `G` are the chords that are edges of `G`. -/
theorem diagonals_eq {G : SimpleGraph (Fin n)} (H : G.Subgraph) :
    diagonals H = {e | e ∈ chords (topSubgraph H) ∧ e ∈ G.edgeSet} := by
  ext e
  simp only [diagonals, chords, Set.mem_ofPred_eq, mem_filter, topSubgraph_edgeSet]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨mem_coe.1 (edgeSet_subset_pairs G h1), h2, h3⟩, h1⟩
  · rintro ⟨⟨-, h2, h3⟩, h1⟩
    exact ⟨h1, h2, h3⟩

open Classical in
/-- The cycles of the complete graph on `n` points, each with `d` of its diagonals. -/
noncomputable def cyclesWithChords (n d : ℕ) :
    Finset ((_ : (⊤ : SimpleGraph (Fin n)).Subgraph) × Finset (Sym2 (Fin n))) :=
  ({S | IsCycleSubgraph S} : Finset (⊤ : SimpleGraph (Fin n)).Subgraph).sigma
    fun S => (chords S).powersetCard d

open Classical in
/-- The number of cycles with exactly `d` diagonals as a number of pairs: a cycle, and `d` of its
diagonals such that `G` contains them and the edges of the cycle, and none of the other
diagonals. -/
theorem diagonalCycles_eq_card (G : SimpleGraph (Fin n)) : diagonalCycles d G =
    #{p ∈ cyclesWithChords n d | ((p.1.edgeSet.toFinset ∪ p.2 : Finset (Sym2 (Fin n))) :
        Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
      Disjoint ((chords p.1 \ p.2 : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) G.edgeSet} := by
  rw [diagonalCycles, Set.ncard_eq_toFinset_card']
  refine card_bij (fun H _ => ⟨topSubgraph H, (diagonals H).toFinset⟩) ?_ ?_ ?_
  · intro H hH
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hH
    obtain ⟨hc, hd⟩ := hH
    simp only [cyclesWithChords, mem_filter, mem_sigma, mem_univ, true_and, mem_powersetCard]
    refine ⟨⟨hc, fun e he => ?_, ?_⟩, fun e he => ?_, Set.disjoint_left.2 fun e he heG => ?_⟩
    · rw [Set.mem_toFinset, diagonals_eq] at he
      exact he.1
    · rw [← hd, Set.ncard_eq_toFinset_card']
    · simp only [coe_union, Set.coe_toFinset, topSubgraph_edgeSet, Set.mem_union] at he
      exact he.elim (fun h => H.edgeSet_subset h) fun h => h.1
    · simp only [coe_sdiff, Set.coe_toFinset, Set.mem_sdiff, mem_coe, diagonals_eq] at he
      exact he.2 ⟨he.1, heG⟩
  · intro H _ H' _ h
    exact topSubgraph_injective (congrArg Sigma.fst h)
  · rintro ⟨S, D⟩ hp
    simp only [cyclesWithChords, mem_filter, mem_sigma, mem_univ, true_and,
      mem_powersetCard, coe_union, Set.coe_toFinset, Set.union_subset_iff] at hp
    obtain ⟨⟨hc, hD, hDc⟩, ⟨h1, h2⟩, h3⟩ := hp
    obtain ⟨H, rfl⟩ := exists_topSubgraph_eq h1
    have hdiag : diagonals H = D := by
      rw [diagonals_eq]
      ext e
      refine ⟨fun h => ?_, fun h => ⟨hD h, h2 h⟩⟩
      by_contra hne
      exact Set.disjoint_left.1 h3 (mem_coe.2 (mem_sdiff.2 ⟨h.1, hne⟩)) h.2
    refine ⟨H, ?_, ?_⟩
    · simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨hc, by rw [hdiag, Set.ncard_coe_finset, hDc]⟩
    · simp [hdiag]

/-- The number of cycles of order `k` in the complete graph on `n` points. -/
theorem ncard_cycles_top (hk : 3 ≤ k) :
    ({S : (⊤ : SimpleGraph (Fin n)).Subgraph |
      Nonempty (SimpleGraph.cycleGraph k ≃g S.coe)}.ncard : ℝ) =
      1 / 2 * n.choose k * (k - 1).factorial := by
  have h1 : {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
      Nonempty (SimpleGraph.cycleGraph k ≃g S.coe)} =
      {S : (⊤ : SimpleGraph (Fin n)).Subgraph | S.verts.ncard = k ∧
        Nonempty (SimpleGraph.cycleGraph k ≃g S.coe)} := by
    ext S
    exact ⟨fun h => ⟨(ncard_edgeSet_of_cycle hk h).1, h⟩, fun h => h.2⟩
  have h2 := ncard_subgraphs (fun {V} (H : SimpleGraph V) =>
    Nonempty (SimpleGraph.cycleGraph k ≃g H)) (fun φ ⟨ψ⟩ => ⟨ψ.trans φ⟩) n k
  have h3 : 2 ∣ (k - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
  rw [h1, h2, card_cycles hk]
  push_cast [Nat.cast_div h3 (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
  ring

open Classical in
/-- A sum over the cycles with `d` of their diagonals, of numbers that depend only on the order of
the cycle: `n` points contain `binom(n, k) (k-1)! / 2` cycles of order `k`, and each has
`k (k - 3) / 2` diagonals. -/
theorem sum_cyclesWithChords (q : ℕ → ℝ) :
    ∑ p ∈ cyclesWithChords n d, q p.1.verts.ncard =
      ∑ k ∈ Icc 3 n, 1 / 2 * (n.choose k : ℝ) * (k - 1).factorial *
        (k * (k - 3) / 2).choose d * q k := by
  rw [cyclesWithChords, sum_sigma]
  -- the cycles, sorted by their orders
  have h3 : ({S | IsCycleSubgraph S} : Finset (⊤ : SimpleGraph (Fin n)).Subgraph) =
      (Icc 3 n).biUnion fun k => {S | Nonempty (SimpleGraph.cycleGraph k ≃g S.coe)} := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc]
    constructor
    · rintro ⟨k, hk, hS⟩
      refine ⟨k, ⟨hk, ?_⟩, hS⟩
      rw [← (ncard_edgeSet_of_cycle hk hS).1]
      simpa using Set.ncard_le_card S.verts
    · rintro ⟨k, ⟨hk, -⟩, hS⟩
      exact ⟨k, hk, hS⟩
  rw [h3, sum_biUnion]
  · refine sum_congr rfl fun k hk => ?_
    have hk := (mem_Icc.1 hk).1
    refine (sum_congr rfl (g := fun _ => ((k * (k - 3) / 2).choose d : ℝ) * q k)
      fun S hS => ?_).trans ?_
    · have hS := (mem_filter.1 hS).2
      change ∑ _s ∈ powersetCard d (chords S), q S.verts.ncard = _
      rw [sum_const, card_powersetCard, (card_chords hk hS).2,
        (ncard_edgeSet_of_cycle hk hS).1, nsmul_eq_mul]
    · rw [sum_const, nsmul_eq_mul, ← ncard_cycles_top hk,
        Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
      ring
  · intro k hk k' hk' hkk
    rw [Function.onFun, disjoint_left]
    intro S hS hS'
    have hk := (mem_Icc.1 (mem_coe.1 hk)).1
    have hk' := (mem_Icc.1 (mem_coe.1 hk')).1
    exact hkk (((ncard_edgeSet_of_cycle hk (mem_filter.1 hS).2).1).symm.trans
      (ncard_edgeSet_of_cycle hk' (mem_filter.1 hS').2).1)

/-- **(8.3)**, without a condition on `N`. -/
theorem mean_diagonalCycles {n N d : ℕ} (hd : 1 ≤ d) :
    mean n N (fun G => (diagonalCycles d G : ℝ)) =
      ∑ k ∈ Icc 4 n, 1 / 2 * (n.choose k : ℝ) * (k - 1).factorial *
        (k * (k - 3) / 2).choose d * if k + d ≤ N then
          ((n.choose 2 - k.choose 2).choose (N - k - d) : ℝ) / (n.choose 2).choose N else 0 := by
  classical
  let q : ℕ → ℝ := fun k => if k + d ≤ N then
          ((n.choose 2 - k.choose 2).choose (N - k - d) : ℝ) / (n.choose 2).choose N else 0
  have h1 : ∀ p ∈ cyclesWithChords n d, prob n N (fun G =>
      ((p.1.edgeSet.toFinset ∪ p.2 : Finset (Sym2 (Fin n))) :
        Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
      Disjoint ((chords p.1 \ p.2 : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) G.edgeSet) =
      q p.1.verts.ncard := by
    rintro ⟨S, D⟩ hp
    simp only [cyclesWithChords, mem_sigma, mem_filter, mem_univ, true_and,
      mem_powersetCard] at hp
    obtain ⟨⟨k, hk, hS⟩, hD, hDc⟩ := hp
    obtain ⟨hv, he⟩ := ncard_edgeSet_of_cycle hk hS
    obtain ⟨hc, -⟩ := card_chords hk hS
    have hdisj : Disjoint S.edgeSet.toFinset D := disjoint_left.2 fun e he he' =>
      (mem_filter.1 (hD he')).2.2 (Set.mem_toFinset.1 he)
    have hcard : #(S.edgeSet.toFinset ∪ D) = k + d := by
      rw [card_union_of_disjoint hdisj, ← Set.ncard_eq_toFinset_card', he, hDc]
    have hsub : S.edgeSet.toFinset ∪ D ⊆ pairs n := by
      refine union_subset (fun e he => ?_) fun e he => (mem_filter.1 (hD he)).1
      rw [pairs, SimpleGraph.mem_edgeFinset]
      exact S.edgeSet_subset (Set.mem_toFinset.1 he)
    have hsub' : chords S \ D ⊆ pairs n := fun e he => (mem_filter.1 (mem_sdiff.1 he).1).1
    have hdisj' : Disjoint (S.edgeSet.toFinset ∪ D) (chords S \ D) := by
      rw [disjoint_left]
      intro e he he'
      obtain ⟨h2, h3⟩ := mem_sdiff.1 he'
      rcases mem_union.1 he with h | h
      · exact (mem_filter.1 h2).2.2 (Set.mem_toFinset.1 h)
      · exact h3 h
    simp only [q, hv]
    split_ifs with hN
    · rw [prob_edges hsub hsub' hdisj' (by rw [hcard]; exact hN), hcard,
        card_sdiff_of_subset hD, hDc]
      have := card_le_card hD
      congr 3 <;> omega
    · refine le_antisymm ((prob_mono fun G _ h => h.1).trans_eq
        (prob_subset_eq_zero (by rw [hcard]; omega))) (prob_nonneg _)
  have h2 := mean_card (n := n) (N := N) (cyclesWithChords n d) fun p G =>
      ((p.1.edgeSet.toFinset ∪ p.2 : Finset (Sym2 (Fin n))) :
        Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
      Disjoint ((chords p.1 \ p.2 : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) G.edgeSet
  refine Eq.trans (mean_congr fun G _ => ?_) (h2.trans ?_)
  · rw [diagonalCycles_eq_card]; congr!
  rw [sum_congr rfl h1, sum_cyclesWithChords]
  rcases Nat.lt_or_ge n 3 with hn | hn
  · rw [Icc_eq_empty (by omega), Icc_eq_empty (by omega)]
  · rw [← Finset.sum_Ioc_add_eq_sum_Icc hn]
    have h5 : (3 * (3 - 3) / 2).choose d = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h5]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    rfl

/-- The copy of a cycle of order `k` that an injective homomorphism makes in `G`, as a subgraph. -/
theorem exists_cycle_subgraph {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (g : SimpleGraph.cycleGraph k →g G) (hg : Function.Injective g) :
    ∃ H : G.Subgraph, Nonempty (SimpleGraph.cycleGraph k ≃g H.coe) ∧ H.verts = Set.range g ∧
      ∀ a b, H.Adj (g a) (g b) ↔ (SimpleGraph.cycleGraph k).Adj a b := by
  let f : SimpleGraph.Copy (SimpleGraph.cycleGraph k) G := ⟨g, hg⟩
  refine ⟨f.toSubgraph, ⟨f.isoToSubgraph⟩, ?_, fun a b => ?_⟩
  · simp [SimpleGraph.Copy.toSubgraph, f]
  · simp only [SimpleGraph.Copy.toSubgraph, SimpleGraph.Subgraph.map_adj, Relation.Map]
    constructor
    · rintro ⟨a', b', h, h1, h2⟩
      rw [← hg h1, ← hg h2]; exact h
    · intro h
      exact ⟨a, b, h, rfl, rfl⟩

/-- A cycle whose diagonals in `G` are exactly the pairs `(i j, i (d + j))` is a cycle with exactly
`d` diagonals. -/
theorem diagonalCycles_pos_of_crossing {n d : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ}
    (g : SimpleGraph.cycleGraph k →g G) (i : Fin (2 * d) → Fin k) (hk : 3 ≤ k)
    (hg : Function.Injective g) (hi : StrictMono i)
    (h1 : ∀ j : Fin d, ¬ (SimpleGraph.cycleGraph k).Adj (i ⟨j, by omega⟩) (i ⟨d + j, by omega⟩))
    (h2 : ∀ a b : Fin k, a < b →
      (G.Adj (g a) (g b) ↔ (SimpleGraph.cycleGraph k).Adj a b ∨
        ∃ j : Fin d, a = i ⟨j, by omega⟩ ∧ b = i ⟨d + j, by omega⟩)) :
    0 < diagonalCycles d G := by
  obtain ⟨H, hH, hv, hadj⟩ := exists_cycle_subgraph g hg
  rw [diagonalCycles, Set.ncard_pos (Set.toFinite _)]
  refine ⟨H, ⟨k, hk, hH⟩, ?_⟩
  let e : Fin d → Sym2 (Fin n) := fun j => s(g (i ⟨j, by omega⟩), g (i ⟨d + j, by omega⟩))
  have hlt : ∀ j : Fin d, i ⟨j, by omega⟩ < i ⟨d + j, by omega⟩ := fun j => hi (by
    rw [Fin.lt_def]; simp only; omega)
  have he : Function.Injective e := by
    intro j j' hjj
    rcases Sym2.eq_iff.1 hjj with ⟨h, -⟩ | ⟨h, h'⟩
    · have := hi.injective (hg h)
      simp only [Fin.mk.injEq] at this
      exact Fin.ext this
    · have := hi.injective (hg h)
      simp only [Fin.mk.injEq] at this
      omega
  have key : diagonals H = Set.range e := by
    ext p
    induction p with
    | _ u v =>
      simp only [diagonals, Set.mem_ofPred_eq, Set.mem_range, Sym2.mem_iff, hv,
        SimpleGraph.mem_edgeSet, SimpleGraph.Subgraph.mem_edgeSet]
      constructor
      · rintro ⟨huv, hr, hn⟩
        obtain ⟨a, rfl⟩ := hr u (Or.inl rfl)
        obtain ⟨b, rfl⟩ := hr v (Or.inr rfl)
        rw [hadj] at hn
        rcases lt_trichotomy a b with hab | rfl | hab
        · obtain ⟨j, rfl, rfl⟩ := ((h2 a b hab).1 huv).resolve_left hn
          exact ⟨j, rfl⟩
        · exact absurd huv (G.irrefl)
        · obtain ⟨j, rfl, rfl⟩ := ((h2 b a hab).1 huv.symm).resolve_left fun h => hn h.symm
          exact ⟨j, Sym2.eq_swap⟩
      · rintro ⟨j, hj⟩
        have hG : G.Adj (g (i ⟨j, by omega⟩)) (g (i ⟨d + j, by omega⟩)) :=
          (h2 _ _ (hlt j)).2 (Or.inr ⟨j, rfl, rfl⟩)
        rcases Sym2.eq_iff.1 hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨hG, by rintro w (rfl | rfl) <;> exact ⟨_, rfl⟩, ?_⟩
          rw [hadj]; exact h1 j
        · refine ⟨hG.symm, by rintro w (rfl | rfl) <;> exact ⟨_, rfl⟩, ?_⟩
          rw [hadj]; exact fun h => h1 j h.symm
  rw [key, ← Set.image_univ, Set.ncard_image_of_injective _ he, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A graph that contains a cycle with a diagonal contains a graph with more edges than points. -/
theorem exists_excess_of_diagonalCycles {n : ℕ} {d : ℕ} (hd : 1 ≤ d) {G : SimpleGraph (Fin n)}
    (h : 0 < diagonalCycles d G) : ∃ H : G.Subgraph, H.verts.ncard < H.edgeSet.ncard := by
  rw [diagonalCycles, Set.ncard_pos (Set.toFinite _)] at h
  obtain ⟨H, ⟨k, hk, hH⟩, hdH⟩ := h
  obtain ⟨hv, he⟩ := ncard_edgeSet_of_cycle hk hH
  obtain ⟨e, he1, he2, he3⟩ : (diagonals H).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]; omega
  induction e with
  | _ u v =>
    have huv : G.Adj u v := he1
    refine ⟨H ⊔ G.subgraphOfAdj huv, ?_⟩
    have h1 : (H ⊔ G.subgraphOfAdj huv).verts = H.verts := by
      rw [SimpleGraph.Subgraph.verts_sup, SimpleGraph.subgraphOfAdj_verts, Set.union_eq_left]
      rintro w (rfl | rfl)
      · exact he2 _ (by simp)
      · exact he2 _ (by simp)
    have h2 : (H ⊔ G.subgraphOfAdj huv).edgeSet = insert s(u, v) H.edgeSet := by
      rw [SimpleGraph.Subgraph.edgeSet_sup, SimpleGraph.edgeSet_subgraphOfAdj, Set.union_comm,
        Set.singleton_union]
    rw [h1, h2, Set.ncard_insert_of_notMem he3 (Set.toFinite _)]
    omega

/-! ### The shortest cycle -/

section shortest

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Consecutive points of a cycle are joined by an edge. -/
theorem cycleGraph_adj_of_succ {x y : Fin k} (h : x.val = y.val + 1) :
    (SimpleGraph.cycleGraph k).Adj x y := by
  rw [SimpleGraph.cycleGraph_adj']
  refine Or.inl ?_
  rw [Fin.sub_val_of_le (Fin.le_def.2 (by omega))]
  omega

/-- The first and the last point of a cycle are joined by an edge. -/
theorem cycleGraph_adj_of_last {x y : Fin k} (hk : 2 ≤ k) (hx : x.val = 0) (hy : y.val + 1 = k) :
    (SimpleGraph.cycleGraph k).Adj x y := by
  rw [SimpleGraph.cycleGraph_adj']
  refine Or.inl ?_
  rw [Fin.coe_sub_iff_lt.2 (Fin.lt_def.2 (by omega))]
  omega

/-- A diagonal and one of the two arcs that it cuts off form a shorter cycle. -/
theorem isContained_of_diagonal (g : SimpleGraph.cycleGraph k →g G) (hg : Function.Injective g)
    {a b : Fin k} (hab : a.val + 2 ≤ b.val) (h : G.Adj (g a) (g b)) :
    (SimpleGraph.cycleGraph (b.val - a.val + 1)).IsContained G := by
  let f : Fin (b.val - a.val + 1) → V := fun i => g ⟨a.val + i.val, by omega⟩
  have key : ∀ u v : Fin (b.val - a.val + 1), (u - v).val = 1 → G.Adj (f u) (f v) := by
    intro u v huv
    rcases Nat.lt_or_ge u.val v.val with hlt | hle
    · rw [Fin.coe_sub_iff_lt.2 (Fin.lt_def.2 hlt)] at huv
      have h1 : (⟨a.val + u.val, by omega⟩ : Fin k) = a := Fin.ext (by simp only; omega)
      have h2 : (⟨a.val + v.val, by omega⟩ : Fin k) = b := Fin.ext (by simp only; omega)
      simp only [f, h1, h2]
      exact h
    · rw [Fin.sub_val_of_le (Fin.le_def.2 hle)] at huv
      exact g.map_rel (cycleGraph_adj_of_succ (by simp only; omega))
  refine ⟨⟨⟨f, fun {u v} huv => ?_⟩, fun u v huv => ?_⟩⟩
  · rcases SimpleGraph.cycleGraph_adj'.1 huv with h | h
    · exact key u v h
    · exact (key v u h).symm
  · have := congrArg Fin.val (hg huv)
    simp only at this
    exact Fin.ext (by omega)

/-- A graph that contains a cycle contains one without diagonals: a cycle of the least order. -/
theorem diagonalCycles_zero_pos {n : ℕ} {G : SimpleGraph (Fin n)} (h : ¬ G.IsAcyclic) :
    0 < diagonalCycles 0 G := by
  classical
  have h1 : ∃ k, 3 ≤ k ∧ (SimpleGraph.cycleGraph k).IsContained G := by
    simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at h
    obtain ⟨v, p, hp⟩ := h
    exact ⟨p.length, hp.three_le_length,
      (SimpleGraph.cycleGraph_isContained_iff hp.three_le_length).2 ⟨v, p, hp, rfl⟩⟩
  obtain ⟨hk, ⟨f⟩⟩ := Nat.find_spec h1
  set k := Nat.find h1 with hkdef
  have hmin : ∀ m, 3 ≤ m → m < k → ¬ (SimpleGraph.cycleGraph m).IsContained G :=
    fun m hm hmk hc => Nat.find_min h1 hmk ⟨hm, hc⟩
  obtain ⟨H, hH, hv, hadj⟩ := exists_cycle_subgraph f.toHom f.injective
  rw [diagonalCycles, Set.ncard_pos (Set.toFinite _)]
  refine ⟨H, ⟨k, hk, hH⟩, ?_⟩
  rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  -- a diagonal between two points of the cycle
  have key : ∀ a b : Fin k, a.val < b.val → G.Adj (f.toHom a) (f.toHom b) →
      ¬ H.Adj (f.toHom a) (f.toHom b) → False := by
    intro a b hab hG hH
    rw [hadj] at hH
    have h2 : a.val + 2 ≤ b.val := by
      by_contra h2
      exact hH (cycleGraph_adj_of_succ (x := b) (y := a) (by omega)).symm
    have h3 : b.val - a.val + 1 < k := by
      by_contra h3
      exact hH (cycleGraph_adj_of_last (by omega) (by omega) (by omega))
    exact hmin _ (by omega) h3 (isContained_of_diagonal f.toHom f.injective h2 hG)
  rintro e ⟨h2, h3, h4⟩
  induction e with
  | _ u v =>
    obtain ⟨a, rfl⟩ := hv ▸ h3 u (by simp)
    obtain ⟨b, rfl⟩ := hv ▸ h3 v (by simp)
    have h2 : G.Adj (f.toHom a) (f.toHom b) := h2
    have h4 : ¬ H.Adj (f.toHom a) (f.toHom b) := h4
    rcases Nat.lt_trichotomy a.val b.val with hab | hab | hab
    · exact key a b hab h2 h4
    · exact h2.ne (congrArg _ (Fin.ext hab))
    · exact key b a hab h2.symm fun h => h4 h.symm

end shortest

end Erdos1960.Diagonal
