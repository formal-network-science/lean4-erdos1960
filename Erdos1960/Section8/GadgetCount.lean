module

public import Erdos1960.Section8.GadgetTrees
public import Mathlib.Data.Set.Card.Arithmetic

/-! # Section 8: the number of trees with an edge between two branching points

A lower bound for the number of the labelled trees which consist of an edge and of four branches,
two of them at each of its endpoints: the formula of Cayley gives the number of the tuples of trees
without common points, and each tree of this kind comes from a bounded number of tuples. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {k : ℕ}

/-- The graph on `k` points whose components are the trees `S i`. -/
private def unionGraph (S : Fin 6 → (⊤ : SimpleGraph (Fin k)).Subgraph) :
    SimpleGraph (Fin k) where
  Adj u v := ∃ i, (S i).Adj u v
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => h.ne rfl⟩

/-- The trees `S i` with the edges between the points `x i` and `x j` of the pairs of parts that
are joined. -/
private def joinedGraph (S : Fin 6 → (⊤ : SimpleGraph (Fin k)).Subgraph) (x : Fin 6 → Fin k) :
    SimpleGraph (Fin k) where
  Adj u v := (∃ i, (S i).Adj u v) ∨ (u ≠ v ∧ ∃ i j, PartsJoined i j ∧ u = x i ∧ v = x j)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨i, h⟩ | ⟨h, i, j, hij, h1, h2⟩
    · exact Or.inl ⟨i, h.symm⟩
    · exact Or.inr ⟨h.symm, j, i, hij.symm, h2, h1⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨i, h⟩ | ⟨h, -⟩
    · exact h.ne rfl
    · exact h rfl⟩

/-- The trees `S i` of the orders `κ i`, without common points, contain all the `k` points, and
`x i` is a point of `S i`. -/
private structure IsTuple (κ : Fin 6 → ℕ) (S : Fin 6 → (⊤ : SimpleGraph (Fin k)).Subgraph)
    (x : Fin 6 → Fin k) : Prop where
  mem : ∀ i, S i ∈ trees (κ i) k
  disjoint : Pairwise fun i j => Disjoint (S i).verts (S j).verts
  point : ∀ i, x i ∈ (S i).verts
  sum : ∑ i, κ i = k

private theorem IsTuple.exists_part {κ : Fin 6 → ℕ}
    {S : Fin 6 → (⊤ : SimpleGraph (Fin k)).Subgraph} {x : Fin 6 → Fin k} (h : IsTuple κ S x) :
    ∃ c : Fin k → Fin 6, ∀ v i, c v = i ↔ v ∈ (S i).verts := by
  classical
  have h1 : (univ : Finset (Fin 6)).biUnion (fun i => (S i).verts.toFinset) = univ := by
    refine (card_eq_iff_eq_univ _).1 ?_
    rw [card_biUnion fun i _ j _ hij => Set.disjoint_toFinset.2 (h.disjoint hij), Fintype.card_fin]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h.sum
    rw [← Set.ncard_eq_toFinset_card', (h.mem i).2]
  have h2 : ∀ v, ∃ i, v ∈ (S i).verts := fun v => by
    have := h1 ▸ mem_univ v
    simpa using this
  choose c hc using h2
  refine ⟨c, fun v i => ⟨fun h => h ▸ hc v, fun hv => ?_⟩⟩
  by_contra hne
  exact Set.disjoint_left.1 (h.disjoint hne) (hc v) hv

private theorem IsTuple.isGadget {κ : Fin 6 → ℕ}
    {S : Fin 6 → (⊤ : SimpleGraph (Fin k)).Subgraph} {x : Fin 6 → Fin k} (h : IsTuple κ S x) {b : ℕ}
    (hκ : ∀ i, i ≠ 4 → i ≠ 5 → b ≤ κ i ∧ 4 * κ i ≤ 5 * b) (h4 : κ 4 = 1) (h5 : κ 5 = 1) :
    IsGadget b (joinedGraph S x) ∧
      ∃ c, (∀ v i, c v = i ↔ v ∈ (S i).verts) ∧
        IsGadgetWith b (joinedGraph S x) (unionGraph S) c x := by
  classical
  obtain ⟨c, hc⟩ := h.exists_part
  have hcx : ∀ i, c (x i) = i := fun i => (hc _ _).2 (h.point i)
  have hcard : ∀ i, {v | c v = i}.ncard = κ i := fun i => by
    rw [← (h.mem i).2]
    congr 1
    ext v
    exact hc v i
  have hreach : ∀ v, (unionGraph S).Reachable (x (c v)) v := by
    intro v
    let φ : (S (c v)).coe →g unionGraph S := ⟨Subtype.val, fun {a b} hab => ⟨c v, hab⟩⟩
    exact ((h.mem (c v)).1.connected.preconnected ⟨x (c v), h.point _⟩
      ⟨v, (hc _ _).1 rfl⟩).map φ
  have hjoin : ∀ {i j}, PartsJoined i j → x i ≠ x j := fun {i j} hij he =>
    hij.ne (by rw [← hcx i, he, hcx])
  have hG : IsGadgetWith b (joinedGraph S x) (unionGraph S) c x := by
    refine ⟨hcx, ?_, hreach, fun u v => ?_, ?_, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
    · rintro u v ⟨i, hi⟩
      rw [(hc u i).2 ((S i).edge_vert hi), (hc v i).2 ((S i).edge_vert hi.symm)]
    · refine or_congr Iff.rfl ⟨fun h => h.2, ?_⟩
      rintro ⟨i, j, hij, rfl, rfl⟩
      exact ⟨hjoin hij, i, j, hij, rfl, rfl⟩
    · intro v hv
      have h1 : {w | c w = c v}.ncard = 1 := by
        rw [hcard]
        rcases hv with hv | hv <;> rw [hv] <;> assumption
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.1 h1
      have h2 : v ∈ ({w | c w = c v} : Set (Fin k)) := rfl
      have h3 : x (c v) ∈ ({w | c w = c v} : Set (Fin k)) := hcx _
      rw [hw] at h2 h3
      exact h2.trans h3.symm
    · rw [hcard]; exact (hκ i h1 h2).1
    · rw [hcard]; exact (hκ i h1 h2).2
  refine ⟨⟨?_, _, _, _, hG⟩, c, hc, hG⟩
  -- the graph is connected, and it has at most `k - 1` edges
  have hconn : (joinedGraph S x).Connected := by
    have hF : unionGraph S ≤ joinedGraph S x := fun _ _ h => Or.inl h
    have h1 : ∀ {i j}, PartsJoined i j → (joinedGraph S x).Reachable (x i) (x j) := fun {i j} hij =>
      SimpleGraph.Adj.reachable (Or.inr ⟨hjoin hij, i, j, hij, rfl, rfl⟩)
    have h2 : ∀ i, (joinedGraph S x).Reachable (x 4) (x i) := by
      have h45 := h1 (i := 4) (j := 5) (by decide)
      intro i
      fin_cases i
      · exact h1 (by decide)
      · exact h1 (by decide)
      · exact h45.trans (h1 (by decide))
      · exact h45.trans (h1 (by decide))
      · rfl
      · exact h45
    have h3 : ∀ v, (joinedGraph S x).Reachable (x 4) v := fun v =>
      (h2 (c v)).trans ((hreach v).mono hF)
    exact { preconnected := fun u v => (h3 u).symm.trans (h3 v), nonempty := ⟨x 4⟩ }
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩
  have h6 : (joinedGraph S x).edgeSet ⊆ (⋃ i, (S i).edgeSet) ∪
      ({s(4, 5), s(4, 0), s(4, 1), s(5, 2), s(5, 3)} : Finset (Sym2 (Fin 6))).image
        (Sym2.map x) := by
    intro e
    induction e with
    | _ u v =>
      rintro (⟨i, hi⟩ | ⟨-, i, j, hij, rfl, rfl⟩)
      · exact Or.inl (Set.mem_iUnion.2 ⟨i, hi⟩)
      · exact Or.inr (mem_coe.2 (mem_image.2 ⟨s(i, j), hij, rfl⟩))
  have h7 : ∀ i, (S i).edgeSet.ncard + 1 = κ i := fun i => by
    have h1 := (SimpleGraph.isTree_iff_connected_and_card.1 (h.mem i).1).2
    rw [Nat.card_coe_set_eq, ncard_edgeSet_coe, Nat.card_coe_set_eq, (h.mem i).2] at h1
    exact h1
  have h7' : (⋃ i, (S i).edgeSet).ncard ≤ ∑ i, (S i).edgeSet.ncard := by
    simpa using set_ncard_biUnion_le univ fun i => (S i).edgeSet
  have h8 := (Set.ncard_le_ncard h6 (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
    (add_le_add h7' (le_of_eq (Set.ncard_coe_finset _))))
  have h9 := card_image_le (f := Sym2.map x)
    (s := ({s(4, 5), s(4, 0), s(4, 1), s(5, 2), s(5, 3)} : Finset (Sym2 (Fin 6))))
  have h10 : #({s(4, 5), s(4, 0), s(4, 1), s(5, 2), s(5, 3)} : Finset (Sym2 (Fin 6))) = 5 := by
    decide
  have h11 : ∑ i, (S i).edgeSet.ncard + 6 = k := by
    refine Eq.trans ?_ ((sum_congr rfl fun i _ => h7 i).trans h.sum)
    rw [sum_add_distrib]
    simp
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- The orders of the parts of the trees: `b` to `5b/4` for the branches. -/
def gadgetOrders (b : ℕ) : Finset (Fin 6 → ℕ) :=
  Fintype.piFinset fun i => if i = 4 ∨ i = 5 then {1} else Icc b (5 * b / 4)

theorem mem_gadgetOrders {b : ℕ} {κ : Fin 6 → ℕ} : κ ∈ gadgetOrders b ↔
    (∀ i, i ≠ 4 → i ≠ 5 → b ≤ κ i ∧ 4 * κ i ≤ 5 * b) ∧ κ 4 = 1 ∧ κ 5 = 1 := by
  rw [gadgetOrders, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun i h4 h5 => ?_, by simpa using h 4, by simpa using h 5⟩
    have := h i
    rw [ite_eq_right (by tauto), mem_Icc] at this
    omega
  · rintro ⟨h, h4, h5⟩ i
    split_ifs with hi
    · rcases hi with rfl | rfl <;> simpa
    · push Not at hi
      have := h i hi.1 hi.2
      rw [mem_Icc]
      omega

/-- There are at least `(b / 4)^4` choices of the orders. -/
theorem le_card_gadgetOrders (b : ℕ) : ((b : ℝ) / 4) ^ 4 ≤ #(gadgetOrders b) := by
  rw [gadgetOrders, Fintype.card_piFinset, Fin.prod_univ_six]
  have h : (b : ℝ) / 4 ≤ ((5 * b / 4 + 1 - b : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    have : b ≤ (5 * b / 4 + 1 - b) * 4 := by omega
    exact_mod_cast this
  have h0 : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 →
      (b : ℝ) / 4 ≤ #(if i = 4 ∨ i = 5 then {1} else Icc b (5 * b / 4)) := by
    intro i hi
    rw [ite_eq_right (by revert i; decide), Nat.card_Icc]
    exact h
  have h1 : ∀ i : Fin 6, i = 4 ∨ i = 5 →
      #(if i = 4 ∨ i = 5 then {1} else Icc b (5 * b / 4)) = 1 := by
    intro i hi
    rw [ite_eq_left hi, card_singleton]
  rw [h1 4 (by decide), h1 5 (by decide), mul_one, mul_one]
  push_cast
  have hb : (0 : ℝ) ≤ (b : ℝ) / 4 := by positivity
  calc ((b : ℝ) / 4) ^ 4 = b / 4 * (b / 4) * (b / 4) * (b / 4) := by ring
    _ ≤ _ := by
        gcongr
        · exact h0 0 (by decide)
        · exact h0 1 (by decide)
        · exact h0 2 (by decide)
        · exact h0 3 (by decide)

/-- **The number of trees with an edge between two branching points.** Each tree on `k` labelled
points with four branches at the endpoints of an edge comes from at most `6^6` tuples of trees with
a point in each of them. -/
theorem sum_gadgetOrders_le (b : ℕ) (hb : 1 ≤ b) (k : ℕ) :
    ∑ κ ∈ gadgetOrders b with ∑ i, κ i = k,
      (k.factorial : ℝ) * ∏ i, (κ i : ℝ) * ((κ i : ℝ) ^ (κ i - 2) / (κ i).factorial) ≤
        6 ^ 6 * {H : SimpleGraph (Fin k) | IsGadget b H}.ncard := by
  classical
  let 𝒯 : (Fin 6 → ℕ) → Finset (Fin 6 → (⊤ : SimpleGraph (Fin k)).Subgraph) := fun κ =>
    Set.toFinset {S | (∀ i, S i ∈ trees (κ i) k) ∧
      Pairwise fun i j => Disjoint (S i).verts (S j).verts}
  let 𝒳 : Finset (Σ _ : (Σ _ : Fin 6 → ℕ, Fin 6 → (⊤ : SimpleGraph (Fin k)).Subgraph),
      Fin 6 → Fin k) :=
    ({κ ∈ gadgetOrders b | ∑ i, κ i = k}.sigma 𝒯).sigma fun p =>
      Fintype.piFinset fun i => (p.2 i).verts.toFinset
  have h𝒳 : ∀ p ∈ 𝒳, p.1.1 ∈ gadgetOrders b ∧ IsTuple p.1.1 p.1.2 p.2 := by
    rintro ⟨⟨κ, S⟩, x⟩ hp
    simp only [𝒳, 𝒯, mem_sigma, mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq,
      Fintype.mem_piFinset] at hp
    exact ⟨hp.1.1.1, hp.1.2.1, hp.1.2.2, hp.2, hp.1.1.2⟩
  have hcard : (#𝒳 : ℝ) = ∑ κ ∈ gadgetOrders b with ∑ i, κ i = k,
      (k.factorial : ℝ) * ∏ i, (κ i : ℝ) * ((κ i : ℝ) ^ (κ i - 2) / (κ i).factorial) := by
    rw [card_sigma, sum_sigma]
    push_cast
    refine sum_congr rfl fun κ hκ => ?_
    obtain ⟨hκ, hs⟩ := mem_filter.1 hκ
    obtain ⟨h1, h4, h5⟩ := mem_gadgetOrders.1 hκ
    have hκ1 : ∀ i, 1 ≤ κ i := fun i => by
      by_cases hi : i = 4 ∨ i = 5
      · rcases hi with rfl | rfl <;> omega
      · push Not at hi; exact hb.trans (h1 i hi.1 hi.2).1
    have h2 : ∀ S ∈ 𝒯 κ, (#(Fintype.piFinset fun i => (S i).verts.toFinset) : ℝ) =
        ∏ i, (κ i : ℝ) := fun S hS => by
      have hS := (Set.mem_toFinset.1 hS).1
      rw [Fintype.card_piFinset]
      push_cast
      exact prod_congr rfl fun i _ => by rw [← Set.ncard_eq_toFinset_card', (hS i).2]
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card',
      card_treeTuples κ hκ1, hs, Nat.descFactorial_self, prod_mul_distrib]
    ring
  rw [← hcard]
  let f : (Σ _ : (Σ _ : Fin 6 → ℕ, Fin 6 → (⊤ : SimpleGraph (Fin k)).Subgraph),
      Fin 6 → Fin k) → SimpleGraph (Fin k) := fun p => joinedGraph p.1.2 p.2
  have hf : ∀ p ∈ 𝒳, f p ∈ {H : SimpleGraph (Fin k) | IsGadget b H}.toFinset := by
    intro p hp
    obtain ⟨hκ, hp⟩ := h𝒳 p hp
    obtain ⟨h1, h4, h5⟩ := mem_gadgetOrders.1 hκ
    exact Set.mem_toFinset.2 (hp.isGadget h1 h4 h5).1
  rw [Set.ncard_eq_toFinset_card', mul_comm]
  have hcount : #𝒳 ≤ 6 ^ 6 * #{H : SimpleGraph (Fin k) | IsGadget b H}.toFinset := by
    refine card_le_mul_card_image_of_maps_to hf _ fun T hT => ?_
    rcases Finset.eq_empty_or_nonempty {p ∈ 𝒳 | f p = T} with h0 | ⟨p₀, hp₀⟩
    · rw [h0]; simp
    obtain ⟨hp₀, hT₀⟩ := mem_filter.1 hp₀
    obtain ⟨hκ₀, hp₀⟩ := h𝒳 p₀ hp₀
    obtain ⟨h1, h4, h5⟩ := mem_gadgetOrders.1 hκ₀
    obtain ⟨-, c₀, -, hG₀⟩ := hp₀.isGadget h1 h4 h5
    have hc : #(Fintype.piFinset fun _ : Fin 6 => univ.image p₀.2) ≤ 6 ^ 6 := by
      rw [Fintype.card_piFinset]
      refine (prod_le_prod fun i _ => card_image_le).trans (le_of_eq ?_)
      simp
    refine le_trans (card_le_card_of_injOn (fun p => p.2) ?_ ?_) hc
    · intro p hp
      obtain ⟨hp, hTp⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨hκ, hp⟩ := h𝒳 p hp
      obtain ⟨h1, h4, h5⟩ := mem_gadgetOrders.1 hκ
      obtain ⟨-, c, -, hG⟩ := hp.isGadget h1 h4 h5
      refine mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
      have hG' : IsGadgetWith b (joinedGraph p₀.1.2 p₀.2) (unionGraph p.1.2) c p.2 := by
        have : joinedGraph p₀.1.2 p₀.2 = joinedGraph p.1.2 p.2 := hT₀.trans hTp.symm
        rwa [this]
      obtain ⟨j, hj⟩ := hG₀.point_mem hb hG' i
      exact mem_image.2 ⟨j, mem_univ _, hj.symm⟩
    · rintro ⟨⟨κ, S⟩, x⟩ hp ⟨⟨κ', S'⟩, x'⟩ hp' (rfl : x = x')
      obtain ⟨hp, hTp⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨hp', hTp'⟩ := mem_filter.1 (mem_coe.1 hp')
      obtain ⟨hκ, hp⟩ := h𝒳 _ hp
      obtain ⟨hκ', hp'⟩ := h𝒳 _ hp'
      obtain ⟨h1, h4, h5⟩ := mem_gadgetOrders.1 hκ
      obtain ⟨h1', h4', h5'⟩ := mem_gadgetOrders.1 hκ'
      obtain ⟨-, c, hc, hG⟩ := hp.isGadget h1 h4 h5
      obtain ⟨-, c', hc', hG'⟩ := hp'.isGadget h1' h4' h5'
      have hT' : joinedGraph S x = joinedGraph S' x := hTp.trans hTp'.symm
      simp only at hc hc' hG hG'
      rw [← hT'] at hG'
      obtain ⟨hF, hcc⟩ := hG.eq_of_point_eq hG'
      have hS : S = S' := by
        funext i
        have hv : (S i).verts = (S' i).verts := by
          ext v; rw [← hc, ← hc', hcc]
        have key : ∀ {S S' : Fin 6 → (⊤ : SimpleGraph (Fin k)).Subgraph},
            (Pairwise fun i j => Disjoint (S' i).verts (S' j).verts) →
            unionGraph S = unionGraph S' → (S i).verts = (S' i).verts →
            ∀ u v, (S i).Adj u v → (S' i).Adj u v := by
          intro S S' hd hF hv u v huv
          have h2 : (unionGraph S').Adj u v := hF ▸ ⟨i, huv⟩
          obtain ⟨j, hj⟩ := h2
          have h3 : u ∈ (S' i).verts := hv ▸ (S i).edge_vert huv
          obtain rfl : i = j := by
            by_contra hne
            exact Set.disjoint_left.1 (hd hne) h3 ((S' j).edge_vert hj)
          exact hj
        refine SimpleGraph.Subgraph.ext hv ?_
        funext u v
        exact propext ⟨key hp'.disjoint hF hv u v, key hp.disjoint hF.symm hv.symm u v⟩
      subst hS
      have hκκ : κ = κ' := funext fun i => (hp.mem i).2.symm.trans (hp'.mem i).2
      subst hκκ
      rfl
  calc (#𝒳 : ℝ) ≤ ((6 ^ 6 * #{H : SimpleGraph (Fin k) | IsGadget b H}.toFinset : ℕ) : ℝ) := by
        exact_mod_cast hcount
    _ = _ := by push_cast; ring

end Erdos1960
