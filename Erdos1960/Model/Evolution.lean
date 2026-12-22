module

public import Erdos1960.Model.Prob
public import Mathlib.Data.Fintype.Perm

/-! # The evolution of a random graph

The paper's second description of `Γ_{n,N}`: the edges are chosen one after another, each among the
pairs that are not yet edges, all of them equally probable. The process is the uniform law on the
orders in which the `binom(n, 2)` pairs can be chosen; its graph after `N` steps is `Γ_{n,N}`. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N : ℕ}

/-! ### The pairs that are not yet edges -/

open Classical in
/-- The pairs that are not yet edges of `G`. -/
noncomputable def newPairs (G : SimpleGraph (Fin n)) : Finset (Sym2 (Fin n)) :=
  {e ∈ pairs n | e ∉ G.edgeSet}

theorem card_newPairs {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N) :
    #(newPairs G) = n.choose 2 - N := by
  classical
  have h : newPairs G = pairs n \ G.edgeFinset := by
    ext e; simp [newPairs]
  have hsub : G.edgeFinset ⊆ pairs n := fun e he =>
    edgeSet_subset_pairs G (SimpleGraph.mem_edgeFinset.1 he)
  rw [h, card_sdiff_of_subset hsub, card_pairs, ← mem_graphs.1 hG, ← SimpleGraph.coe_edgeFinset,
    Set.ncard_coe_finset]

theorem mem_newPairs_iff {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ newPairs G ↔ e ∈ pairs n ∧ e ∉ G.edgeSet := by
  classical
  simp [newPairs]

/-! ### Orders with given beginnings -/

theorem card_fin_eq_card_pairs (n : ℕ) : Fintype.card (Fin (n.choose 2)) = #(pairs n) := by
  rw [Fintype.card_fin, card_pairs]

instance Order.instNonempty (n : ℕ) : Nonempty (Order n) :=
  ⟨Fintype.equivOfCardEq (by rw [card_fin_eq_card_pairs, Fintype.card_coe])⟩

/-- The pairs that are chosen in the steps from `a + 1` to `b`. -/
noncomputable def Order.between (σ : Order n) (a b : ℕ) : Finset (Sym2 (Fin n)) := by
  classical
  exact ({i : Fin (n.choose 2) | a ≤ i.val ∧ i.val < b} : Finset _).image fun i => (σ i).1

theorem Order.mem_between {σ : Order n} {a b : ℕ} {e : Sym2 (Fin n)} :
    e ∈ σ.between a b ↔ ∃ i : Fin (n.choose 2), (a ≤ i.val ∧ i.val < b) ∧ (σ i).1 = e := by
  classical
  simp [Order.between]

theorem Order.edgeSet_graph (σ : Order n) (N : ℕ) :
    (σ.graph N).edgeSet = (σ.between 0 N : Set (Sym2 (Fin n))) := by
  ext e
  simp only [Order.graph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
    Sym2.mem_diagSet, mem_coe, Order.mem_between, Nat.zero_le, true_and]
  refine and_iff_left_of_imp ?_
  rintro ⟨i, -, rfl⟩
  exact mem_pairs.1 (σ i).2

theorem Order.card_between (σ : Order n) {a b : ℕ} (hb : b ≤ n.choose 2) :
    #(σ.between a b) = b - a := by
  classical
  have h : ({i : Fin (n.choose 2) | a ≤ i.val ∧ i.val < b} : Finset _).map Fin.valEmbedding =
      Ico a b := by
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    exact ⟨by rintro ⟨j, h, rfl⟩; exact h, fun h => ⟨⟨i, h.2.trans_le hb⟩, h, rfl⟩⟩
  rw [Order.between, card_image_of_injective _ fun i j h => σ.injective (Subtype.ext h),
    ← card_map Fin.valEmbedding, h, Nat.card_Ico]

theorem Order.disjoint_between (σ : Order n) {a b c d : ℕ} (h : b ≤ c) :
    Disjoint (σ.between a b) (σ.between c d) := by
  rw [disjoint_left]
  intro e he he'
  obtain ⟨i, hi, rfl⟩ := Order.mem_between.1 he
  obtain ⟨j, hj, hij⟩ := Order.mem_between.1 he'
  have := σ.injective (Subtype.ext hij)
  subst this
  omega

theorem Order.between_subset_pairs (σ : Order n) (a b : ℕ) : σ.between a b ⊆ pairs n := by
  intro e he
  obtain ⟨i, -, rfl⟩ := Order.mem_between.1 he
  exact (σ i).2

/-- The number of edges after `N` steps is `N`. -/
theorem Order.graph_mem_graphs (σ : Order n) (h : N ≤ n.choose 2) : σ.graph N ∈ graphs n N := by
  rw [mem_graphs, Order.edgeSet_graph, Set.ncard_coe_finset, Order.card_between σ h, Nat.sub_zero]

/-- The graph after `b` steps is the graph after `a` steps with the edges of the steps between. -/
theorem Order.graph_eq_sup (σ : Order n) {a b : ℕ} (h : a ≤ b) :
    σ.graph b = σ.graph a ⊔ SimpleGraph.fromEdgeSet (σ.between a b : Set (Sym2 (Fin n))) := by
  rw [← SimpleGraph.edgeSet_inj, SimpleGraph.edgeSet_sup, Order.edgeSet_graph, Order.edgeSet_graph,
    SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [mem_coe, Order.mem_between, Set.mem_union, Set.mem_sdiff, Sym2.mem_diagSet]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hia : i.val < a
    · exact Or.inl ⟨i, ⟨Nat.zero_le _, hia⟩, rfl⟩
    · exact Or.inr ⟨⟨i, ⟨not_lt.1 hia, hi.2⟩, rfl⟩, mem_pairs.1 (σ i).2⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨⟨i, hi, rfl⟩, -⟩)
    · exact ⟨i, ⟨Nat.zero_le _, hi.2.trans_le h⟩, rfl⟩
    · exact ⟨i, ⟨Nat.zero_le _, hi.2⟩, rfl⟩

/-- Every set of `a` pairs, followed by every set of `b - a` other pairs, begins some order. -/
theorem Order.exists_between_eq {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n.choose 2)
    {S T : Finset (Sym2 (Fin n))} (hS : S ⊆ pairs n) (hT : T ⊆ pairs n) (hST : Disjoint S T)
    (hSa : #S = a) (hTb : #T = b - a) :
    ∃ σ : Order n, σ.between 0 a = S ∧ σ.between a b = T := by
  classical
  let u := S.equivFinOfCardEq hSa
  let w := T.equivFinOfCardEq hTb
  let g : Fin (n.choose 2) → Sym2 (Fin n) := fun i =>
    if h : i.val < a then (u.symm ⟨i, h⟩ : Sym2 (Fin n)) else
      if h' : i.val < b then (w.symm ⟨i - a, by omega⟩ : Sym2 (Fin n)) else
        (Classical.arbitrary (Order n) i : Sym2 (Fin n))
  have hg₁ : ∀ i : Fin (n.choose 2), i.val < a → g i ∈ S := fun i hi => by
    simp only [g, hi, dite_true]; exact Subtype.prop _
  have hg₂ : ∀ i : Fin (n.choose 2), a ≤ i.val → i.val < b → g i ∈ T := fun i hi hi' => by
    simp only [g, not_lt.2 hi, dite_false, hi', dite_true]; exact Subtype.prop _
  obtain ⟨σ, hσ⟩ := Finset.exists_equiv_extend_of_card_eq (t := pairs n) (card_fin_eq_card_pairs n)
    (s := ({i : Fin (n.choose 2) | i.val < b} : Finset _)) (f := g) (by
      intro e he
      obtain ⟨i, hi, rfl⟩ := mem_image.1 he
      rw [mem_filter] at hi
      by_cases hia : i.val < a
      · exact hS (hg₁ i hia)
      · exact hT (hg₂ i (not_lt.1 hia) hi.2)) (by
      intro i hi j hj hij
      rw [mem_coe, mem_filter] at hi hj
      by_cases hia : i.val < a <;> by_cases hja : j.val < a
      · simp only [g, hia, hja, dite_true] at hij
        have := u.symm.injective (Subtype.ext hij)
        exact Fin.ext (by simpa using this)
      · exact absurd (hij ▸ hg₁ i hia) (disjoint_right.1 hST (hg₂ j (not_lt.1 hja) hj.2))
      · exact absurd (hij ▸ hg₁ j hja) (disjoint_right.1 hST (hg₂ i (not_lt.1 hia) hi.2))
      · simp only [g, hia, hja, dite_false, hi.2, hj.2, dite_true] at hij
        have := w.symm.injective (Subtype.ext hij)
        simp only [Fin.mk.injEq] at this
        exact Fin.ext (by omega))
  refine ⟨σ, eq_of_subset_of_card_le ?_ ?_, eq_of_subset_of_card_le ?_ ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Order.mem_between.1 he
    rw [hσ i (mem_filter.2 ⟨mem_univ _, by omega⟩)]
    exact hg₁ i hi.2
  · rw [Order.card_between σ (hab.trans hb), hSa, Nat.sub_zero]
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Order.mem_between.1 he
    rw [hσ i (mem_filter.2 ⟨mem_univ _, hi.2⟩)]
    exact hg₂ i hi.1 hi.2
  · rw [Order.card_between σ hb, hTb]

/-- **Introduction** (`process:step`). If `k` edges are fixed, each of the remaining
`binom(n, 2) - k` pairs has the same probability to be chosen as the next one. -/
theorem process_step (e : ℕ → Sym2 (Fin n)) {k : ℕ} (hk : k < n.choose 2)
    (he : ∀ i ≤ k, e i ∈ pairs n) (hinj : Set.InjOn e (Set.Iic k)) :
    probOrder n (fun σ => ∀ i : Fin (n.choose 2), i.val ≤ k → (σ i : Sym2 (Fin n)) = e i) =
      probOrder n (fun σ => ∀ i : Fin (n.choose 2), i.val < k → (σ i : Sym2 (Fin n)) = e i) /
        (n.choose 2 - k : ℕ) := by
  classical
  -- the pairs that are not among the first `k`
  set R : Finset (Sym2 (Fin n)) := pairs n \ (range k).image e with hR
  have hRcard : #R = n.choose 2 - k := by
    rw [hR, card_sdiff_of_subset, card_pairs, card_image_of_injOn, card_range]
    · exact fun i hi j hj => hinj (Set.mem_Iic.2 (mem_range.1 hi).le) (Set.mem_Iic.2
        (mem_range.1 hj).le)
    · intro f hf
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hf
      exact he i (mem_range.1 hi).le
  have hek : e k ∈ R := mem_sdiff.2 ⟨he k le_rfl, fun h => by
    obtain ⟨i, hi, hik⟩ := mem_image.1 h
    have := hinj (Set.mem_Iic.2 (mem_range.1 hi).le) (Set.mem_Iic.2 le_rfl) hik
    exact (mem_range.1 hi).ne this⟩
  let F : Finset (Order n) := {σ | ∀ i : Fin (n.choose 2), i.val < k → (σ i).1 = e i}
  let last : Order n → Sym2 (Fin n) := fun σ => (σ ⟨k, hk⟩).1
  have hmaps : ∀ σ ∈ F, last σ ∈ R := by
    intro σ hσ
    refine mem_sdiff.2 ⟨(σ _).2, fun h => ?_⟩
    obtain ⟨i, hi, hik⟩ := mem_image.1 h
    have hi := mem_range.1 hi
    rw [← (mem_filter.1 hσ).2 ⟨i, hi.trans hk⟩ hi] at hik
    have := congrArg Fin.val (σ.injective (Subtype.ext hik))
    exact hi.ne this
  -- a transposition exchanges two possible choices of the next pair
  have hle : ∀ f ∈ R, ∀ f' ∈ R, #{σ ∈ F | last σ = f} ≤ #{σ ∈ F | last σ = f'} := by
    intro f hf f' hf'
    let u : pairs n := ⟨f, (mem_sdiff.1 hf).1⟩
    let u' : pairs n := ⟨f', (mem_sdiff.1 hf').1⟩
    refine card_le_card_of_injOn (fun σ => σ.trans (Equiv.swap u u')) ?_ ?_
    · intro σ hσ
      obtain ⟨hσ, hl⟩ := mem_filter.1 (mem_coe.1 hσ)
      have hσ := (mem_filter.1 hσ).2
      refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun i hi => ?_⟩, ?_⟩)
      · have hne : ∀ x ∈ R, (σ i).1 ≠ x := fun x hx h => (mem_sdiff.1 hx).2
          (mem_image.2 ⟨i, mem_range.2 hi, by rw [← hσ i hi, h]⟩)
        rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne, hσ i hi]
        · exact fun h => hne f hf (congrArg Subtype.val h)
        · exact fun h => hne f' hf' (congrArg Subtype.val h)
      · have : σ ⟨k, hk⟩ = u := Subtype.ext hl
        simp only [last, Equiv.trans_apply, this, Equiv.swap_apply_left, u']
    · intro σ _ σ' _ h
      ext i
      have := congrArg (fun τ : Order n => τ i) h
      simp only [Equiv.trans_apply, EmbeddingLike.apply_eq_iff_eq] at this
      rw [this]
  have hsum : #F = #R * #{σ ∈ F | last σ = e k} := by
    rw [card_eq_sum_card_fiberwise hmaps, sum_congr rfl fun f hf =>
      le_antisymm (hle f hf _ hek) (hle _ hek f hf), sum_const, smul_eq_mul]
  have hev : #{σ : Order n | ∀ i : Fin (n.choose 2), i.val ≤ k → (σ i).1 = e i} =
      #{σ ∈ F | last σ = e k} := congrArg _ <| by
    ext σ
    simp only [F, last, mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨fun i hi => h i hi.le, h ⟨k, hk⟩ le_rfl⟩, fun h i hi => ?_⟩
    rcases hi.lt_or_eq with hi | hi
    · exact h.1 i hi
    · have : i = ⟨k, hk⟩ := Fin.ext hi
      rw [this]; exact h.2
  have hR0 : (0 : ℝ) < (n.choose 2 - k : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  have hsum' : (#F : ℝ) = (n.choose 2 - k : ℕ) * #{σ ∈ F | last σ = e k} := by
    rw [hsum, hRcard, Nat.cast_mul]
  have h1 : probOrder n (fun σ => ∀ i : Fin (n.choose 2), i.val ≤ k → (σ i).1 = e i) =
      (#{σ ∈ F | last σ = e k} : ℝ) / Fintype.card (Order n) := by
    rw [← hev, probOrder]; congr!
  have h2 : probOrder n (fun σ => ∀ i : Fin (n.choose 2), i.val < k → (σ i).1 = e i) =
      (#F : ℝ) / Fintype.card (Order n) := by
    rw [probOrder]; congr!
  rw [h1, h2, hsum', div_right_comm, mul_div_cancel_left₀ _ hR0.ne']

/-- If the graph after `N₁` steps and the set of the pairs of the steps from `N₁ + 1` to `N₂` are
`G` and `S`, all the pairs `(G, S)` are equally probable: a sum over the orders is a sum over these
pairs. -/
theorem sum_order_two_steps {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (h₂ : N₂ ≤ n.choose 2)
    (X : SimpleGraph (Fin n) → Finset (Sym2 (Fin n)) → ℝ) :
    (∑ σ : Order n, X (σ.graph N₁) (σ.between N₁ N₂)) / Fintype.card (Order n) =
      mean n N₁ fun G => (∑ S ∈ (newPairs G).powersetCard (N₂ - N₁), X G S) /
        #((newPairs G).powersetCard (N₂ - N₁)) := by
  classical
  let K : Finset (Σ _ : SimpleGraph (Fin n), Finset (Sym2 (Fin n))) :=
    (graphs n N₁).sigma fun G => (newPairs G).powersetCard (N₂ - N₁)
  let f : Order n → Σ _ : SimpleGraph (Fin n), Finset (Sym2 (Fin n)) := fun σ =>
    ⟨σ.graph N₁, σ.between N₁ N₂⟩
  have hf : ∀ σ ∈ (univ : Finset (Order n)), f σ ∈ K := by
    intro σ _
    refine mem_sigma.2 ⟨σ.graph_mem_graphs (h.trans h₂), mem_powersetCard.2
      ⟨fun e he => mem_newPairs_iff.2 ⟨σ.between_subset_pairs _ _ he, fun h' => ?_⟩,
        σ.card_between h₂⟩⟩
    rw [Order.edgeSet_graph] at h'
    exact disjoint_left.1 (σ.disjoint_between le_rfl) h' he
  have hsurj : ∀ x ∈ K, ∃ σ, f σ = x := by
    rintro ⟨G, S⟩ hx
    obtain ⟨hG, hS⟩ := mem_sigma.1 hx
    obtain ⟨hS, hSc⟩ := mem_powersetCard.1 hS
    obtain ⟨σ, hσ, hσ'⟩ := Order.exists_between_eq h h₂ (S := G.edgeFinset) (T := S)
      (fun e he => edgeSet_subset_pairs G (SimpleGraph.mem_edgeFinset.1 he))
      (fun e he => (mem_newPairs_iff.1 (hS he)).1)
      (disjoint_left.2 fun e he he' => (mem_newPairs_iff.1 (hS he')).2
        (SimpleGraph.mem_edgeFinset.1 he))
      (by rw [← mem_graphs.1 hG, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]) hSc
    refine ⟨σ, Sigma.ext ?_ (heq_of_eq hσ')⟩
    rw [← SimpleGraph.edgeSet_inj, Order.edgeSet_graph, hσ, SimpleGraph.coe_edgeFinset]
  -- the orders with one beginning are carried to those with another by a permutation of the pairs
  have hle : ∀ x ∈ K, ∀ y ∈ K, #{σ | f σ = x} ≤ #{σ | f σ = y} := by
    intro x hx y hy
    obtain ⟨σ₀, rfl⟩ := hsurj x hx
    obtain ⟨σ₁, rfl⟩ := hsurj y hy
    refine card_le_card_of_injOn (fun σ => σ.trans (σ₀.symm.trans σ₁)) ?_ ?_
    · intro σ hσ
      rw [mem_coe, mem_filter] at hσ ⊢
      refine ⟨mem_univ _, ?_⟩
      have key : ∀ a b, σ.between a b = σ₀.between a b →
          Order.between (σ.trans (σ₀.symm.trans σ₁)) a b ⊆ σ₁.between a b := by
        intro a b hab e he
        obtain ⟨i, hi, rfl⟩ := Order.mem_between.1 he
        have : (σ i).1 ∈ σ₀.between a b := hab ▸ Order.mem_between.2 ⟨i, hi, rfl⟩
        obtain ⟨j, hj, hji⟩ := Order.mem_between.1 this
        refine Order.mem_between.2 ⟨j, hj, ?_⟩
        simp only [Equiv.trans_apply, ← Subtype.ext hji, Equiv.symm_apply_apply]
      have h1 : (σ.graph N₁) = σ₀.graph N₁ := congrArg Sigma.fst hσ.2
      have h1' : σ.between 0 N₁ = σ₀.between 0 N₁ := by
        rw [← coe_inj, ← Order.edgeSet_graph, ← Order.edgeSet_graph, h1]
      have h2' : σ.between N₁ N₂ = σ₀.between N₁ N₂ := eq_of_heq (Sigma.ext_iff.1 hσ.2).2
      have e1 := eq_of_subset_of_card_le (key _ _ h1') (by
        rw [Order.card_between _ (h.trans h₂), Order.card_between _ (h.trans h₂)])
      have e2 := eq_of_subset_of_card_le (key _ _ h2') (by
        rw [Order.card_between _ h₂, Order.card_between _ h₂])
      refine Sigma.ext ?_ (heq_of_eq e2)
      rw [← SimpleGraph.edgeSet_inj, Order.edgeSet_graph, Order.edgeSet_graph, e1]
    · intro σ _ σ' _ hσσ'
      ext i
      have := congrArg (fun τ : Order n => τ i) hσσ'
      simp only [Equiv.trans_apply, EmbeddingLike.apply_eq_iff_eq] at this
      rw [this]
  obtain ⟨σ₀⟩ := Order.instNonempty n
  set c := #{σ | f σ = f σ₀} with hc
  have hc0 : 0 < c := card_pos.2 ⟨σ₀, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  have hfib : ∀ x ∈ K, #{σ | f σ = x} = c := fun x hx =>
    le_antisymm (hle x hx _ (hf σ₀ (mem_univ _))) (hle _ (hf σ₀ (mem_univ _)) x hx)
  have hcard : (Fintype.card (Order n) : ℝ) = c * #K := by
    rw [← card_univ, card_eq_sum_card_fiberwise hf, sum_congr rfl hfib, sum_const, smul_eq_mul,
      Nat.cast_mul, mul_comm]
  have hsum : ∑ σ : Order n, X (σ.graph N₁) (σ.between N₁ N₂) = c * ∑ x ∈ K, X x.1 x.2 := by
    rw [← sum_fiberwise_of_maps_to hf, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← hfib x hx, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun σ hσ => by rw [← (mem_filter.1 hσ).2]
  have hc0' : (c : ℝ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hS : ∀ G ∈ graphs n N₁, #((newPairs G).powersetCard (N₂ - N₁)) =
      (n.choose 2 - N₁).choose (N₂ - N₁) := fun G hG => by rw [card_powersetCard, card_newPairs hG]
  rw [hsum, hcard, mul_div_mul_left _ _ hc0', sum_sigma, card_sigma, sum_congr rfl hS, sum_const,
    smul_eq_mul, mean, Nat.cast_mul, mul_comm (#(graphs n N₁) : ℝ), ← div_div, sum_div]
  congr 1
  exact sum_congr rfl fun G hG => by rw [hS G hG]

/-- The mean of a number that depends on the graph after `N` steps. -/
theorem sum_order_graph (h : N ≤ n.choose 2) (X : SimpleGraph (Fin n) → ℝ) :
    (∑ σ : Order n, X (σ.graph N)) / Fintype.card (Order n) = mean n N X := by
  have := sum_order_two_steps le_rfl h fun G _ => X G
  simpa using this

/-- **Introduction** (`process`). After `N` steps the graph of the evolution is the random graph
`Γ_{n,N}`. -/
theorem process (h : N ≤ n.choose 2) (A : SimpleGraph (Fin n) → Prop) :
    probOrder n (fun σ => A (σ.graph N)) = prob n N A := by
  classical
  rw [prob_eq_mean, ← sum_order_graph h, probOrder, sum_boole]

/-- The graph of the evolution grows. -/
theorem Order.graph_mono (σ : Order n) : Monotone σ.graph := fun a b h => by
  rw [Order.graph_eq_sup σ h]; exact le_sup_left

/-! ### The calculus of probabilities in the evolution -/

theorem probOrder_nonneg (A : Order n → Prop) : 0 ≤ probOrder n A := by
  unfold probOrder; positivity

theorem probOrder_le_one (A : Order n → Prop) : probOrder n A ≤ 1 := by
  classical
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (Nat.cast_nonneg _)

theorem probOrder_mono {A B : Order n → Prop} (h : ∀ σ, A σ → B σ) :
    probOrder n A ≤ probOrder n B := by
  classical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun σ hσ => by
    rw [mem_filter] at hσ ⊢; exact ⟨hσ.1, h σ hσ.2⟩

theorem probOrder_not (A : Order n → Prop) :
    probOrder n (fun σ => ¬ A σ) = 1 - probOrder n A := by
  classical
  have h0 : (Fintype.card (Order n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have := card_filter_add_card_filter_not (s := (univ : Finset (Order n))) A
  rw [card_univ] at this
  rw [probOrder, probOrder, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h0, add_comm]
  convert congrArg (Nat.cast (R := ℝ)) this using 1
  push_cast
  congr!

theorem probOrder_or_le (A B : Order n → Prop) :
    probOrder n (fun σ => A σ ∨ B σ) ≤ probOrder n A + probOrder n B := by
  classical
  rw [probOrder, probOrder, probOrder, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_add]
  refine Nat.cast_le.2 (le_trans (card_le_card fun σ hσ => ?_) (card_union_le _ _))
  simpa using hσ

theorem probOrder_exists_le {ι : Type*} (s : Finset ι) (A : ι → Order n → Prop) :
    probOrder n (fun σ => ∃ i ∈ s, A i σ) ≤ ∑ i ∈ s, probOrder n (A i) := by
  classical
  simp only [probOrder]
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have : ({σ | ∃ i ∈ s, A i σ} : Finset (Order n)) = s.biUnion fun i => {σ | A i σ} := by
    ext σ; simp
  rw [this]
  exact_mod_cast card_biUnion_le

/-- A property that more edges cannot destroy has a probability that increases with `N`. -/
theorem prob_mono_edges {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (h₂ : N₂ ≤ n.choose 2)
    {A : SimpleGraph (Fin n) → Prop} (hA : ∀ G H, G ≤ H → A G → A H) :
    prob n N₁ A ≤ prob n N₂ A := by
  rw [← process (h.trans h₂), ← process h₂]
  exact probOrder_mono fun σ => hA _ _ (σ.graph_mono h)

/-- A number that more edges do not lower has a mean value that increases with `N`. -/
theorem mean_mono_edges {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (h₂ : N₂ ≤ n.choose 2)
    {X : SimpleGraph (Fin n) → ℝ} (hX : ∀ G H, G ≤ H → X G ≤ X H) :
    mean n N₁ X ≤ mean n N₂ X := by
  rw [← sum_order_graph (h.trans h₂), ← sum_order_graph h₂]
  exact div_le_div_of_nonneg_right (sum_le_sum fun σ _ => hX _ _ (σ.graph_mono h))
    (Nat.cast_nonneg _)

/-! ### New edges

When the graph after `N₁` steps is known, the edges of the steps from `N₁ + 1` to `N₂` are a set of
`N₂ - N₁` pairs among those that are not yet edges, and all these sets are equally probable. -/

open Classical in
/-- The probability, when `G` is the graph after some steps, that the set `S` of the next `s` edges
has the property `B`. -/
noncomputable def probNew (s : ℕ) (G : SimpleGraph (Fin n))
    (B : Finset (Sym2 (Fin n)) → Prop) : ℝ :=
  (#{S ∈ (newPairs G).powersetCard s | B S} : ℝ) /
    #((newPairs G).powersetCard s)

/-- The joint law of the graphs after `N₁` and after `N₂` steps. -/
theorem probOrder_two_steps {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (h₂ : N₂ ≤ n.choose 2)
    (A : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop) :
    probOrder n (fun σ => A (σ.graph N₁) (σ.graph N₂)) = mean n N₁ fun G =>
      probNew (N₂ - N₁) G fun S => A G (G ⊔ SimpleGraph.fromEdgeSet S) := by
  classical
  have := sum_order_two_steps h h₂ fun G S =>
    if A G (G ⊔ SimpleGraph.fromEdgeSet S) then 1 else 0
  simp only [sum_boole, ← Order.graph_eq_sup _ h] at this
  rw [probOrder, this]
  rfl

theorem probNew_nonneg (s : ℕ) (G : SimpleGraph (Fin n)) (B : Finset (Sym2 (Fin n)) → Prop) :
    0 ≤ probNew s G B := by
  unfold probNew; positivity

theorem probNew_le_one (s : ℕ) (G : SimpleGraph (Fin n)) (B : Finset (Sym2 (Fin n)) → Prop) :
    probNew s G B ≤ 1 := by
  classical
  exact div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)

theorem probNew_mono {s : ℕ} {G : SimpleGraph (Fin n)} {B C : Finset (Sym2 (Fin n)) → Prop}
    (h : ∀ S : Finset (Sym2 (Fin n)), #S = s → S ⊆ newPairs G → B S → C S) :
    probNew s G B ≤ probNew s G C := by
  classical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun S hS => by
    rw [mem_filter, mem_powersetCard] at hS ⊢
    exact ⟨hS.1, h S hS.1.2 hS.1.1 hS.2⟩

theorem probNew_exists_le {ι : Type*} (t : Finset ι) (s : ℕ) (G : SimpleGraph (Fin n))
    (B : ι → Finset (Sym2 (Fin n)) → Prop) :
    probNew s G (fun S => ∃ i ∈ t, B i S) ≤ ∑ i ∈ t, probNew s G (B i) := by
  classical
  simp only [probNew]
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have : {S ∈ (newPairs G).powersetCard s | ∃ i ∈ t, B i S} =
      t.biUnion fun i => {S ∈ (newPairs G).powersetCard s | B i S} := by
    ext S
    simp only [mem_filter, mem_biUnion]
    exact ⟨fun ⟨h, i, hi, hB⟩ => ⟨i, hi, h, hB⟩, fun ⟨i, hi, h, hB⟩ => ⟨h, i, hi, hB⟩⟩
  rw [this]
  exact_mod_cast card_biUnion_le

/-- `binom(q - p, s) q^s ≤ binom(q, s) (q - p)^s`. -/
theorem choose_sub_mul_pow_le {p q : ℕ} (hpq : p ≤ q) (s : ℕ) :
    (q - p).choose s * q ^ s ≤ q.choose s * (q - p) ^ s := by
  have h : (q - p).descFactorial s * q ^ s ≤ q.descFactorial s * (q - p) ^ s := by
    induction s with
    | zero => simp
    | succ s ih =>
      have h1 : (q - p - s) * q ≤ (q - s) * (q - p) := by
        rcases le_or_gt (q - p) s with hs | hs
        · simp [Nat.sub_eq_zero_of_le hs]
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hs
          obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hpq
          have e1 : p + u - p = u := by omega
          rw [e1] at hr ⊢
          have e2 : u - s = r + 1 := by omega
          have e3 : p + u - s = p + r + 1 := by omega
          rw [e2, e3]
          nlinarith [Nat.zero_le (p * s)]
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      calc (q - p - s) * (q - p).descFactorial s * (q ^ s * q)
          = ((q - p - s) * q) * ((q - p).descFactorial s * q ^ s) := by ring
        _ ≤ ((q - s) * (q - p)) * (q.descFactorial s * (q - p) ^ s) := Nat.mul_le_mul h1 ih
        _ = (q - s) * q.descFactorial s * ((q - p) ^ s * (q - p)) := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h s.factorial_pos

/-- The probability that none of the next `s` edges is in a given set `P` of pairs that are not yet
edges is at most `e^{-s |P| / binom(n, 2)}`. -/
theorem probNew_disjoint_le {G : SimpleGraph (Fin n)} {P : Finset (Sym2 (Fin n))}
    (hP : P ⊆ newPairs G) (s : ℕ) :
    probNew s G (fun S => Disjoint S P) ≤ Real.exp (-(s * #P / n.choose 2 : ℝ)) := by
  classical
  have hset : {S ∈ (newPairs G).powersetCard s | Disjoint S P} =
      (newPairs G \ P).powersetCard s := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    tauto
  have hcard : probNew s G (fun S => Disjoint S P) =
      ((#(newPairs G) - #P).choose s : ℝ) / (#(newPairs G)).choose s := by
    rw [probNew, card_powersetCard, ← card_sdiff_of_subset hP,
      ← card_powersetCard s (newPairs G \ P), ← hset]
    congr!
  rw [hcard]
  set q := #(newPairs G)
  have hpq : #P ≤ q := card_le_card hP
  have hqn : q ≤ n.choose 2 := by
    rw [← card_pairs]; exact card_le_card fun e he => (mem_newPairs_iff.1 he).1
  rcases Nat.eq_zero_or_pos (q.choose s) with h0 | h0
  · rw [h0]; simpa using Real.exp_nonneg _
  rcases Nat.eq_zero_or_pos q with hq | hq
  · have hP0 : #P = 0 := by omega
    have : ((q - #P).choose s : ℝ) / q.choose s = 1 := by
      rw [hP0, Nat.sub_zero, div_self]; exact_mod_cast h0.ne'
    rw [this, hP0]; simp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((q - #P).choose s : ℝ) / q.choose s ≤ (((q - #P : ℕ) : ℝ) / q) ^ s := by
    rw [div_pow, div_le_div_iff₀ (by exact_mod_cast h0) (by positivity), mul_comm (_ ^ s)]
    exact_mod_cast choose_sub_mul_pow_le hpq s
  have h2 : (((q - #P : ℕ) : ℝ) / q) ≤ Real.exp (-(#P / n.choose 2 : ℝ)) := by
    have h3 : ((q - #P : ℕ) : ℝ) / q = 1 - #P / q := by
      rw [Nat.cast_sub hpq]; field_simp
    have h4 : (#P : ℝ) / n.choose 2 ≤ #P / q :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hq' (by exact_mod_cast hqn)
    have h5 := Real.add_one_le_exp (-(#P / n.choose 2 : ℝ))
    linarith
  calc ((q - #P).choose s : ℝ) / q.choose s ≤ (((q - #P : ℕ) : ℝ) / q) ^ s := h1
    _ ≤ Real.exp (-(#P / n.choose 2 : ℝ)) ^ s := pow_le_pow_left₀ (by positivity) h2 s
    _ = Real.exp (-(s * #P / n.choose 2 : ℝ)) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring

/-- The probability that the next `s` edges contain a given set `T` of pairs is at most
`(s / (binom(n, 2) - N))^{|T|}`, where `N` is the number of edges of `G`. -/
theorem probNew_subset_le {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N) {s : ℕ}
    (hs : N + s ≤ n.choose 2) (T : Finset (Sym2 (Fin n))) :
    probNew s G (fun S => T ⊆ S) ≤ ((s : ℝ) / (n.choose 2 - N)) ^ #T := by
  classical
  have hq := card_newPairs hG
  have hNM : (N : ℝ) ≤ n.choose 2 := by exact_mod_cast (Nat.le_add_right N s).trans hs
  have hcast : ((n.choose 2 - N : ℕ) : ℝ) = n.choose 2 - N :=
    Nat.cast_sub ((Nat.le_add_right N s).trans hs)
  have h0 : 0 ≤ ((s : ℝ) / (n.choose 2 - N)) ^ #T :=
    pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith)) _
  by_cases hT : T ⊆ newPairs G ∧ #T ≤ s
  · obtain ⟨hT, hTs⟩ := hT
    have hcard : #{S ∈ (newPairs G).powersetCard s | T ⊆ S} =
        (n.choose 2 - N - #T).choose (s - #T) := by
      rw [← hq, ← card_sdiff_of_subset hT, ← card_powersetCard]
      refine card_nbij' (fun S => S \ T) (fun U => U ∪ T) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hS
        simp only [mem_coe, mem_powersetCard]
        exact ⟨sdiff_subset_sdiff hS.1.1 subset_rfl, by
          rw [card_sdiff_of_subset hS.2, hS.1.2]⟩
      · intro U hU
        simp only [mem_coe, mem_powersetCard, subset_sdiff] at hU
        simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard]
        refine ⟨⟨union_subset hU.1.1 hT, ?_⟩, subset_union_right⟩
        rw [card_union_of_disjoint hU.1.2, hU.2]; omega
      · intro S hS
        simp only [coe_filter, Set.mem_ofPred_eq] at hS
        exact sdiff_union_of_subset hS.2
      · intro U hU
        simp only [mem_coe, mem_powersetCard, subset_sdiff] at hU
        exact union_sdiff_cancel_right hU.1.2
    have hprob : probNew s G (fun S => T ⊆ S) =
        ((n.choose 2 - N - #T).choose (s - #T) : ℝ) / (n.choose 2 - N).choose s := by
      rw [probNew, card_powersetCard, hq, ← hcard]
      congr!
    rw [hprob, ← hcast]
    exact choose_sub_div_choose_le (by omega) hTs
  · have : probNew s G (fun S => T ⊆ S) = 0 := by
      refine le_antisymm ?_ (probNew_nonneg _ _ _)
      refine (probNew_mono (C := fun _ => False) fun S hSc hS hTS =>
        hT ⟨hTS.trans hS, (card_le_card hTS).trans hSc.le⟩).trans (le_of_eq ?_)
      simp [probNew]
    rw [this]; exact h0

end Erdos1960
