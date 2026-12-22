module

public import Erdos1960.Basic.FallingFactorial
public import Erdos1960.Section1.Corollaries
public import Erdos1960.Section1.Subtrees

/-! # Section 1: the first edges

`Γ_{n,N}` with few edges: as long as `N = o(√n)` no two edges have a point in common, and there is no
component with more than `k` points as long as `N = o(n^{(k-1)/k})`. The trees of orders `3` and `4`,
which appear one after another, are in `Section2/Theorem2a.lean`. -/

@[expose] public section

namespace Erdos1960

open Section1

open Filter Topology Asymptotics

/-- At least two edges of `G` have a point in common. -/
def HasAdjacentEdges {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ e ∈ G.edgeSet, ∃ f ∈ G.edgeSet, e ≠ f ∧ ∃ v, v ∈ e ∧ v ∈ f

/-! ### The graphs without two edges with a common point -/

/-- The pair `e` as a subgraph of the complete graph, with its two points. -/
def Section1.edgeSubgraph {n : ℕ} (e : Sym2 (Fin n)) : (⊤ : SimpleGraph (Fin n)).Subgraph where
  verts := {v | v ∈ e}
  Adj u v := u ≠ v ∧ s(u, v) = e
  adj_sub h := h.1
  edge_vert := by rintro u v ⟨-, rfl⟩; simp
  symm := ⟨fun _ _ h => ⟨h.1.symm, Sym2.eq_swap.trans h.2⟩⟩

/-- The subgraph of a pair of different points, as Mathlib writes it. -/
theorem Section1.edgeSubgraph_mk {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    edgeSubgraph s(u, v) = (⊤ : SimpleGraph (Fin n)).subgraphOfAdj h := by
  refine SimpleGraph.Subgraph.ext (Set.ext fun w => by simp [edgeSubgraph]) ?_
  funext a b
  refine propext ⟨fun h => h.2.symm, fun h' => ⟨?_, Eq.symm h'⟩⟩
  rintro rfl
  exact h (by rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all)

/-- The isolated edges of `G`: those without a common point with another edge. -/
def Section1.isolatedEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Sym2 (Fin n)) :=
  {e ∈ G.edgeSet | ∀ f ∈ G.edgeSet, ∀ v, v ∈ e → v ∈ f → f = e}

/-- The isolated trees of order `2` are the isolated edges. -/
theorem Section1.ncard_isolatedEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
      (S.verts.ncard = 2 ∧ S.coe.IsTree) ∧ IsIsolated S G}.ncard = (isolatedEdges G).ncard := by
  have hinj : Set.InjOn edgeSubgraph (isolatedEdges G) := by
    intro e he f hf h
    have h1 : ∀ v, v ∈ e ↔ v ∈ f := fun v =>
      Set.ext_iff.1 (congrArg SimpleGraph.Subgraph.verts h) v
    exact (hf.2 e he.1 _ ((h1 _).1 (Sym2.out_fst_mem e)) (Sym2.out_fst_mem e))
  rw [← hinj.ncard_image]
  congr 1
  ext S
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨h2, ht⟩, hi⟩
    obtain ⟨u, v, huv, hS⟩ := Set.ncard_eq_two.1 h2
    have hu : u ∈ S.verts := hS ▸ Set.mem_insert _ _
    have hv : v ∈ S.verts := hS ▸ Set.mem_insert_of_mem _ rfl
    have hadj : S.Adj u v := by
      have : Nontrivial S.verts := ⟨⟨u, hu⟩, ⟨v, hv⟩, fun h => huv (congrArg Subtype.val h)⟩
      obtain ⟨⟨w, hw⟩, h⟩ := ht.connected.preconnected.exists_adj_of_nontrivial ⟨u, hu⟩
      have h : S.Adj u w := h
      rcases hS ▸ hw with rfl | rfl
      · exact absurd h.ne (by simp)
      · exact h
    have hSe : ∀ a b, S.Adj a b ↔ a ≠ b ∧ s(a, b) = s(u, v) := by
      refine fun a b => ⟨fun h => ⟨h.ne, ?_⟩, fun h => ?_⟩
      · have ha := hS ▸ S.edge_vert h
        have hb := hS ▸ S.edge_vert h.symm
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd h.ne (by simp)
        · rfl
        · exact Sym2.eq_swap
        · exact absurd h.ne (by simp)
      · rcases Sym2.eq_iff.1 h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
    have hiso : ∀ f ∈ G.edgeSet, ∀ w, w ∈ s(u, v) → w ∈ f → f = s(u, v) := by
      intro f hf w hw hwf
      have hwS : w ∈ S.verts := by
        rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption
      induction f with
      | _ a b => exact ((hSe a b).1 ((hi _ ⟨w, hwS, hwf⟩).1 hf)).2
    refine ⟨s(u, v), ⟨(hi.adj_iff hu).2 hadj, hiso⟩, ?_⟩
    · refine SimpleGraph.Subgraph.ext (Set.ext fun w => ?_) ?_
      · rw [hS]; simp [edgeSubgraph]
      · funext a b; exact propext (hSe a b).symm
  · rintro ⟨e, he, rfl⟩
    induction e with
    | _ u v =>
    have huv : u ≠ v := SimpleGraph.Adj.ne he.1
    refine ⟨⟨?_, ?_⟩, fun f ⟨w, hw, hwf⟩ => ⟨fun hf => ?_, fun hf => ?_⟩⟩
    · rw [edgeSubgraph_mk huv, SimpleGraph.subgraphOfAdj_verts, Set.ncard_pair huv]
    · rw [edgeSubgraph_mk huv]
      exact SimpleGraph.IsTree.coe_subgraphOfAdj _
    · rw [he.2 f hf w hw hwf]
      exact ⟨huv, rfl⟩
    · have : f = s(u, v) := by
        induction f with
        | _ a b => exact hf.2
      rw [this]; exact he.1

/-- The number of the isolated edges among the `N` edges of a graph: it is `N` when no two edges
have a common point, and less than `N` otherwise. -/
theorem Section1.descFactorial_isolatedEdges {n N : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ graphs n N)
    [Decidable (HasAdjacentEdges G)] :
    (isolatedEdges G).ncard.descFactorial N = if ¬ HasAdjacentEdges G then N.factorial else 0 := by
  have hsub : isolatedEdges G ⊆ G.edgeSet := fun e he => he.1
  have hcard := mem_graphs.1 hG
  by_cases h : HasAdjacentEdges G
  · obtain ⟨e, he, f, hf, hne, v, hve, hvf⟩ := h
    rw [ite_eq_right (not_not.2 ⟨e, he, f, hf, hne, v, hve, hvf⟩),
      Nat.descFactorial_eq_zero_iff_lt, ← hcard]
    refine Set.ncard_lt_ncard ⟨hsub, fun h' => ?_⟩ (Set.toFinite _)
    exact hne ((h' he).2 f hf v hve hvf).symm
  · have : isolatedEdges G = G.edgeSet := by
      refine Set.Subset.antisymm hsub fun e he => ⟨he, fun f hf v hve hvf => ?_⟩
      by_contra hne
      exact h ⟨e, he, f, hf, fun h => hne h.symm, v, hve, hvf⟩
    rw [ite_eq_left h, this, hcard, Nat.descFactorial_self]

/-- There is one tree of order `2` on two given points. -/
theorem Section1.ncard_isTree_two : {H : SimpleGraph (Fin 2) | H.IsTree}.ncard = 1 := by
  rw [Set.ncard_eq_one]
  refine ⟨⊤, Set.ext fun H => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨w, hw⟩ := (SimpleGraph.IsTree.connected h).preconnected.exists_adj_of_nontrivial 0
    have hw1 : w = 1 := by have := hw.ne; omega
    subst hw1
    refine eq_top_iff.2 fun a b hab => ?_
    have hab : a ≠ b := hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hw
    · exact hw.symm
    · exact absurd rfl hab
  · rintro rfl
    exact ⟨SimpleGraph.connected_top, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩

/-- The probability that no two edges have a point in common, times `N!`: the number of the ordered
`N`-tuples of pairs without common points, divided by the number of all graphs. -/
theorem factorial_mul_prob_not_hasAdjacentEdges (n N : ℕ) :
    N.factorial * prob n N (fun G => ¬ HasAdjacentEdges G) =
      (n.descFactorial (2 * N) : ℝ) / (2 ^ N * (n.choose 2).choose N) := by
  classical
  have h := mean_descFactorial_type (n := n) (N := N) (k := 2) (l := 1)
    (fun {V} G => G.IsTree) (fun φ h => φ.isTree_iff.1 h) (fun h => h.connected)
    (fun {H} h => by
      have := SimpleGraph.IsTree.ncard_edgeSet_add_one h
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
      omega) N
  simp only [ncard_isolatedEdges, ncard_isTree_two] at h
  rw [prob_eq_mean, ← mean_const_mul]
  rw [mean_congr fun G hG => by rw [descFactorial_isolatedEdges hG]] at h
  rw [mean_congr (Y := fun G => (((if ¬ HasAdjacentEdges G then N.factorial else 0 : ℕ)) : ℝ))
    fun G _ => by split_ifs <;> simp, h, isoProb, mul_one, ite_eq_left le_rfl, Nat.sub_self,
    Nat.choose_zero_right, mul_comm N 2]
  push_cast
  rw [Nat.factorial_two]
  rw [one_div, inv_pow, Nat.cast_ofNat]
  field_simp

/-- **Section 1** (`s1:adjacent`). The probability that at least two edges have a point in
common. -/
theorem prob_hasAdjacentEdges {n N : ℕ} (h : N ≤ n.choose 2) :
    prob n N HasAdjacentEdges = 1 - (n.choose (2 * N) : ℝ) * (2 * N).factorial /
      (2 ^ N * N.factorial * (n.choose 2).choose N) := by
  have h1 := factorial_mul_prob_not_hasAdjacentEdges n N
  have h2 := prob_not h (HasAdjacentEdges (V := Fin n))
  have h3 : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h4 : (0 : ℝ) < (n.choose 2).choose N := by exact_mod_cast Nat.choose_pos h
  have h5 : (n.descFactorial (2 * N) : ℝ) = n.choose (2 * N) * (2 * N).factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  rw [h2, h5] at h1
  rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, div_eq_iff (by positivity)]
  rw [eq_div_iff (by positivity)] at h1
  linarith

/-- The inequality that gives the order of magnitude: the quotient in `s1:adjacent` is at least
`1 - 10N²/n`. The falling factorial `n (n - 1) ⋯ (n - 2N + 1)` is `n^{2N}` times
`exp(-(2N)²/2n + O(N/n + N³/n²))`, by (7) with an explicit remainder. -/
theorem prob_hasAdjacentEdges_le_ten {n N : ℕ} (hn : 0 < n) (h : N ≤ n.choose 2) :
    prob n N HasAdjacentEdges ≤ 10 * ((N : ℝ) ^ 2 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_or_ge (n : ℝ) (4 * N) with hN | hN
  · refine (prob_le_one _).trans ?_
    have h2 : (1 : ℝ) ≤ N := by
      have : N ≠ 0 := fun h => by simp [h] at hN; linarith
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    rw [← mul_div_assoc, le_div_iff₀ hn']
    nlinarith
  have hM : (0 : ℝ) < (n.choose 2).choose N := by exact_mod_cast Nat.choose_pos h
  have hN' : 2 * N ≤ n := by
    have : (2 * N : ℝ) ≤ n := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    exact_mod_cast this
  -- the numerator, by (7)
  have h1 : (n : ℝ) ^ (2 * N) * (1 - 10 * ((N : ℝ) ^ 2 / n)) ≤ n.descFactorial (2 * N) := by
    have h2 := (abs_le.1 (Real.abs_logFalling_add_le hn' (b := 2 * N)
      (by push_cast; linarith))).1
    have h3 : ((2 * N : ℕ) : ℝ) / n ≤ 2 * ((N : ℝ) ^ 2 / n) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hn'.le
      have : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
      push_cast
      have : (N : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast this
      linarith
    have h4 : ((2 * N : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 2 * ((N : ℝ) ^ 2 / n) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hn']
      push_cast
      have := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) ^ 2 * n)
      nlinarith
    have h5 : ((2 * N : ℕ) : ℝ) ^ 2 / (2 * n) = 2 * ((N : ℝ) ^ 2 / n) := by
      push_cast; field_simp
    rw [Real.cast_descFactorial_eq_exp hN']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h6 : 0 ≤ (N : ℝ) ^ 2 / n := by positivity
    linarith [Real.add_one_le_exp (Real.logFalling n (2 * N))]
  -- the denominator
  have h2 : (2 : ℝ) ^ N * N.factorial * (n.choose 2).choose N ≤ (n : ℝ) ^ (2 * N) := by
    have h3 : ((N.factorial * (n.choose 2).choose N : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) ^ N := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast Nat.descFactorial_le_pow _ _
    have h4 : 2 * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [Nat.cast_choose_two]; nlinarith
    calc (2 : ℝ) ^ N * N.factorial * (n.choose 2).choose N
        = 2 ^ N * ((N.factorial * (n.choose 2).choose N : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 ^ N * (n.choose 2 : ℝ) ^ N := by gcongr
      _ = (2 * (n.choose 2 : ℝ)) ^ N := by rw [mul_pow]
      _ ≤ ((n : ℝ) ^ 2) ^ N := by gcongr
      _ = _ := by rw [← pow_mul]
  rw [prob_hasAdjacentEdges h, sub_le_iff_le_add, ← sub_le_iff_le_add']
  have h5 : (n.choose (2 * N) : ℝ) * (2 * N).factorial = n.descFactorial (2 * N) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  rw [h5, le_div_iff₀ (by positivity)]
  rcases le_or_gt (1 - 10 * ((N : ℝ) ^ 2 / n)) 0 with h6 | h6
  · exact (mul_nonpos_of_nonpos_of_nonneg h6 (by positivity)).trans (by positivity)
  · calc _ ≤ (1 - 10 * ((N : ℝ) ^ 2 / n)) * (n : ℝ) ^ (2 * N) := by gcongr
      _ ≤ _ := by rw [mul_comm]; exact h1

/-- **Section 1** (`s1:adjacent:O`). The probability that at least two edges have a point in common
is `O(N² / n)`. It follows, as in the paper, by (7) from the exact formula; (7) is used with an
explicit remainder, because its factor `1 + o(1)` gives `O(N² / n)` only when `N` is at least of the
order of magnitude `√n`. -/
theorem prob_hasAdjacentEdges_le : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    prob n N HasAdjacentEdges ≤ C * ((N : ℝ) ^ 2 / n) :=
  ⟨10, fun _ _ hn h => prob_hasAdjacentEdges_le_ten hn h⟩

/-- **Section 1** (`s1:adjacent:o`). If `N = o(√n)` then, with a probability that tends to `1`, no
two edges have a point in common. -/
theorem tendsto_prob_not_hasAdjacentEdges {N : ℕ → ℕ} (hN : Admissible N)
    (h : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => √n) :
    Tendsto (fun n => prob n (N n) fun G => ¬ HasAdjacentEdges G) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := prob_hasAdjacentEdges_le
  have h1 : Tendsto (fun n => C * ((N n : ℝ) ^ 2 / n)) atTop (𝓝 0) := by
    have h2 := (h.tendsto_div_nhds_zero.pow 2).const_mul C
    simp only [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h2
    simpa using h2
  have h2 : Tendsto (fun n => prob n (N n) HasAdjacentEdges) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ h1
    filter_upwards [hN, eventually_gt_atTop 0] with n hNn hn
    exact hC n (N n) hn hNn
  have h3 := h2.const_sub 1
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hN] with n hNn
  exact (prob_not hNn _).symm

/-- **Section 1** (`s1:big-component`). If `N = o(n^{(k-1)/k})` then, with a probability that tends
to `1`, no component has more than `k` points. -/
theorem tendsto_prob_component_gt {k : ℕ} (hk : 1 ≤ k) {N : ℕ → ℕ} (hN : Admissible N)
    (h : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ ((k - 1 : ℝ) / k)) :
    Tendsto (fun n => prob n (N n) fun G => ∃ C : G.ConnectedComponent, k < C.supp.ncard) atTop
      (𝓝 0) := by
  have h1 := (theorem1 (by omega) (isBalancedClass_isTree (k := k + 1) (by omega))).zero N hN ?_
  · refine squeeze_zero (fun n => prob_nonneg _) (fun n => prob_mono fun G _ hG => ?_) h1
    obtain ⟨C, hC⟩ := hG
    exact exists_isTree_isContained_of_component (by omega) C hC
  · rw [exponent_tree (by omega)]
    have h2 : ((k + 1 : ℕ) - 2 : ℝ) / ((k + 1 : ℕ) - 1) = (k - 1 : ℝ) / k := by
      push_cast; ring
    rw [h2]
    exact h.tendsto_div_nhds_zero

end Erdos1960
