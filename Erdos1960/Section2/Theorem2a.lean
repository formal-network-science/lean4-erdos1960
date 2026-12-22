module

public import Erdos1960.Introduction.Thresholds
public import Erdos1960.Section1.Corollaries
public import Erdos1960.Section1.SmallN
public import Erdos1960.Section1.Compulsory
public import Erdos1960.Section2.Lemma1
public import Erdos1960.Section2.Moments

/-! # Section 2: Theorem 2a

At the threshold, the number of isolated trees of order `k` has in the limit a Poisson
distribution, and so has the number of all trees of order `k` contained in the random graph. -/

@[expose] public section

namespace Erdos1960

open Filter Topology

variable {k : ℕ}

/-- When `N(n) / n^{(k-2)/(k-1)}` tends to `ϱ > 0`, the number of edges is admissible. -/
private theorem admissible_2a (hk : 3 ≤ k) {ϱ : ℝ} (hϱ : 0 < ϱ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => N n / (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) atTop (𝓝 ϱ)) :
    Admissible N := by
  refine admissible_of_tendsto_div_sq ?_
  have := (tendsto_treeMean_2a hk hϱ hN).2.1.mul
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [mul_zero] at this
  exact this.congr fun n => by ring

/-- **Theorem 2a** (`thm:2a`). If `N(n) / n^{(k-2)/(k-1)}` tends to `ϱ > 0`, where `k ≥ 3`, and
`τ_k` denotes the number of isolated trees of order `k` in `Γ_{n,N(n)}`, then the distribution of
`τ_k` tends to the Poisson distribution with mean value `λ = (2ϱ)^{k-1} k^{k-2} / k!`. The paper
does not restrict `k`; for `k = 2` the number of edges is a constant and the limit is not a Poisson
distribution. -/
theorem theorem2a (hk : 3 ≤ k) {ϱ : ℝ} (hϱ : 0 < ϱ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => N n / (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) atTop (𝓝 ϱ)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => treeCount k G = j) atTop
      (𝓝 (treeParameter k ϱ ^ j * Real.exp (-treeParameter k ϱ) / j.factorial)) := by
  have h0 : 0 ≤ treeParameter k ϱ := by unfold treeParameter; positivity
  exact tendsto_prob_poisson_of_uniform (admissible_2a hk hϱ hN) (fun _ => treeCount k) h0
    (equation2_17 hk hϱ hN) j

/-- The number of trees of order `k` contained in `G` as subgraphs. -/
noncomputable def treeSubgraphCount {V : Type*} (k : ℕ) (G : SimpleGraph V) : ℕ :=
  {S : G.Subgraph | S.coe.IsTree ∧ S.verts.ncard = k}.ncard

/-- A subgraph has as many edges as the graph on its own points. -/
private theorem ncard_edgeSet_coe_subgraph {V : Type*} {G : SimpleGraph V} (S : G.Subgraph) :
    S.coe.edgeSet.ncard = S.edgeSet.ncard := by
  rw [← S.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective)]

/-- A connected subgraph of `G` is isomorphic with a connected graph on the points `1, …, l`, with
the same number of edges, and this graph is contained in `G`. -/
private theorem exists_connected_of_subgraph {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : G.Subgraph} (hS : S.coe.Connected) {l : ℕ} (hl : S.verts.ncard = l) :
    ∃ H : SimpleGraph (Fin l), H.Connected ∧ H.edgeSet.ncard = S.edgeSet.ncard ∧
      H.IsContained G := by
  have e : S.verts ≃ Fin l := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hl])
  let φ := SimpleGraph.Iso.map e S.coe
  refine ⟨S.coe.map e.toEmbedding, φ.connected_iff.1 hS, ?_,
    SimpleGraph.IsContained.trans ⟨φ.symm.toCopy⟩ S.coe_isContained⟩
  rw [← ncard_edgeSet_coe_subgraph, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq S.coe.edgeSet]
  exact (Nat.card_congr φ.mapEdgeSet).symm

/-- A subgraph of `G` as a subgraph of the complete graph. -/
private def toComplete {n : ℕ} {G : SimpleGraph (Fin n)} (S : G.Subgraph) :
    (⊤ : SimpleGraph (Fin n)).Subgraph where
  verts := S.verts
  Adj := S.Adj
  adj_sub := fun h => (S.adj_sub h).ne
  edge_vert := S.edge_vert
  symm := S.symm

/-- If `G` contains a tree of order `k` that is not an isolated subgraph, then `G` contains a tree
of order `k + 1`, or a connected subgraph with `k` points and `k` edges. -/
theorem contains_of_treeSubgraphCount_ne {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : treeSubgraphCount k G ≠ treeCount k G) :
    (∃ T : SimpleGraph (Fin (k + 1)), T.IsTree ∧ T.IsContained G) ∨
      ∃ H : SimpleGraph (Fin k), (H.Connected ∧ H.edgeSet.ncard = k) ∧ H.IsContained G := by
  have hinj : Function.Injective (toComplete (G := G)) := fun S T h =>
    SimpleGraph.Subgraph.ext (show (toComplete S).verts = (toComplete T).verts by rw [h])
      (show (toComplete S).Adj = (toComplete T).Adj by rw [h])
  -- some tree is not an isolated subgraph
  obtain ⟨S, ⟨hS, hSk⟩, hSi⟩ : ∃ S : G.Subgraph, (S.coe.IsTree ∧ S.verts.ncard = k) ∧
      ¬ IsIsolated (toComplete S) G := by
    by_contra hcon
    push Not at hcon
    refine h ?_
    rw [treeCount_eq, treeSubgraphCount, ← Set.ncard_image_of_injective _ hinj]
    congr 1
    ext T
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact ⟨hS, hcon S hS⟩
    · rintro ⟨hT, hTi⟩
      exact ⟨{ verts := T.verts
               Adj := T.Adj
               adj_sub := fun h => (hTi.adj_iff (T.edge_vert h)).2 h
               edge_vert := T.edge_vert
               symm := T.symm }, hT, rfl⟩
  -- an edge of `G` with an endpoint in it does not belong to it
  obtain ⟨u, v, hu, huv, hSuv⟩ : ∃ u v, u ∈ S.verts ∧ G.Adj u v ∧ ¬ S.Adj u v := by
    by_contra hcon
    push Not at hcon
    refine hSi ?_
    rintro ⟨u, v⟩ ⟨w, hw, hwe⟩
    change G.Adj u v ↔ S.Adj u v
    refine ⟨fun h => ?_, fun h => S.adj_sub h⟩
    rcases Sym2.mem_iff.1 hwe with rfl | rfl
    · exact hcon _ _ hw h
    · exact (hcon _ _ hw h.symm).symm
  -- the tree and this edge together
  have hc : (S ⊔ G.subgraphOfAdj huv).coe.Connected := by
    have h1 : S.Connected := ⟨hS.connected⟩
    exact (SimpleGraph.Subgraph.connected_sup h1.preconnected
      (SimpleGraph.Subgraph.subgraphOfAdj_connected huv).preconnected ⟨u, hu, by simp⟩).coe
  have hverts : (S ⊔ G.subgraphOfAdj huv).verts = insert v S.verts := by
    ext w
    simp only [SimpleGraph.Subgraph.verts_sup, SimpleGraph.subgraphOfAdj_verts, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | rfl | h)
      · exact Or.inr h
      · exact Or.inr hu
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  by_cases hv : v ∈ S.verts
  · right
    rw [Set.insert_eq_of_mem hv] at hverts
    obtain ⟨H, h1, h2, h3⟩ := exists_connected_of_subgraph hc (hverts ▸ hSk)
    refine ⟨H, ⟨h1, ?_⟩, h3⟩
    rw [h2, SimpleGraph.Subgraph.edgeSet_sup, SimpleGraph.edgeSet_subgraphOfAdj,
      Set.union_singleton, Set.ncard_insert_of_notMem (by simpa using hSuv) (Set.toFinite _),
      ← ncard_edgeSet_coe_subgraph]
    have h4 := hS.ncard_edgeSet_add_one
    rw [h4, Nat.card_coe_set_eq, hSk]
  · left
    have h1 : (S ⊔ G.subgraphOfAdj huv).verts.ncard = k + 1 := by
      rw [hverts, Set.ncard_insert_of_notMem hv (Set.toFinite _), hSk]
    obtain ⟨H, h2, -, h3⟩ := exists_connected_of_subgraph hc h1
    obtain ⟨T, hT, hTt⟩ := h2.exists_isTree_le
    exact ⟨T, hTt, (SimpleGraph.IsContained.of_le hT).trans h3⟩

/-- The probability of an event changes by at most the probability of another event, outside of
which the two events are the same. -/
private theorem abs_prob_sub_le {n N : ℕ} {A B C : SimpleGraph (Fin n) → Prop}
    (h : ∀ G, ¬ C G → (A G ↔ B G)) : |prob n N A - prob n N B| ≤ prob n N C := by
  have key : ∀ {A B : SimpleGraph (Fin n) → Prop}, (∀ G, ¬ C G → (A G ↔ B G)) →
      prob n N A ≤ prob n N B + prob n N C := fun {A B} h =>
    (prob_mono fun G _ hA => by
      by_cases hC : C G
      · exact Or.inr hC
      · exact Or.inl ((h G hC).1 hA)).trans (prob_or_le B C)
  rw [abs_le]
  constructor
  · linarith [key fun G hC => (h G hC).symm]
  · linarith [key h]

/-- **Section 2** (`s2:all-trees`). Under the condition of Theorem 2a, the number of all trees of
order `k` contained in `Γ_{n,N}` has the same limit distribution.

Departure from the paper: the paper says that a tree of order `k` that is a subgraph and not an
isolated subgraph gives a connected subgraph with `k + 1` points. When the additional edge joins two
points of the tree it gives a connected subgraph with `k` points and `k` edges instead; the
threshold of these subgraphs is `n` (Corollary 2), and `N = o(n)`. -/
theorem tendsto_prob_treeSubgraphCount (hk : 3 ≤ k) {ϱ : ℝ} (hϱ : 0 < ϱ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => N n / (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) atTop (𝓝 ϱ)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => treeSubgraphCount k G = j) atTop
      (𝓝 (treeParameter k ϱ ^ j * Real.exp (-treeParameter k ϱ) / j.factorial)) := by
  have hadm := admissible_2a hk hϱ hN
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  -- `N = o(n^{(k-1)/k})`
  have h1 : Tendsto (fun n => N n / (n : ℝ) ^ (((k + 1 : ℕ) - 2 : ℝ) / ((k + 1 : ℕ) - 1))) atTop
      (𝓝 0) := by
    have hpos : 0 < ((k + 1 : ℕ) - 2 : ℝ) / ((k + 1 : ℕ) - 1) - (k - 2 : ℝ) / (k - 1) := by
      push_cast
      rw [sub_pos, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have := hN.mul ((tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp]
    rw [neg_sub, Real.rpow_sub hn0]
    field_simp
  have h2 := (corollary1 (by omega : 3 ≤ k + 1)).zero N hadm h1
  have h3 := (corollary2 hk).zero N hadm (tendsto_treeMean_2a hk hϱ hN).2.1
  have h4 := h2.add h3
  rw [add_zero] at h4
  have h5 : Tendsto (fun n => prob n (N n) (fun G => treeSubgraphCount k G = j) -
      prob n (N n) fun G => treeCount k G = j) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) h4
    refine (abs_prob_sub_le fun G hG => ?_).trans (prob_or_le _ _)
    have : treeSubgraphCount k G = treeCount k G := by
      by_contra hne
      exact hG (contains_of_treeSubgraphCount_ne hne)
    rw [this]
  simpa using h5.add (theorem2a hk hϱ hN j)

/-- A graph contains a tree of order `k` when the number of these trees is not `0`. -/
theorem containsTree_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    ContainsTree k n G ↔ ¬ treeSubgraphCount k G = 0 := by
  rw [treeSubgraphCount, Set.ncard_eq_zero (Set.toFinite _), ← Ne, Set.ne_empty_iff_nonempty]
  constructor
  · rintro ⟨T, hT, h⟩
    obtain ⟨S, ⟨φ⟩⟩ := h.exists_iso_subgraph
    refine ⟨S, φ.isTree_iff.1 hT, ?_⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · rintro ⟨S, hS, hk⟩
    have e : S.verts ≃ Fin k := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hk])
    let φ := SimpleGraph.Iso.map e S.coe
    exact ⟨S.coe.map e.toEmbedding, φ.isTree_iff.1 hS,
      SimpleGraph.IsContained.trans ⟨φ.symm.toCopy⟩ S.coe_isContained⟩

/-- The probability that `Γ_{n,N}` contains a tree of order `k` tends to `1 - e^{-λ}`. -/
theorem tendsto_prob_containsTree (hk : 3 ≤ k) {ϱ : ℝ} (hϱ : 0 < ϱ) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => N n / (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) atTop (𝓝 ϱ)) :
    Tendsto (fun n => prob n (N n) (ContainsTree k n)) atTop
      (𝓝 (1 - Real.exp (-treeParameter k ϱ))) := by
  have h := (tendsto_prob_treeSubgraphCount hk hϱ hN 0).const_sub 1
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one] at h
  refine h.congr' ?_
  filter_upwards [admissible_2a hk hϱ hN] with n hn
  rw [← prob_not hn]
  exact prob_congr fun G _ => (containsTree_iff G).symm

/-- **Section 2** (`s2:distribution`). The threshold distribution function for trees of order `k` is
`1 - e^{-λ}`. -/
theorem isRegularThreshold_containsTree (hk : 3 ≤ k) :
    IsRegularThreshold (fun n G => ContainsTree k n G)
      (fun n => (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1)))
      (fun ϱ => 1 - Real.exp (-treeParameter k ϱ)) := by
  have hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → treeParameter k x ≤ treeParameter k y :=
    fun x y hx hxy => by unfold treeParameter; gcongr
  refine { toIsThreshold := corollary1 hk, nonneg := fun x hx => ?_, monotoneOn := ?_,
           tendsto_one := ?_, limit := fun x hx _ N _ hN => tendsto_prob_containsTree hk hx hN }
  · have : 0 ≤ treeParameter k x := by unfold treeParameter; positivity
    rw [sub_nonneg, Real.exp_le_one_iff]
    linarith
  · intro x hx y _ hxy
    have := hmono x y (Set.mem_Ioi.1 hx).le hxy
    simp only
    gcongr
  · have h1 : Tendsto (treeParameter k) atTop atTop := by
      have h2 : Tendsto (fun x : ℝ => (2 * x) ^ (k - 1)) atTop atTop :=
        (tendsto_pow_atTop (by omega)).comp (tendsto_id.const_mul_atTop two_pos)
      have h3 : (0 : ℝ) < (k : ℝ) ^ (k - 2) / k.factorial := by
        have : 0 < k := by omega
        positivity
      refine (h2.atTop_mul_const h3).congr fun x => ?_
      unfold treeParameter; ring
    have h4 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_sub 1
    simpa using h4

/-- **Section 1** (`s1:cherry`). If `N ~ c √n` with `c > 0`, then the probability that trees of
order `3` appear tends to a positive limit. -/
theorem tendsto_prob_tree_three {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => N n / √n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) (ContainsTree 3 n)) atTop (𝓝 (1 - Real.exp (-(2 * c ^ 2)))) := by
  have h := tendsto_prob_containsTree (le_refl 3) hc (N := N) (hN.congr fun n => by
    rw [Real.sqrt_eq_rpow]; norm_num)
  convert h using 4
  simp [treeParameter, Nat.factorial]
  ring

/-- **Section 1** (`s1:cherry:four`). If `N ~ c n^{2/3}` with `c > 0` (in the paper, if `N` is of the
order of magnitude `n^{2/3}`), trees of order `4` appear with a probability that tends to a positive
limit, but no component with more points. -/
theorem tendsto_prob_tree_four {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => N n / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) (ContainsTree 4 n)) atTop
        (𝓝 (1 - Real.exp (-(16 / 3 * c ^ 3)))) ∧
      Tendsto (fun n => prob n (N n) fun G => ∃ C : G.ConnectedComponent, 4 < C.supp.ncard) atTop
        (𝓝 0) := by
  have hN' : Tendsto (fun n => N n / (n : ℝ) ^ (((4 : ℕ) - 2 : ℝ) / ((4 : ℕ) - 1))) atTop (𝓝 c) :=
    hN.congr fun n => by norm_num
  refine ⟨?_, tendsto_prob_component_gt (by norm_num) (admissible_2a (by norm_num) hc hN') ?_⟩
  · have h := tendsto_prob_containsTree (by norm_num) hc hN'
    convert h using 4
    simp [treeParameter, Nat.factorial]
    ring
  · refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn h
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      exact absurd h (by positivity)
    · have hpos : (0 : ℝ) < 3 / 4 - 2 / 3 := by norm_num
      have := hN.mul ((tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop)
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [Function.comp]
      rw [neg_sub, Real.rpow_sub hn0, show (((4 : ℕ) : ℝ) - 1) / (4 : ℕ) = 3 / 4 by norm_num]
      field_simp

end Erdos1960
