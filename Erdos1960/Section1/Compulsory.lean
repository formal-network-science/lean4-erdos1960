module

public import Erdos1960.Section1.ComponentSizes
public import Erdos1960.Section1.Corollaries
public import Erdos1960.External.KovariSosTuran1954.Bound
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! # Section 1: compulsory thresholds

The number of edges that a graph with `n` points needs in order to have necessarily a subgraph of a
given type, compared with the thresholds of Theorem 1 and its corollaries. -/

@[expose] public section

namespace Erdos1960

open Section1

open Filter Topology

/-- Every graph with `n` points and at least `m` edges has the property `P`. -/
def Forces (n : ℕ) (P : SimpleGraph (Fin n) → Prop) (m : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), m ≤ G.edgeSet.ncard → P G

/-- The compulsory threshold of `P`: the least number of edges that forces `P` on `n` points. -/
noncomputable def compulsory (P : ∀ n, SimpleGraph (Fin n) → Prop) (n : ℕ) : ℕ :=
  sInf {m | Forces n (P n) m}

/-- Every property is forced by more edges than there are pairs of points. -/
theorem forces_compulsory (P : ∀ n, SimpleGraph (Fin n) → Prop) (n : ℕ) :
    Forces n (P n) (compulsory P n) := by
  have h : {m | Forces n (P n) m}.Nonempty := by
    refine ⟨n.choose 2 + 1, fun G hG => absurd (ncard_edgeSet_le_choose_two G) ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  exact Nat.sInf_mem h

/-- A graph without the property `P` has fewer edges than the compulsory threshold. -/
theorem lt_compulsory {P : ∀ n, SimpleGraph (Fin n) → Prop} {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ¬ P n G) : G.edgeSet.ncard < compulsory P n := by
  by_contra h'
  exact h (forces_compulsory P n G (not_lt.1 h'))

/-- The compulsory threshold of `P` is `m + 1` when `m + 1` edges force `P` and some graph with `m`
edges does not have the property `P`. -/
theorem compulsory_eq_succ {P : ∀ n, SimpleGraph (Fin n) → Prop} {n m : ℕ}
    (h₁ : Forces n (P n) (m + 1)) (h₂ : ∃ G : SimpleGraph (Fin n), m ≤ G.edgeSet.ncard ∧ ¬ P n G) :
    compulsory P n = m + 1 := by
  refine le_antisymm (Nat.sInf_le h₁) ?_
  obtain ⟨G, hG, hP⟩ := h₂
  exact hG.trans_lt (lt_compulsory hP)

/-- The presence of a tree of order `k`. -/
def ContainsTree (k n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ T : SimpleGraph (Fin k), T.IsTree ∧ T.IsContained G

/-- **Section 1** (`s1:comp-tree`). The compulsory threshold of a tree of order `k`, on
`n = q (k - 1) + r` points with `r < k - 1`, is `q binom(k-1, 2) + binom(r, 2) + 1`.

Departure from the paper: the paper prints `⌊n (k - 2) / 2⌋ + 1`, which is an upper bound
(`compulsory_containsTree_le`) and the exact value when `k - 1` divides `n`
(`compulsory_containsTree_of_dvd`). In general the points that remain after the complete graphs of
order `k - 1` have fewer edges, as `compulsory_containsTree_four` shows. -/
theorem compulsory_containsTree {k q r : ℕ} (hk : 2 ≤ k) (hr : r < k - 1) :
    compulsory (ContainsTree k) (q * (k - 1) + r) = q * (k - 1).choose 2 + r.choose 2 + 1 := by
  have hd : 0 < k - 1 := by omega
  rw [← blockEdges_mul_add hr]
  refine compulsory_eq_succ (fun G hG => ?_)
    ⟨blockGraph (k - 1) _, blockEdges_le_ncard_edgeSet hd _, ?_⟩
  · by_contra h
    refine absurd (ncard_edgeSet_le_blockEdges hd G fun C => ?_) (by omega)
    by_contra hC
    exact h (exists_isTree_isContained_of_component (by omega) C (by omega))
  · rintro ⟨T, hT, hTc⟩
    obtain ⟨C, hC⟩ := exists_component_of_isContained hT.connected hTc
    have := blockGraph_component_le hd _ C
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hC
    omega

/-- `2 binom(m, 2) = m (m - 1)`. -/
theorem Section1.two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)]

/-- **Section 1** (`s1:comp-tree:bound`). The number `⌊n (k - 2) / 2⌋ + 1` of edges forces a tree
of order `k`. -/
theorem compulsory_containsTree_le {k n : ℕ} (hk : 2 ≤ k) :
    compulsory (ContainsTree k) n ≤ n * (k - 2) / 2 + 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < d + 1 ∧ n = q * (d + 1) + r :=
    ⟨n / (d + 1), n % (d + 1), Nat.mod_lt _ (by omega), (Nat.div_add_mod' n _).symm⟩
  have h := compulsory_containsTree (k := d + 2) (q := q) (r := r) (by omega) (by omega)
  simp only [Nat.add_sub_cancel, show d + 2 - 1 = d + 1 by omega] at h ⊢
  rw [h, Nat.add_le_add_iff_right, Nat.le_div_iff_mul_le (by omega)]
  have h1 := two_mul_choose_two (d + 1)
  have h2 := two_mul_choose_two r
  rw [Nat.add_sub_cancel] at h1
  have h3 : r * (r - 1) ≤ r * d := Nat.mul_le_mul_left _ (by omega)
  calc (q * (d + 1).choose 2 + r.choose 2) * 2
      = q * (2 * (d + 1).choose 2) + 2 * r.choose 2 := by ring
    _ ≤ q * ((d + 1) * d) + r * d := by rw [h1, h2]; omega
    _ = _ := by ring

/-- **Section 1** (`s1:comp-tree:equality`). The compulsory threshold of a tree of order `k` is
`⌊n (k - 2) / 2⌋ + 1` when `k - 1` divides `n`. -/
theorem compulsory_containsTree_of_dvd {k n : ℕ} (hk : 2 ≤ k) (h : k - 1 ∣ n) :
    compulsory (ContainsTree k) n = n * (k - 2) / 2 + 1 := by
  obtain ⟨q, rfl⟩ := h
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  have h := compulsory_containsTree (k := d + 2) (q := q) (r := 0) (by omega) (by omega)
  simp only [Nat.add_sub_cancel, show d + 2 - 1 = d + 1 by omega, Nat.add_zero,
    Nat.choose_zero_succ] at h ⊢
  have h1 := two_mul_choose_two (d + 1)
  rw [Nat.add_sub_cancel] at h1
  rw [mul_comm (d + 1) q, h]
  congr 1
  refine (Nat.div_eq_of_eq_mul_left (by omega) ?_).symm
  calc q * (d + 1) * d = q * ((d + 1) * d) := by ring
    _ = _ := by rw [← h1]; ring

/-- **Section 1** (`s1:comp-tree:counterexample`). On `4` points, `4` edges force a tree of order
`4`, while `⌊4 · 2 / 2⌋ + 1 = 5`. -/
theorem compulsory_containsTree_four : compulsory (ContainsTree 4) 4 = 4 := by
  have h := compulsory_containsTree (k := 4) (q := 1) (r := 1) (by omega) (by omega)
  simpa [Nat.choose_two_right] using h

/-- **Section 1** (`s1:comp-cycle`). The compulsory threshold of the presence of at least one cycle
is `n`. -/
theorem compulsory_cycle {n : ℕ} (hn : 1 ≤ n) :
    compulsory (fun _ G => ¬ G.IsAcyclic) n = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine compulsory_eq_succ (fun G hG h => ?_) ⟨SimpleGraph.pathGraph (m + 1), ?_, ?_⟩
  · have := h.ncard_edgeSet_add_one_le_card
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  · have := (SimpleGraph.isTree_pathGraph_add_one m).ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  · exact not_not.2 (SimpleGraph.isAcyclic_pathGraph _)

/-- **Section 1** (`s1:turan`), Turán's theorem [11]. The largest number of edges of a graph with
`n` points without a complete subgraph of order `k`. The paper gives this number as the compulsory
threshold, which is one more (`compulsory_complete`). -/
theorem extremalNumber_complete {k n : ℕ} (hk : 2 ≤ k) :
    (SimpleGraph.extremalNumber n (⊤ : SimpleGraph (Fin k)) : ℝ) =
      (k - 2 : ℝ) / (2 * (k - 1)) * (n ^ 2 - (n % (k - 1) : ℕ) ^ 2) + (n % (k - 1)).choose 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  have : Nontrivial (Fin (d + 2)) := Fin.nontrivial_iff_two_le.2 (by omega)
  have h1 := SimpleGraph.extremalNumber_top (n := n) (α := Fin (d + 2))
  have h2 := SimpleGraph.turanNumber_eq (n := n) (r := d + 1)
  rw [Fintype.card_fin, show d + 2 - 1 = d + 1 by omega] at h1
  rw [h1]
  change ((SimpleGraph.turanNumber n (d + 1) : ℕ) : ℝ) = _
  rw [h2, show d + 2 - 1 = d + 1 by omega, Nat.add_sub_cancel]
  have hle : (n % (d + 1)) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.mod_le _ _) 2
  have hdvd : 2 * (d + 1) ∣ (n ^ 2 - (n % (d + 1)) ^ 2) * d := by
    obtain ⟨c, hc⟩ := (Nat.even_mul_succ_self d).two_dvd
    refine ⟨n / (d + 1) * (n / (d + 1)) * c + n / (d + 1) * (n % (d + 1)) * d, ?_⟩
    have h3 : n ^ 2 - (n % (d + 1)) ^ 2 =
        (d + 1) * (n / (d + 1)) * ((d + 1) * (n / (d + 1)) + 2 * (n % (d + 1))) := by
      refine Nat.sub_eq_of_eq_add ?_
      nth_rewrite 1 [← Nat.div_add_mod n (d + 1)]
      ring
    rw [h3]
    calc _ = (d + 1) * (n / (d + 1) * (n / (d + 1))) * (d * (d + 1)) +
          2 * (d + 1) * (n / (d + 1) * (n % (d + 1)) * d) := by ring
      _ = _ := by rw [hc]; ring
  rw [Nat.cast_add, Nat.cast_div hdvd (by positivity)]
  push_cast [Nat.cast_sub hle]
  have h4 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [show (d : ℝ) + 2 - 2 = d by ring, show (d : ℝ) + 2 - 1 = d + 1 by ring]
  ring

/-- The compulsory threshold of a graph `H` with at least one edge is one more than the largest
number of edges of a graph without `H`. -/
theorem compulsory_isContained {W : Type*} {H : SimpleGraph W} (hH : H ≠ ⊥) (n : ℕ) :
    compulsory (fun _ G => H.IsContained G) n = SimpleGraph.extremalNumber n H + 1 := by
  classical
  refine compulsory_eq_succ (fun G hG => ?_) ?_
  · refine SimpleGraph.IsContained.of_extremalNumber_lt_card_edgeFinset ?_
    rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset] at hG
    rwa [Fintype.card_fin]
  · obtain ⟨G, _, hG⟩ := SimpleGraph.exists_isExtremal_free (V := Fin n) hH
    have h1 := SimpleGraph.card_edgeFinset_of_isExtremal_free hG
    rw [Fintype.card_fin] at h1
    refine ⟨G, ?_, hG.prop⟩
    rw [← h1, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

/-- **Section 1** (`s1:turan:compulsory`). The compulsory threshold of a complete subgraph of order
`k` is one more than Turán's number. The paper prints Turán's number itself; but for `k = 3` and
`n = 4`, for instance, it is `4`, and a cycle of order `4` contains no triangle. -/
theorem compulsory_complete {k n : ℕ} (hk : 2 ≤ k) :
    compulsory (fun _ G => (⊤ : SimpleGraph (Fin k)).IsContained G) n =
      SimpleGraph.extremalNumber n (⊤ : SimpleGraph (Fin k)) + 1 := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  exact compulsory_isContained top_ne_bot n

/-- A saturated even graph of type `(a, b)`, `a, b ≥ 1`, has an edge. -/
theorem Section1.completeBipartiteGraph_ne_bot {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    completeBipartiteGraph (Fin a) (Fin b) ≠ ⊥ := by
  intro h
  have h1 : (completeBipartiteGraph (Fin a) (Fin b)).Adj (.inl ⟨0, ha⟩) (.inr ⟨0, hb⟩) := by simp
  rw [h] at h1
  exact h1

/-- **Section 1** (`s1:kst`). The compulsory threshold of a saturated even subgraph of type `(a, a)`
is of an order of magnitude not greater than `n^{2 - 1/a}`. -/
theorem compulsory_even_le {a : ℕ} (ha : 1 ≤ a) : ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    (compulsory (fun _ G => (completeBipartiteGraph (Fin a) (Fin a)).IsContained G) n : ℝ) ≤
      C * (n : ℝ) ^ (2 - 1 / (a : ℝ)) := by
  obtain ⟨C, hC⟩ := External.KovariSosTuran1954.extremalNumber_le ha
  refine ⟨C + 1, fun n hn => ?_⟩
  rw [compulsory_isContained (completeBipartiteGraph_ne_bot ha ha), add_mul, one_mul]
  push_cast
  refine add_le_add (hC n) (Real.one_le_rpow (by exact_mod_cast hn) ?_)
  have : 1 / (a : ℝ) ≤ 1 :=
    (div_le_one (by exact_mod_cast ha)).2 (by exact_mod_cast ha)
  linarith

/-- Some graph has a value of `X` that is at most the mean of `X`. -/
theorem Section1.exists_le_mean {n N : ℕ} (h : N ≤ n.choose 2) (X : SimpleGraph (Fin n) → ℝ) :
    ∃ G ∈ graphs n N, X G ≤ mean n N X := by
  have h0 := card_graphs_pos h
  have h0' : (0 : ℝ) < (graphs n N).card := by exact_mod_cast h0
  refine Finset.exists_le_of_sum_le (Finset.card_pos.1 h0) ?_
  rw [Finset.sum_const, nsmul_eq_mul, mean, mul_div_cancel₀ _ h0'.ne']

/-- If one edge of every subgraph of `G` from the class is deleted, what remains does not contain an
element of the class. -/
theorem exists_not_containsSome {k l : ℕ} {B : Set (SimpleGraph (Fin k))}
    (hB : IsBalancedClass l B) (hl : 0 < l) {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ G' : SimpleGraph (Fin n), ¬ ContainsSome B n G' ∧
      G.edgeSet.ncard ≤ G'.edgeSet.ncard + copies B G := by
  classical
  let A : Set G.Subgraph := {S | ∃ H ∈ B, Nonempty (S.coe ≃g H)}
  have hne : ∀ S : A, S.1.edgeSet.Nonempty := by
    rintro ⟨S, H, hH, ⟨φ⟩⟩
    have h1 : S.edgeSet.ncard = l := by
      rw [← ncard_edgeSet_subgraph_coe, ← hB.edges H hH, ← Nat.card_coe_set_eq,
        ← Nat.card_coe_set_eq]
      exact Nat.card_congr φ.mapEdgeSet
    exact (Set.ncard_pos (Set.toFinite _)).1 (show 0 < S.edgeSet.ncard by omega)
  let D : Set (Sym2 (Fin n)) := (fun S : A => (hne S).some) '' Set.univ
  have hD : D.ncard ≤ copies B G := by
    refine (Set.ncard_image_le (Set.toFinite _)).trans_eq ?_
    rw [Set.ncard_univ, Nat.card_coe_set_eq]
    rfl
  refine ⟨G.deleteEdges D, ?_, ?_⟩
  · rintro ⟨H, hH, h⟩
    obtain ⟨S, ⟨φ⟩⟩ := h.exists_iso_subgraph
    let S' : G.Subgraph :=
      { verts := S.verts
        Adj := S.Adj
        adj_sub := fun h => (SimpleGraph.deleteEdges_le D) (S.adj_sub h)
        edge_vert := S.edge_vert
        symm := S.symm }
    have hS' : S' ∈ A := ⟨H, hH, ⟨φ.symm⟩⟩
    have h1 : (hne ⟨S', hS'⟩).some ∈ S.edgeSet := (hne ⟨S', hS'⟩).some_mem
    have h2 := S.edgeSet_subset h1
    rw [SimpleGraph.edgeSet_deleteEdges] at h2
    exact h2.2 ⟨⟨S', hS'⟩, trivial, rfl⟩
  · rw [SimpleGraph.edgeSet_deleteEdges]
    exact (Set.ncard_le_ncard_sdiff_add_ncard _ D (Set.toFinite _)).trans
      (Nat.add_le_add_left hD _)

/-- **Section 1** (`s1:greater`). For every class of Theorem 1 with `k ≥ 3` the compulsory threshold
is of greater order of magnitude than the threshold of the random graph. A random graph with
`N ~ K n^{2 - k/l}` edges has in the mean a bounded number of subgraphs from the class: we choose a
graph with at most this number of them and delete one edge of each. -/
theorem compulsory_greater {k l : ℕ} {B : Set (SimpleGraph (Fin k))} (hk : 3 ≤ k)
    (hB : IsBalancedClass l B) :
    Tendsto (fun n : ℕ => (compulsory (ContainsSome B) n : ℝ) / (n : ℝ) ^ (2 - (k : ℝ) / l))
      atTop atTop := by
  have hl : 0 < l := by have := hB.le_edges; omega
  have hθ := hB.exponent_pos hk
  have hθ2 : 2 - (k : ℝ) / l < 2 := by
    have : (0 : ℝ) < k / l := by
      have : (0 : ℝ) < l := by exact_mod_cast hl
      have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      positivity
    linarith
  set θ : ℝ := 2 - (k : ℝ) / l with hθdef
  have hθlim : Tendsto (fun n : ℕ => (n : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun K' => ?_
  -- it is enough to consider a constant `K ≥ 1`
  set K : ℝ := max K' 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  -- the bound of the mean number of subgraphs from the class
  set A : ℝ := labelledCount B * 4 ^ l * (2 * K + 1) ^ l with hA
  have hA0 : 0 ≤ A := by positivity
  have hsmall : ∀ᶠ n : ℕ in atTop, 2 * K * (n : ℝ) ^ θ + 1 ≤ (n.choose 2 : ℝ) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (θ - 2)) atTop (𝓝 0) := by
      have h2 := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 - θ)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [neg_sub, Function.comp_def] using h2
    filter_upwards [h1.eventually_le_const (by positivity : (0 : ℝ) < 1 / (16 * K)),
      eventually_ge_atTop 3] with n h2 hn
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h3 : (n : ℝ) ^ θ = (n : ℝ) ^ (θ - 2) * (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn0]
      congr 1
      push_cast; ring
    have h4 : 2 * K * (n : ℝ) ^ θ ≤ (n : ℝ) ^ 2 / 8 := by
      rw [h3]
      calc 2 * K * ((n : ℝ) ^ (θ - 2) * (n : ℝ) ^ 2)
          ≤ 2 * K * (1 / (16 * K) * (n : ℝ) ^ 2) := by gcongr
        _ = _ := by field_simp; ring
    rw [Nat.cast_choose_two]
    nlinarith
  filter_upwards [hsmall, hθlim.eventually_ge_atTop (max A 1), eventually_gt_atTop 0]
    with n h1 h2 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hy1 : 1 ≤ (n : ℝ) ^ θ := (le_max_right _ _).trans h2
  have hyA : A ≤ (n : ℝ) ^ θ := (le_max_left _ _).trans h2
  have hy0 : 0 < (n : ℝ) ^ θ := by linarith
  -- a random graph with `N ~ 2 K n^θ` edges
  set N : ℕ := ⌈2 * K * (n : ℝ) ^ θ⌉₊ with hN
  have hN1 : 2 * K * (n : ℝ) ^ θ ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < 2 * K * (n : ℝ) ^ θ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNM : N ≤ n.choose 2 := by exact_mod_cast hN2.le.trans h1
  obtain ⟨G, hG, hGc⟩ := exists_le_mean hNM fun G => (copies B G : ℝ)
  have h3 : (copies B G : ℝ) ≤ A := by
    refine hGc.trans ((mean_copies_le (by omega) hB hn hNM).trans ?_)
    rw [order_eq_pow _ hn hl, ← hθdef, hA]
    have h4 : N / (n : ℝ) ^ θ ≤ 2 * K + 1 := by
      rw [div_le_iff₀ hy0]; linarith
    gcongr
  obtain ⟨G', hG', h4⟩ := exists_not_containsSome hB hl G
  have h5 := lt_compulsory (P := ContainsSome B) hG'
  rw [mem_graphs.1 hG] at h4
  have h6 : (N : ℝ) ≤ compulsory (ContainsSome B) n + copies B G := by
    exact_mod_cast h4.trans (Nat.add_le_add_right h5.le _)
  refine (le_max_left K' 1).trans ?_
  rw [← hK, le_div_iff₀ hy0]
  nlinarith

/-- **Section 1** (`s1:greater:tree`). For trees of order `k ≥ 3` the compulsory threshold is of
greater order of magnitude than the threshold of Corollary 1. -/
theorem compulsory_greater_tree {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ => (compulsory (ContainsTree k) n : ℝ) /
      (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) atTop atTop := by
  have h := compulsory_greater hk (isBalancedClass_isTree (by omega))
  rw [exponent_tree (by omega)] at h
  exact h

/-- **Section 1** (`s1:greater:complete`). For complete subgraphs of order `k ≥ 3` the compulsory
threshold is of greater order of magnitude than the threshold of Corollary 4. -/
theorem compulsory_greater_complete {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ =>
      (compulsory (fun _ G => (⊤ : SimpleGraph (Fin k)).IsContained G) n : ℝ) /
        (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ)))) atTop atTop := by
  have h := compulsory_greater hk (isBalancedClass_top (by omega))
  rw [exponent_complete (by omega), show ContainsSome {(⊤ : SimpleGraph (Fin k))} = fun n G =>
    (⊤ : SimpleGraph (Fin k)).IsContained G from
      funext fun _ => funext fun G => propext (containsSome_singleton _ _ G)] at h
  exact h

/-- **Section 1** (`s1:greater:even`). For saturated even subgraphs of type `(a, a)`, `a ≥ 2`, the
compulsory threshold is of greater order of magnitude than the threshold of Corollary 5. -/
theorem compulsory_greater_even {a : ℕ} (ha : 2 ≤ a) :
    Tendsto (fun n : ℕ =>
      (compulsory (fun _ G => (completeBipartiteGraph (Fin a) (Fin a)).IsContained G) n : ℝ) /
        (n : ℝ) ^ (2 - (a + a : ℝ) / (a * a))) atTop atTop := by
  have h := compulsory_greater (by omega) (isBalancedClass_even (a := a) (b := a) (by omega)
    (by omega))
  rw [show ContainsSome {evenGraph a a} = fun n G =>
    (completeBipartiteGraph (Fin a) (Fin a)).IsContained G from
      funext fun _ => funext fun G => propext (containsSome_even a a _ G)] at h
  push_cast at h
  exact h

/-- `(M X)² ≤ M(X²) P(X > 0)` for a number `X` of objects. -/
theorem Section1.mean_sq_le_mean_sq_mul_prob {n N : ℕ} (X : SimpleGraph (Fin n) → ℕ) :
    mean n N (fun G => (X G : ℝ)) ^ 2 ≤
      mean n N (fun G => (X G : ℝ) ^ 2) * prob n N fun G => 0 < X G := by
  classical
  rw [prob_eq_mean]
  simp only [mean]
  rw [div_pow, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h := Finset.sum_mul_sq_le_sq_mul_sq (graphs n N) (fun G => (X G : ℝ))
    (fun G => if 0 < X G then 1 else 0)
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · congr 1
    refine Finset.sum_congr rfl fun G _ => ?_
    rcases Nat.eq_zero_or_pos (X G) with h | h <;> simp [h]
  · congr 1
    exact Finset.sum_congr rfl fun G _ => by split_ifs <;> simp

/-- **Section 1** (`s1:greater:cycle`). For the presence of at least one cycle, which is not a class
of Theorem 1, the two thresholds have the same order of magnitude, while the paper asserts that the
compulsory thresholds are of greater order in all its examples: the compulsory threshold is `n`, and
a random graph with `N ~ c n` edges, for every `c > 0`, contains a cycle with a probability that
does not tend to `0`. The number of the triangles has a mean and a second moment that remain between
positive bounds, by (1.2) and (1.3). -/
theorem compulsory_cycle_same_order {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    0 < liminf (fun n => prob n (N n) fun G => ¬ G.IsAcyclic) atTop := by
  have hB : IsBalancedClass 3 {SimpleGraph.cycleGraph 3} := isBalancedClass_singleton
    (connected_cycleGraph le_rfl) (isBalanced_cycleGraph le_rfl) (ncard_edgeSet_cycleGraph le_rfl)
  set B : Set (SimpleGraph (Fin 3)) := {SimpleGraph.cycleGraph 3} with hBdef
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hadm : Admissible N := by
    filter_upwards [hN.eventually_le_const (by linarith : c < c + 1),
      hnat.eventually_ge_atTop (2 * c + 3), eventually_gt_atTop 0] with n h1 h2 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn'] at h1
    have h3 : (N n : ℝ) ≤ n.choose 2 := by rw [Nat.cast_choose_two]; nlinarith
    exact_mod_cast h3
  have hlim : Tendsto N atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
    refine (hN.pos_mul_atTop hc hnat).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  obtain ⟨L, hL, hE⟩ := mean_copies_order (by omega) hB hadm hlim
  obtain ⟨C, hC⟩ := equation1_3_edges (by omega) hB
  -- the bounds of the mean and of the second moment
  set m₀ : ℝ := L * (c / 2) ^ 3 with hm₀
  set m₁ : ℝ := 4 * L * (2 * c) ^ 3 with hm₁
  set V : ℝ := m₁ + m₁ ^ 2 +
    |C| * (((2 * c) ^ 3) ^ 2 * ∑ r ∈ Finset.Icc 1 3, (2 / c) ^ r) + 1 with hV
  have hV0 : 0 < V := by positivity
  have key : ∀ᶠ n in atTop, m₀ ^ 2 / V ≤ prob n (N n) fun G => ¬ G.IsAcyclic := by
    filter_upwards [hE, hadm, hlim.eventually_ge_atTop (2 * 3), eventually_gt_atTop 0,
      hN.eventually_const_le (by linarith : c / 2 < c),
      hN.eventually_le_const (by linarith : c < 2 * c)] with n hE hNn hNl hn hc1 hc2
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hexp : (2 : ℝ) - (3 : ℕ) / (3 : ℕ) = 1 := by norm_num
    have h1 := (abs_le.1 (hC n (N n) hn hNl hNn)).2
    rw [order_eq_pow _ hn (by omega)] at h1
    simp only [hexp, Real.rpow_one] at hE h1
    set E := mean n (N n) fun G => (copies B G : ℝ)
    have hE1 : m₀ ≤ E := le_trans (by rw [hm₀]; gcongr) hE.1
    have hE2 : E ≤ m₁ := hE.2.trans (by rw [hm₁]; gcongr)
    have hE0 : 0 ≤ E := le_trans (by positivity) hE1
    have h2 := disjointPairs_term_le hB hNl hNn
    have h3 : C * (((N n / n : ℝ) ^ 3) ^ 2 * ∑ r ∈ Finset.Icc 1 3, ((n : ℝ) / N n) ^ r) ≤
        |C| * (((2 * c) ^ 3) ^ 2 * ∑ r ∈ Finset.Icc 1 3, (2 / c) ^ r) := by
      have h4 : (n : ℝ) / N n ≤ 2 / c := by
        rw [← inv_div, ← inv_div c 2]
        exact inv_anti₀ (by positivity) hc1
      calc _ ≤ |C| * (((N n / n : ℝ) ^ 3) ^ 2 * ∑ r ∈ Finset.Icc 1 3, ((n : ℝ) / N n) ^ r) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ _ := by gcongr
    have h4 : mean n (N n) (fun G => (copies B G : ℝ) ^ 2) ≤ V := by
      have h5 : E ^ 2 ≤ m₁ ^ 2 := by gcongr
      linarith
    have h5 := mean_sq_le_mean_sq_mul_prob (n := n) (N := N n) fun G => copies B G
    have h6 : prob n (N n) (fun G => 0 < copies B G) ≤ prob n (N n) fun G => ¬ G.IsAcyclic := by
      refine prob_mono fun G _ hG hac => ?_
      have := (containsSome_iff_copies_pos B G).2 hG
      rw [hBdef, containsSome_singleton] at this
      exact SimpleGraph.isAcyclic_iff_free_cycleGraph.1 hac 3 le_rfl this
    rw [div_le_iff₀ hV0]
    calc m₀ ^ 2 ≤ E ^ 2 := by gcongr
      _ ≤ V * prob n (N n) fun G => 0 < copies B G :=
          h5.trans (mul_le_mul_of_nonneg_right h4 (prob_nonneg _))
      _ ≤ V * prob n (N n) fun G => ¬ G.IsAcyclic := by gcongr
      _ = _ := mul_comm _ _
  refine lt_of_lt_of_le (by positivity : 0 < m₀ ^ 2 / V) (le_liminf_of_le ?_ key)
  exact IsCoboundedUnder.of_frequently_le (a := 1) (Frequently.of_forall fun n => prob_le_one _)

end Erdos1960
