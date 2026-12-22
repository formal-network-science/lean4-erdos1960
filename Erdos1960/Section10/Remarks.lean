module

public import Erdos1960.External.Dirac.TopologicalK4
public import Erdos1960.Section1.Corollaries
public import Erdos1960.Section10.CrossingDiagonals
public import Erdos1960.Section10.IndependentSets
public import Erdos1960.Section10.OddCycles
public import Erdos1960.Section10.Unicyclic
public import Erdos1960.Section4.Theorem4a
public import Erdos1960.Section5.Theorem5d
public import Erdos1960.Section8.Theorem8b
public import Erdos1960.Section9.Theorem9b
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! # Section 10: remarks

The complementary graph, the independent points and the chromatic number of `Γ_{n,N}`, and the
appearance of a topological complete graph of order `4`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Remarks

variable {c : ℝ} {N : ℕ → ℕ}

/-- A property that follows from an almost sure one is almost sure. -/
private theorem tendsto_one_of_imp {A B : ∀ n, SimpleGraph (Fin n) → Prop}
    (hA : Tendsto (fun n => prob n (N n) (A n)) atTop (𝓝 1))
    (h : ∀ᶠ n in atTop, ∀ G ∈ graphs n (N n), A n G → B n G) :
    Tendsto (fun n => prob n (N n) (B n)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds
    (h.mono fun _ h => prob_mono h) (Eventually.of_forall fun _ => prob_le_one _)

/-- A property has a probability that tends to `0` when its negation is almost sure. -/
private theorem tendsto_zero_iff_not {A : ∀ n, SimpleGraph (Fin n) → Prop} (hN : Admissible N) :
    Tendsto (fun n => prob n (N n) (A n)) atTop (𝓝 0) ↔
      Tendsto (fun n => prob n (N n) fun G => ¬ A n G) atTop (𝓝 1) := by
  have h : (fun n => prob n (N n) fun G => ¬ A n G) =ᶠ[atTop] fun n => 1 - prob n (N n) (A n) := by
    filter_upwards [hN] with n hn using prob_not hn _
  rw [tendsto_congr' h]
  refine ⟨fun h => by simpa using h.const_sub 1, fun h => ?_⟩
  simpa using h.const_sub 1

/-- The complementary graph of a graph with `N` edges has `binom(n, 2) - N` edges. -/
private theorem ncard_edgeSet_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    Gᶜ.edgeSet.ncard = n.choose 2 - G.edgeSet.ncard := by
  have h1 : Gᶜ.edgeSet = (pairs n : Set (Sym2 (Fin n))) \ G.edgeSet := by
    ext e
    induction e with
    | _ a b => simp [mem_pairs]
  rw [h1, Set.ncard_sdiff (edgeSet_subset_pairs G), Set.ncard_coe_finset, card_pairs]

/-- **Section 10** (`s10:compl`). `Γ_{n, binom(n,2) - N}` is the complementary graph of
`Γ_{n,N}`. -/
theorem prob_compl {n N : ℕ} (h : N ≤ n.choose 2) (A : SimpleGraph (Fin n) → Prop) :
    prob n (n.choose 2 - N) A = prob n N fun G => A Gᶜ := by
  classical
  rw [prob, prob, card_graphs, card_graphs, Nat.choose_symm h]
  congr 2
  refine Finset.card_nbij' compl compl (fun G hG => ?_) (fun G hG => ?_)
    (fun G _ => compl_compl G) fun G _ => compl_compl G
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hG)
    rw [mem_graphs] at h1
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_graphs.2 ?_, ?_⟩)
    · rw [ncard_edgeSet_compl, h1]
      omega
    · rwa [compl_compl]
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hG)
    rw [mem_graphs] at h1
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_graphs.2 ?_, h2⟩)
    rw [ncard_edgeSet_compl, h1]

/-- The greatest component of a graph is not smaller than the one of a graph contained in it. -/
private theorem greatestComponent_le_of_le {n : ℕ} {G H : SimpleGraph (Fin n)} (h : G ≤ H) :
    greatestComponent G ≤ greatestComponent H := by
  rcases isEmpty_or_nonempty G.ConnectedComponent with h0 | h0
  · simp [greatestComponent]
  refine ciSup_le fun C => ?_
  induction C using SimpleGraph.ConnectedComponent.ind with
  | _ v =>
    refine le_trans (Set.ncard_le_ncard (fun w hw => ?_) (Set.toFinite _))
      (le_ciSup (f := fun C : H.ConnectedComponent => C.supp.ncard) (Set.finite_range _).bddAbove
        (H.connectedComponentMk v))
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hw ⊢
    exact hw.mono h

/-- The numbers of edges of the complementary graphs, when `N(n) = binom(n, 2) - cn + o(n)`. -/
private theorem compl_edges (hc : 0 < c)
    (h : Tendsto (fun n => ((n.choose 2 : ℝ) - N n) / n) atTop (𝓝 c)) :
    Admissible N ∧ Tendsto (fun n => ((n.choose 2 - N n : ℕ) : ℝ) / n) atTop (𝓝 c) := by
  have h1 : Admissible N := by
    filter_upwards [h.eventually_const_lt hc, eventually_gt_atTop 0] with n hn hn0
    have h2 : (0 : ℝ) < n := by exact_mod_cast hn0
    have h3 := (div_pos_iff_of_pos_right h2).1 hn
    exact_mod_cast (sub_pos.1 h3).le
  refine ⟨h1, h.congr' ?_⟩
  filter_upwards [h1] with n hn
  rw [Nat.cast_sub hn]

/-- Almost sure properties of `Γ_{n, binom(n,2) - N}` are almost sure properties of the
complementary graph of `Γ_{n,N}`. -/
private theorem tendsto_compl {A : ∀ n, SimpleGraph (Fin n) → Prop} {l : Filter ℝ}
    (hN : Admissible N) (h : Tendsto (fun n => prob n (n.choose 2 - N n) (A n)) atTop l) :
    Tendsto (fun n => prob n (N n) fun G => A n Gᶜ) atTop l := by
  refine h.congr' ?_
  filter_upwards [hN] with n hn using prob_compl hn _

/-- **Section 10** (`s10:missing-giant`). If `N(n) < binom(n, 2) - cn` with `c > 1/2`, the
complementary graph of `Γ_{n,N(n)}` contains a connected graph of order at least `~ G(c) n`. -/
theorem missing_giant (hc : 1 / 2 < c) (h : ∀ᶠ n in atTop, (N n : ℝ) + c * n ≤ n.choose 2) {η : ℝ}
    (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => giant c - η < (greatestComponent Gᶜ : ℝ) / n) atTop
      (𝓝 1) := by
  have hc0 : 0 < c := by linarith
  have hadm : Admissible N := by
    filter_upwards [h] with n hn
    have h1 : (0 : ℝ) ≤ c * n := by positivity
    exact_mod_cast (by linarith : (N n : ℝ) ≤ n.choose 2)
  have h1 := theorem9b (N := fun n => ⌈c * n⌉₊) hc
    ((tendsto_nat_ceil_mul_div_atTop hc0.le).comp tendsto_natCast_atTop_atTop) hη
  refine tendsto_compl (A := fun n G => giant c - η < (greatestComponent G : ℝ) / n) hadm ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => prob_le_one _)
  filter_upwards [h, hadm] with n hn hn'
  have h2 : ⌈c * n⌉₊ ≤ n.choose 2 - N n := by
    refine Nat.ceil_le.2 ?_
    rw [Nat.cast_sub hn']
    linarith
  refine (prob_mono fun G _ hG => ?_).trans (prob_mono_edges h2 (Nat.sub_le _ _) ?_)
  · linarith [(abs_lt.1 hG).1]
  · intro G H hGH hG
    refine hG.trans_le (div_le_div_of_nonneg_right ?_ n.cast_nonneg)
    exact_mod_cast greatestComponent_le_of_le hGH

/-- **Section 10** (`s10:missing-giant:size`). If `N(n) = binom(n, 2) - cn + o(n)` with `c > 1/2`,
the greatest connected graph contained in the complementary graph of `Γ_{n,N(n)}` is of order
`~ G(c) n`. -/
theorem missing_giant_size (hc : 1 / 2 < c)
    (h : Tendsto (fun n => ((n.choose 2 : ℝ) - N n) / n) atTop (𝓝 c)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => |(greatestComponent Gᶜ : ℝ) / n - giant c| < η) atTop
      (𝓝 1) := by
  obtain ⟨h1, h2⟩ := compl_edges (by linarith) h
  exact tendsto_compl (A := fun n G => |(greatestComponent G : ℝ) / n - giant c| < η) h1
    (theorem9b hc h2 hη)

/-- **Section 10** (`s10:no-missing-giant`). If `N(n) = binom(n, 2) - cn + o(n)` with `0 < c < 1/2`,
this missing "giant" disappears. -/
theorem no_missing_giant (hc : 0 < c) (hc' : c < 1 / 2)
    (h : Tendsto (fun n => ((n.choose 2 : ℝ) - N n) / n) atTop (𝓝 c)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => (greatestComponent Gᶜ : ℝ) / n < η) atTop (𝓝 1) := by
  obtain ⟨h1, h2⟩ := compl_edges hc h
  refine tendsto_compl (A := fun n G => (greatestComponent G : ℝ) / n < η) h1 ?_
  refine tendsto_one_of_imp (greatestComponent_subcritical hc hc' h2 one_pos) ?_
  have h3 : Tendsto (fun n : ℕ => (1 / alpha c + 1) * (Real.log n / n)) atTop (𝓝 0) := by
    have h4 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (1 / alpha c + 1)
    rw [mul_zero] at h4
    exact h4
  filter_upwards [h3.eventually_lt_const hη, eventually_gt_atTop 1] with n hn hn1 G _ hG
  have h4 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
  have h5 : (greatestComponent G : ℝ) / Real.log n < 1 / alpha c + 1 := by
    linarith [(abs_lt.1 hG).2]
  rw [div_lt_iff₀ h4] at h5
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right h5.le n.cast_nonneg) ?_
  rwa [mul_div_assoc]

/-- **Section 10** (`s10:indep:clique`). A set of points is independent in a graph exactly when it
forms a complete subgraph of the complementary graph. -/
theorem isNIndepSet_iff_isContained_compl {n k : ℕ} (G : SimpleGraph (Fin n)) :
    (∃ s, G.IsNIndepSet k s) ↔ (⊤ : SimpleGraph (Fin k)).IsContained Gᶜ := by
  rw [← SimpleGraph.completeGraph_eq_top, ← SimpleGraph.not_cliqueFree_iff_top_isContained,
    SimpleGraph.CliqueFree]
  push Not
  exact exists_congr fun s => G.isNClique_compl.symm

/-- A graph contains the complete graph of order `2` exactly when it has an edge. -/
private theorem top_two_isContained_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    (⊤ : SimpleGraph (Fin 2)).IsContained G ↔ G.edgeSet.ncard ≠ 0 := by
  rw [← Nat.pos_iff_ne_zero, Set.ncard_pos (Set.toFinite _)]
  constructor
  · rintro ⟨f⟩
    exact ⟨s(f 0, f 1), f.toHom.map_adj (by simp)⟩
  · rintro ⟨e, he⟩
    induction e with
    | _ a b =>
      have h1 : ¬ G.CliqueFree 2 := fun h => by
        rw [SimpleGraph.cliqueFree_two] at h
        rw [h] at he
        exact he
      exact (SimpleGraph.not_cliqueFree_iff_top_isContained 2).1 h1

/-- **Section 10** (`s10:indep:none`). There are almost surely no `k` independent points in
`Γ_{n,N(n)}` if `N(n) = binom(n, 2) - o(n^{2(1 - 1/(k-1))})`. -/
theorem tendsto_prob_indep_zero {k : ℕ} (hk : 2 ≤ k) (hN : Admissible N)
    (h : (fun n => (n.choose 2 : ℝ) - N n) =o[atTop] fun n : ℕ =>
      (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ)))) :
    Tendsto (fun n => prob n (N n) fun G => ∃ s, G.IsNIndepSet k s) atTop (𝓝 0) := by
  simp only [isNIndepSet_iff_isContained_compl]
  refine tendsto_compl (A := fun n G => (⊤ : SimpleGraph (Fin k)).IsContained G) hN ?_
  have h1 : Tendsto (fun n => ((n.choose 2 - N n : ℕ) : ℝ) /
      (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ)))) atTop (𝓝 0) := by
    refine h.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [hN] with n hn
    rw [Nat.cast_sub hn]
  rcases hk.eq_or_lt with rfl | hk3
  · have h2 : ∀ᶠ n in atTop, n.choose 2 - N n = 0 := by
      filter_upwards [h1.eventually_lt_const one_pos] with n hn
      norm_num at hn
      exact_mod_cast hn
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h2] with n hn
    rw [hn, ← prob_false (n := n) (N := 0)]
    refine prob_congr fun G hG => ?_
    simp [top_two_isContained_iff, mem_graphs.1 hG]
  · exact (corollary4 hk3).zero _ (Eventually.of_forall fun n => Nat.sub_le _ _) h1

/-- **Section 10** (`s10:indep:some`). There are almost surely `k` independent points in
`Γ_{n,N(n)}` if `N(n) = binom(n, 2) - ω_n n^{2(1 - 1/(k-1))}`, where `ω_n` tends arbitrarily slowly
to infinity. -/
theorem tendsto_prob_indep_one {k : ℕ} (hk : 2 ≤ k)
    (h : Tendsto (fun n => ((n.choose 2 : ℝ) - N n) / (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ)))) atTop
      atTop) :
    Tendsto (fun n => prob n (N n) fun G => ∃ s, G.IsNIndepSet k s) atTop (𝓝 1) := by
  have hN : ∀ᶠ n in atTop, N n < n.choose 2 := by
    filter_upwards [h.eventually_gt_atTop 0] with n hn
    have h2 : (0 : ℝ) ≤ (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ))) := by positivity
    by_contra hle
    have h3 : (n.choose 2 : ℝ) ≤ N n := by exact_mod_cast not_lt.1 hle
    exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg (by linarith) h2)
  have hadm : Admissible N := hN.mono fun n hn => hn.le
  simp only [isNIndepSet_iff_isContained_compl]
  refine tendsto_compl (A := fun n G => (⊤ : SimpleGraph (Fin k)).IsContained G) hadm ?_
  rcases hk.eq_or_lt with rfl | hk3
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN] with n hn
    rw [← prob_true (n := n) (N := n.choose 2 - N n) (Nat.sub_le _ _)]
    refine prob_congr fun G hG => ?_
    simp only [top_two_isContained_iff, mem_graphs.1 hG, true_iff]
    omega
  · refine (corollary4 hk3).one _ (Eventually.of_forall fun n => Nat.sub_le _ _) (h.congr' ?_)
    filter_upwards [hadm] with n hn
    rw [Nat.cast_sub hn]

/-- **Section 10** (`s10:chrom:forest`). If `N = o(n)`, `N ≥ 1`, almost surely the chromatic number
of `Γ_{n,N}` is `2`. -/
theorem tendsto_prob_chromaticNumber_two (h1 : ∀ᶠ n in atTop, 1 ≤ N n)
    (h : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ)) :
    Tendsto (fun n => prob n (N n) fun G => G.chromaticNumber = 2) atTop (𝓝 1) := by
  refine tendsto_one_of_imp (theorem4a h) ?_
  filter_upwards [h1] with n hn G hG hA
  refine le_antisymm hA.colorable_two.chromaticNumber_le ?_
  obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).1 (hn.trans_eq (mem_graphs.1 hG).symm)
  induction e with
  | _ a b => exact SimpleGraph.two_le_chromaticNumber_of_adj he

/-- **Section 10** (`s10:chrom:unicyclic`). The chromatic number of a connected graph having an
equal number of points and edges is `2` or `3` according to whether the only cycle contained in it
is of even or odd order. The paper does not say "connected", which is needed: the complete graph of
order `4` with two isolated points has `6` points, `6` edges and the chromatic number `4`. -/
theorem chromaticNumber_unicyclic {k j : ℕ} {G : SimpleGraph (Fin k)} (hG : G.Connected)
    (he : G.edgeSet.ncard = k) (hj : 3 ≤ j) (hc : (SimpleGraph.cycleGraph j).IsContained G) :
    G.chromaticNumber = if Even j then 2 else 3 := by
  obtain ⟨v, p, hp, rfl⟩ := (SimpleGraph.cycleGraph_isContained_iff (by omega)).1 hc
  have he' : G.edgeSet.ncard = Nat.card (Fin k) := by rw [he, Nat.card_fin]
  split_ifs with h
  · refine le_antisymm (colorable_two_of_even hG he' hp h).chromaticNumber_le ?_
    cases p with
    | nil => exact absurd hj (by simp)
    | cons hadj _ => exact SimpleGraph.two_le_chromaticNumber_of_adj hadj
  · exact le_antisymm (colorable_three hG he').chromaticNumber_le
      (p.three_le_chromaticNumber_of_odd_loop (Nat.not_even_iff_odd.1 h))

/-- The points of a graph of which every component is a tree or has as many edges as points can be
coloured by `3` colours. -/
private theorem colorable_three_of_components {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : ∀ C : G.ConnectedComponent, (G.induce C.supp).IsTree ∨ edgesOf C = C.supp.ncard) :
    G.Colorable 3 := by
  refine SimpleGraph.colorable_iff_forall_connectedComponent.2 fun C => ?_
  rcases h C with h1 | h1
  · exact h1.isAcyclic.colorable_two.mono (Nat.le_succ 2)
  let e := Finite.equivFin C
  let φ : C.toSimpleGraph ≃g C.toSimpleGraph.map e.toEmbedding := SimpleGraph.Iso.map e _
  have he : (C.toSimpleGraph.map e.toEmbedding).edgeSet.ncard = Nat.card C :=
    (ncard_edgeSet_eq_of_iso φ).symm.trans (h1.trans (Nat.card_coe_set_eq _).symm)
  have hcon := φ.connected_iff.1 C.connected_toSimpleGraph
  have : Nonempty (Fin (Nat.card C)) := hcon.nonempty
  obtain ⟨w, c, hc⟩ := SimpleGraph.exists_isCycle_of_card_le
    (G := C.toSimpleGraph.map e.toEmbedding) (by rw [he, Nat.card_fin])
  have h3 := hc.three_le_length
  have h2 := chromaticNumber_unicyclic hcon he h3
    ((SimpleGraph.cycleGraph_isContained_iff (by omega)).2 ⟨w, c, hc, rfl⟩)
  have h4 : (C.toSimpleGraph.map e.toEmbedding).chromaticNumber ≤ (3 : ℕ) := by
    rw [h2]
    split_ifs <;> norm_num
  exact (SimpleGraph.chromaticNumber_le_iff_colorable.1 h4).of_hom φ.toHom

/-- **Section 10** (`s10:chrom:subcritical`). For `N(n) ~ cn` with `0 < c < 1/2` almost surely the
chromatic number of `Γ_{n,N}` is at most `3`. -/
theorem tendsto_prob_chromaticNumber_le_three (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => G.chromaticNumber ≤ 3) atTop (𝓝 1) :=
  tendsto_one_of_imp (theorem5e hc hc' hN) <| Eventually.of_forall fun _ _ _ hG =>
    (colorable_three_of_components hG).chromaticNumber_le

/-- **Section 10** (`s10:chrom:odd`). `Γ_{n,N(n)}` contains for `N(n) ~ n/2` almost surely a cycle
of odd order.

The paper only says that this can be proved in the same way as Theorem 5b, whose proof applies the
sieve to the cycles. As in the proof of (5.7) here, it is applied to the cycles of bounded order, of
the orders `3, 5, …, 2m + 1`. Its mean
value tends to the sum of `1/2k` over these orders `k`, and by the sieve, with Lemma 1, the
probability that there is no such cycle tends to `e^{-λ}`, where `λ` is this sum. As `λ` is
arbitrarily large with `m`, the limit is arbitrarily small. -/
theorem tendsto_prob_odd_cycle (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => prob n (N n) fun G => ∃ k, 3 ≤ k ∧ Odd k ∧ 0 < cycleCount k G) atTop
      (𝓝 1) := by
  have h := (tendsto_zero_iff_not (admissible_of_tendsto_div hN)).1 (tendsto_prob_no_odd_cycle hN)
  simpa only [not_not] using h

/-- **Section 10** (`s10:chrom:critical`). For `N(n) ~ n/2` almost surely the chromatic number of
`Γ_{n,N}` is at least `3`. -/
theorem tendsto_prob_three_le_chromaticNumber
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => prob n (N n) fun G => 3 ≤ G.chromaticNumber) atTop (𝓝 1) := by
  refine tendsto_one_of_imp (tendsto_prob_odd_cycle hN) (Eventually.of_forall ?_)
  rintro n G - ⟨k, hk, hodd, hpos⟩
  obtain ⟨H, ⟨φ⟩⟩ := (Set.ncard_pos (Set.toFinite _)).1 hpos
  rw [← SimpleGraph.chromaticNumber_cycleGraph_of_odd k (by omega) hodd]
  exact SimpleGraph.chromaticNumber_mono_of_hom (H.hom.comp φ.toHom)

/-- **Section 10** (`s10:chrom:classes`). If the points of a graph can be coloured by `h` colours,
there are at least `n / h` independent points. -/
theorem exists_indepSet_of_colorable {n h : ℕ} {G : SimpleGraph (Fin n)} (hh : 0 < h)
    (hG : G.Colorable h) : ∃ s : Finset (Fin n), G.IsIndepSet s ∧ (n : ℝ) / h ≤ s.card :=
  exists_indepSet_card_ge hh hG

/-- For `binom(n, 2) - N(n) = o(n^{2(1 - 1/k)})` the bound `n^k ((M - N) / M)^{k(k-1)/2}`,
`M = binom(n, 2)`, of the mean number of the sets of `k` independent points is `o(n)`. -/
private theorem tendsto_indep_bound {k : ℕ} (hk : 2 ≤ k) (hN : Admissible N)
    (h : (fun n => (n.choose 2 : ℝ) - N n) =o[atTop] fun n : ℕ =>
      (n : ℝ) ^ (2 * (1 - 1 / (k : ℝ)))) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ k *
      (((n.choose 2 - N n : ℕ) : ℝ) / n.choose 2) ^ k.choose 2 / (n / k)) atTop (𝓝 0) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hC : k.choose 2 ≠ 0 := (Nat.choose_pos hk).ne'
  have h1 : Tendsto (fun n => k * (4 * (((n.choose 2 : ℝ) - N n) /
      (n : ℝ) ^ (2 * (1 - 1 / (k : ℝ))))) ^ k.choose 2) atTop (𝓝 0) := by
    have h2 := ((h.tendsto_div_nhds_zero.const_mul 4).pow (k.choose 2)).const_mul (k : ℝ)
    rwa [mul_zero, zero_pow hC, mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h1
  filter_upwards [hN, eventually_ge_atTop 2] with n hn hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD : (0 : ℝ) ≤ (n.choose 2 : ℝ) - N n := sub_nonneg.2 (by exact_mod_cast hn)
  set D : ℝ := (n.choose 2 : ℝ) - N n with hDdef
  have h3 : D / n.choose 2 ≤ 4 * (D / (n : ℝ) ^ (2 * (1 - 1 / (k : ℝ)))) *
      (n : ℝ) ^ (-(2 / k) : ℝ) := by
    have h4 : D / n.choose 2 ≤ 4 * D / (n : ℝ) ^ 2 := by
      have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have h5 : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn2
      rw [div_le_div_iff₀ h5 (by positivity), Nat.cast_choose_two]
      nlinarith [mul_nonneg hD (by nlinarith : (0 : ℝ) ≤ (n : ℝ) ^ 2 - 2 * n)]
    refine h4.trans_eq ?_
    have h6 : (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 * (1 - 1 / (k : ℝ))) * (n : ℝ) ^ (2 / k : ℝ) := by
      rw [← Real.rpow_add hn0, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [h6, Real.rpow_neg hn0.le, ← div_eq_mul_inv, mul_div_assoc', div_div]
  have h8 : ((n : ℝ) ^ (-(2 / k) : ℝ)) ^ k.choose 2 * (n : ℝ) ^ k = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast (n : ℝ) k,
      ← Real.rpow_add hn0]
    have h9 : -(2 / k) * ((k.choose 2 : ℕ) : ℝ) + k = 1 := by
      rw [Nat.cast_choose_two]
      field_simp
      ring
    rw [h9, Real.rpow_one]
  rw [Nat.cast_sub hn, div_le_iff₀ (by positivity)]
  calc (n : ℝ) ^ k * (D / n.choose 2) ^ k.choose 2
      ≤ (n : ℝ) ^ k * (4 * (D / (n : ℝ) ^ (2 * (1 - 1 / (k : ℝ)))) *
          (n : ℝ) ^ (-(2 / k) : ℝ)) ^ k.choose 2 := by gcongr
    _ = (4 * (D / (n : ℝ) ^ (2 * (1 - 1 / (k : ℝ))))) ^ k.choose 2 *
          (((n : ℝ) ^ (-(2 / k) : ℝ)) ^ k.choose 2 * (n : ℝ) ^ k) := by rw [mul_pow]; ring
    _ = _ := by rw [h8]; field_simp

/-- **Section 10** (`s10:chrom:dense`). For `N(n) = binom(n, 2) - o(n^{2(1 - 1/k)})`, `k ≥ 2`,
almost surely the chromatic number of `Γ_{n,N}` is greater than `n / k`.

Departure from the paper: the paper infers the strict inequality from `f ≥ n/h` and `f ≤ k`, where
`h` is the chromatic number and `f` is the greatest number of independent points. These two
inequalities give only `h ≥ n/k`. If `h = n/k`, each of the `h` classes has exactly `k` points, so
that there are at least `n/k` sets of `k` independent points. This is excluded with probability
tending to `1`, since the mean number of these sets is `o(n)`. -/
theorem tendsto_prob_chromaticNumber_dense {k : ℕ} (hk : 2 ≤ k) (hN : Admissible N)
    (h : (fun n => (n.choose 2 : ℝ) - N n) =o[atTop] fun n : ℕ =>
      (n : ℝ) ^ (2 * (1 - 1 / (k : ℝ)))) :
    Tendsto (fun n => prob n (N n) fun G => ∀ h : ℕ, G.Colorable h → (n : ℝ) / k < h) atTop
      (𝓝 1) := by
  have h1 : Tendsto (fun n => prob n (N n) fun G => ∃ s, G.IsNIndepSet (k + 1) s) atTop (𝓝 0) :=
    tendsto_prob_indep_zero (by omega) hN (by simpa using h)
  have h2 : Tendsto (fun n => prob n (N n) fun G =>
      (n : ℝ) / k ≤ {s : Finset (Fin n) | G.IsNIndepSet k s}.ncard) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_
      (tendsto_indep_bound hk hN h)
    filter_upwards [hN, eventually_gt_atTop 0] with n hn hn0
    have h3 := prob_compl hn fun G =>
      (n : ℝ) / k ≤ {s : Finset (Fin n) | G.IsNClique k s}.ncard
    simp only [SimpleGraph.isNClique_compl] at h3
    rw [← h3]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    exact (prob_le_mean_div (fun _ _ => Nat.cast_nonneg _) (by positivity)).trans
      (div_le_div_of_nonneg_right (mean_ncard_isNClique_le (Nat.sub_le _ _)) (by positivity))
  have h3 := h1.add h2
  rw [add_zero] at h3
  have h4 : Tendsto (fun n => prob n (N n) fun G =>
      ¬ ∀ h : ℕ, G.Colorable h → (n : ℝ) / k < h) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ h3
    filter_upwards [eventually_gt_atTop 0] with n hn0
    refine (prob_mono fun G _ hG => ?_).trans (prob_or_le _ _)
    push Not at hG
    obtain ⟨m, hm, hmn⟩ := hG
    refine or_iff_not_imp_left.2 fun hno => ?_
    -- a class of `n / m` points at least, and at most `k`
    have hm0 : 0 < m := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      subst h0
      exact (hm.some ⟨0, hn0⟩).elim0
    obtain ⟨s, hs, hsm⟩ := exists_indepSet_of_colorable hm0 hm
    have hsk : s.card ≤ k := by
      by_contra hlt
      obtain ⟨t, ht, htk⟩ := Finset.exists_subset_card_eq (not_le.1 hlt : k + 1 ≤ s.card)
      exact hno ⟨t, hs.mono (by exact_mod_cast ht), htk⟩
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
    have h5 : (n : ℝ) / k ≤ m := by
      have h6 : (n : ℝ) / m ≤ k := hsm.trans (by exact_mod_cast hsk)
      rw [div_le_iff₀ hm0'] at h6
      rwa [div_le_iff₀ hk0, mul_comm]
    exact card_isNIndepSet_ge (by omega) hm (hmn.antisymm h5) hno
  simpa only [not_not] using (tendsto_zero_iff_not hN).1 h4

/-- **Section 10** (`s10:topk4`). The threshold for the appearance of a topological complete graph
of order `4` is `n/2`: if `N(n) ~ cn`, the probability of its presence tends to `0` for `c < 1/2`,
and to `1` for `c > 1/2`.

Departure from the paper: the paper derives the threshold from Theorem 8a, whose limit distribution
is false (`theorem8a_not_poisson`). That no cycle has a diagonal (`theorem8a`) does not suffice
either: a topological complete graph of order `4` whose six paths have more than one edge contains
no cycle with a diagonal. For `c < 1/2` the assertion is derived here from Theorem 5e: a component
with at most one cycle contains no topological complete graph of order `4`. For `c > 1/2` it follows
from the cycles with two diagonals that cross each other: with these diagonals the cycle is a
topological complete graph of order `4`. -/
theorem topological_four_threshold (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (c < 1 / 2 → Tendsto (fun n => prob n (N n) fun G => G.ContainsTopologicalComplete 4) atTop
        (𝓝 0)) ∧
      (1 / 2 < c → Tendsto (fun n => prob n (N n) fun G => G.ContainsTopologicalComplete 4) atTop
        (𝓝 1)) := by
  refine ⟨fun hc' => ?_, fun hc' => ?_⟩
  · refine (tendsto_zero_iff_not (admissible_of_tendsto_div hN)).2 ?_
    exact tendsto_one_of_imp (theorem5e hc hc' hN) <| Eventually.of_forall fun _ _ _ hG =>
      not_containsTopologicalComplete_of_components hG
  · refine tendsto_one_of_imp (tendsto_prob_crossing_cycle hc' hN one_le_two)
      (Eventually.of_forall ?_)
    rintro n G - ⟨k, g, i, -, hg, hi, -, hadj⟩
    exact containsTopologicalComplete_of_crossing g hg i hi
      ((hadj _ _ (hi (by decide))).2 (Or.inr ⟨0, rfl, rfl⟩))
      ((hadj _ _ (hi (by decide))).2 (Or.inr ⟨1, rfl, rfl⟩))

end Erdos1960
