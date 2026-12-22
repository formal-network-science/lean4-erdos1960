module

public import Erdos1960.Section2.Moments
public import Erdos1960.Section9.NewEdges
public import Erdos1960.Section9.Tools

/-! # Section 9: the mean number of the components with a given number of points

When `N(n) ~ (1/2k) n log n`, the mean number of the components that have more than `k` and at most
`n/2` points tends to `0`, and so does the mean number of the components with at most `k` points
that are not trees. A component with `j` points contains a tree on these points, and no edge joins
them to the other points. -/

@[expose] public section

namespace Erdos1960.Section9

open Filter Topology Finset

variable {n N : ℕ}

/-- The pairs that connect a point of `W` with another point. -/
noncomputable def crossPairs (W : Finset (Fin n)) : Finset (Sym2 (Fin n)) := by
  classical exact (W ×ˢ Wᶜ).image fun p => s(p.1, p.2)

theorem mem_crossPairs {W : Finset (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ crossPairs W ↔ ∃ u ∈ W, ∃ v ∉ W, s(u, v) = e := by
  classical
  simp only [crossPairs, mem_image, mem_product, mem_compl, Prod.exists]
  exact ⟨fun ⟨u, v, ⟨hu, hv⟩, h⟩ => ⟨u, hu, v, hv, h⟩, fun ⟨u, hu, v, hv, h⟩ => ⟨u, v, ⟨hu, hv⟩, h⟩⟩

theorem card_crossPairs (W : Finset (Fin n)) : #(crossPairs W) = #W * (n - #W) := by
  classical
  rw [crossPairs, card_pairs_between disjoint_compl_right, card_compl, Fintype.card_fin]

theorem crossPairs_subset (W : Finset (Fin n)) : crossPairs W ⊆ pairs n := fun e he => by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_crossPairs.1 he
  refine mem_pairs.2 fun h => ?_
  rw [Sym2.mk_isDiag_iff] at h
  exact hv (h ▸ hu)

/-- The probability that `Γ_{n,N}` contains given edges between points of `W`, and no edge from `W`
to another point. -/
theorem prob_subset_disjoint_crossPairs_le (h : N ≤ n.choose 2) {E : Finset (Sym2 (Fin n))}
    {W : Finset (Fin n)} (hE : E ⊆ pairs n) (hEW : ∀ e ∈ E, ∀ v ∈ e, v ∈ W) :
    prob n N (fun G => (E : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
      Disjoint (crossPairs W : Set (Sym2 (Fin n))) G.edgeSet) ≤
      ((N : ℝ) / n.choose 2) ^ #E *
        Real.exp (-(#W * (n - #W) * (N - #E) / n.choose 2)) := by
  classical
  rcases lt_or_ge N #E with hNE | hNE
  · refine (prob_mono fun G _ h => h.1).trans ?_
    rw [prob_subset_eq_zero hNE]
    positivity
  have hdis : Disjoint E (crossPairs W) := disjoint_left.2 fun e he he' => by
    obtain ⟨u, -, v, hv, rfl⟩ := mem_crossPairs.1 he'
    exact hv (hEW _ he v (by simp))
  rw [prob_edges hE (crossPairs_subset W) hdis hNE]
  set M := n.choose 2 with hM
  set X := #(crossPairs W) with hX
  have hEX : #E + X ≤ M := by
    rw [hX, ← card_union_of_disjoint hdis, hM, ← card_pairs]
    exact card_le_card (union_subset hE (crossPairs_subset W))
  have hEM : #E ≤ M := by omega
  have h1 := choose_sub_div_choose_le h hNE
  have hC : (0 : ℝ) < M.choose N := by exact_mod_cast Nat.choose_pos h
  have hC' : (0 : ℝ) < (M - #E).choose (N - #E) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right h _)
  have h2 : ((M - #E - X).choose (N - #E) : ℝ) / (M - #E).choose (N - #E) ≤
      Real.exp (-(#W * (n - #W) * (N - #E) / M)) := by
    have hWn : #W ≤ n := by simpa using card_le_univ W
    have hXr : (X : ℝ) = #W * (n - #W) := by
      rw [hX, card_crossPairs, Nat.cast_mul, Nat.cast_sub hWn]
    rw [← hXr]
    rcases Nat.eq_zero_or_pos (M - #E) with h0 | h0
    · have h3 : N - #E = 0 := by omega
      have h4 : (N : ℝ) - #E = 0 := by
        rw [sub_eq_zero]; exact_mod_cast (by omega : N = #E)
      rw [h3, h4]; simp
    · have h0' : (0 : ℝ) < (M - #E : ℕ) := by exact_mod_cast h0
      have hXM : X ≤ M - #E := by omega
      have h5 := choose_sub_mul_pow_le hXM (N - #E)
      have h5' : ((M - #E - X).choose (N - #E) : ℝ) * ((M - #E : ℕ) : ℝ) ^ (N - #E) ≤
          (M - #E).choose (N - #E) * (((M - #E : ℕ) : ℝ) - X) ^ (N - #E) := by
        rw [← Nat.cast_sub hXM]; exact_mod_cast h5
      have h6 : ((M - #E - X).choose (N - #E) : ℝ) / (M - #E).choose (N - #E) ≤
          ((((M - #E : ℕ) : ℝ) - X) / (M - #E : ℕ)) ^ (N - #E) := by
        rw [div_pow, div_le_div_iff₀ hC' (by positivity), mul_comm (_ ^ _)]
        exact h5'
      refine h6.trans ?_
      have h7 : (((M - #E : ℕ) : ℝ) - X) / (M - #E : ℕ) ≤ Real.exp (-(X / M : ℝ)) := by
        have h8 : (((M - #E : ℕ) : ℝ) - X) / (M - #E : ℕ) = 1 - X / (M - #E : ℕ) := by
          rw [sub_div, div_self h0'.ne']
        have h9 : (X : ℝ) / M ≤ X / (M - #E : ℕ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) h0' (by exact_mod_cast Nat.sub_le _ _)
        have := Real.add_one_le_exp (-(X / M : ℝ))
        linarith
      refine (pow_le_pow_left₀ (div_nonneg (sub_nonneg.2 (by exact_mod_cast hXM)) h0'.le)
        h7 _).trans_eq ?_
      rw [← Real.exp_natCast_mul, Nat.cast_sub hNE]
      congr 1; ring
  calc ((M - #E - X).choose (N - #E) : ℝ) / M.choose N
      = ((M - #E).choose (N - #E) : ℝ) / M.choose N *
          (((M - #E - X).choose (N - #E) : ℝ) / (M - #E).choose (N - #E)) := by
        field_simp
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)

/-- The points and the edges of a subgraph `S`, and the property that a graph contains the edges
of `S` and no edge from its points to the other points. -/
def ContainsAlone (S : (⊤ : SimpleGraph (Fin n)).Subgraph) (G : SimpleGraph (Fin n)) : Prop :=
  S.edgeSet ⊆ G.edgeSet ∧ ∀ u ∈ S.verts, ∀ v ∉ S.verts, ¬ G.Adj u v

theorem prob_containsAlone_le (h : N ≤ n.choose 2) (S : (⊤ : SimpleGraph (Fin n)).Subgraph) :
    prob n N (ContainsAlone S) ≤ ((N : ℝ) / n.choose 2) ^ S.edgeSet.ncard *
      Real.exp (-(S.verts.ncard * (n - S.verts.ncard) * (N - S.edgeSet.ncard) / n.choose 2)) := by
  classical
  have hE : S.edgeSet.toFinset ⊆ pairs n := fun e he => by
    rw [Set.mem_toFinset] at he
    exact mem_pairs.2 (SimpleGraph.not_isDiag_of_mem_edgeSet _ (S.edgeSet_subset he))
  rw [Set.ncard_eq_toFinset_card' S.verts, Set.ncard_eq_toFinset_card' S.edgeSet]
  refine (prob_mono fun G _ hG => ?_).trans (prob_subset_disjoint_crossPairs_le h hE
    (W := S.verts.toFinset) fun e he v hv => ?_)
  · refine ⟨by rw [Set.coe_toFinset]; exact hG.1, Set.disjoint_left.2 fun e he heG => ?_⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_crossPairs.1 (mem_coe.1 he)
    rw [Set.mem_toFinset] at hu hv
    exact hG.2 u hu v hv heG
  · rw [Set.mem_toFinset] at he ⊢
    exact S.mem_verts_of_mem_edge he hv

/-- The mean number of the components with `k` points and `l` edges. -/
theorem mean_componentCount_le_exp (h : N ≤ n.choose 2) (k l : ℕ) :
    mean n N (fun G => (componentCount k l G : ℝ)) ≤
      n.choose k * Nat.card (SimpleGraph (Fin k)) * (((N : ℝ) / n.choose 2) ^ l *
        Real.exp (-(k * (n - k) * (N - l) / n.choose 2))) := by
  classical
  let 𝒮 : Finset (⊤ : SimpleGraph (Fin n)).Subgraph :=
    {S | S.coe.Connected ∧ S.verts.ncard = k ∧ S.edgeSet.ncard = l}
  have h1 : ∀ G : SimpleGraph (Fin n), componentCount k l G ≤ #{S ∈ 𝒮 | ContainsAlone S G} :=
    fun G => by
      rw [componentCount, ← Set.ncard_image_of_injective _ compSubgraph_injective,
        Set.ncard_eq_toFinset_card']
      refine card_le_card fun S hS => ?_
      rw [Set.mem_toFinset] at hS
      obtain ⟨C, ⟨hC1, hC2⟩, rfl⟩ := hS
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, hC1, ?_⟩, ?_, ?_⟩
      · rw [compSubgraph_coe]; exact connected_induce_supp C
      · rw [← ncard_edgeSet_coe, compSubgraph_coe]; exact hC2
      · intro e he
        induction e with
        | _ u v => exact he.2
      · exact fun u hu v hv huv => hv (C.mem_supp_of_adj_mem_supp hu huv)
  refine (mean_mono fun G _ => Nat.cast_le.2 (h1 G)).trans ?_
  rw [mean_card]
  have hb : ∀ S ∈ 𝒮, prob n N (ContainsAlone S) ≤ ((N : ℝ) / n.choose 2) ^ l *
      Real.exp (-(k * (n - k) * (N - l) / n.choose 2)) := fun S hS => by
    obtain ⟨-, -, hk, hl⟩ := mem_filter.1 hS
    have := prob_containsAlone_le h S
    rwa [hk, hl] at this
  refine (sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h5 := ncard_subgraphs (fun _ => True) (fun _ _ => trivial) n k
  have h7 : {H : SimpleGraph (Fin k) | True}.ncard = Nat.card (SimpleGraph (Fin k)) := by
    rw [show {H : SimpleGraph (Fin k) | True} = Set.univ from
      Set.eq_univ_of_forall fun _ => trivial, Set.ncard_univ]
  have h6 : #𝒮 ≤ n.choose k * Nat.card (SimpleGraph (Fin k)) := by
    rw [← h7, ← h5, Set.ncard_eq_toFinset_card']
    exact card_le_card fun S hS => by simpa using (mem_filter.1 hS).2.2.1
  exact_mod_cast h6

/-- A component contains a tree on its points, and no edge from them to the other points. -/
theorem exists_tree_containsAlone {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent) :
    ∃ S ∈ trees C.supp.ncard n, S.verts = C.supp ∧ ContainsAlone S G := by
  obtain ⟨T, hT, hTree⟩ := (connected_induce_supp C).exists_isTree_le
  let S : (⊤ : SimpleGraph (Fin n)).Subgraph :=
    { verts := C.supp
      Adj := fun u v => ∃ (hu : u ∈ C.supp) (hv : v ∈ C.supp), T.Adj ⟨u, hu⟩ ⟨v, hv⟩
      adj_sub := by
        rintro u v ⟨hu, hv, h⟩
        rw [SimpleGraph.top_adj]
        exact fun huv => h.ne (Subtype.ext huv)
      edge_vert := fun ⟨hu, _⟩ => hu
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩ }
  have hS : S.coe = T := by
    ext u v
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨u.2, v.2, h⟩⟩
  refine ⟨S, ⟨by rw [hS]; exact hTree, rfl⟩, rfl, ?_, ?_⟩
  · intro e he
    induction e with
    | _ u v =>
      obtain ⟨hu, hv, h⟩ := he
      exact hT h
  · exact fun u hu v hv huv => hv (C.mem_supp_of_adj_mem_supp hu huv)

/-- The mean number of the components with `j` points. -/
theorem mean_ncard_components_le (h : N ≤ n.choose 2) {j : ℕ} (hj : 1 ≤ j) :
    mean n N (fun G => ({C : G.ConnectedComponent | C.supp.ncard = j}.ncard : ℝ)) ≤
      n.choose j * (j : ℝ) ^ (j - 2) * (((N : ℝ) / n.choose 2) ^ (j - 1) *
        Real.exp (-(j * (n - j) * (N - (j - 1 : ℕ)) / n.choose 2))) := by
  classical
  let 𝒮 : Finset (⊤ : SimpleGraph (Fin n)).Subgraph := (trees j n).toFinset
  have h1 : ∀ G : SimpleGraph (Fin n), {C : G.ConnectedComponent | C.supp.ncard = j}.ncard ≤
      #{S ∈ 𝒮 | ContainsAlone S G} := fun G => by
    choose S hS hSv hSa using fun C : G.ConnectedComponent => exists_tree_containsAlone C
    have hinj : Function.Injective S := fun C D hCD =>
      SimpleGraph.ConnectedComponent.supp_injective (by rw [← hSv, hCD, hSv])
    rw [← Set.ncard_image_of_injective _ hinj, Set.ncard_eq_toFinset_card']
    refine card_le_card fun T hT => ?_
    rw [Set.mem_toFinset] at hT
    obtain ⟨C, hC, rfl⟩ := hT
    rw [Set.mem_ofPred_eq] at hC
    exact mem_filter.2 ⟨Set.mem_toFinset.2 (hC ▸ hS C), hSa C⟩
  refine (mean_mono fun G _ => Nat.cast_le.2 (h1 G)).trans ?_
  rw [mean_card]
  have hb : ∀ S ∈ 𝒮, prob n N (ContainsAlone S) ≤ ((N : ℝ) / n.choose 2) ^ (j - 1) *
      Real.exp (-(j * (n - j) * (N - (j - 1 : ℕ)) / n.choose 2)) := fun S hS => by
    have hS := Set.mem_toFinset.1 hS
    have := prob_containsAlone_le h S
    rwa [ncard_edgeSet_of_mem_trees hS, hS.2] at this
  refine (sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Set.ncard_eq_toFinset_card', ncard_trees hj]
  push_cast; rfl

/-! ### The range `N ~ (1/2k) n log n` -/

section Range

variable {k : ℕ} {N : ℕ → ℕ}

theorem tendsto_log_natCast : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem admissible_of_tendsto_log (hk : 1 ≤ k)
    (hN : Tendsto (fun n : ℕ => N n / (n * Real.log n)) atTop (𝓝 (1 / (2 * k)))) :
    Admissible N := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (1 : ℝ) / (2 * k) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h2 : ∀ᶠ n : ℕ in atTop, Real.log n / n < 1 / 4 :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).eventually_lt_const (by norm_num)
  filter_upwards [hN.eventually_lt_const h1, h2, tendsto_log_natCast.eventually_gt_atTop 0,
    eventually_ge_atTop 2] with n h3 h4 h5 hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_one (by positivity)] at h3
  rw [div_lt_iff₀ (by linarith)] at h4
  have : (N n : ℝ) ≤ (n.choose 2 : ℕ) := by
    rw [Nat.cast_choose_two]; nlinarith
  exact_mod_cast this

/-- For given `j` and `l` the bound of the mean number of the components with `j` points that
contain `l` given edges is of the order of `n^{j - l - j/k}`, up to a power of `log n`. -/
theorem tendsto_firstMoment_fixed (hk : 1 ≤ k)
    (hN : Tendsto (fun n : ℕ => N n / (n * Real.log n)) atTop (𝓝 (1 / (2 * k)))) {j l : ℕ}
    (hjl : (j : ℝ) - l < j / k) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ j * (((N n : ℝ) / n.choose 2) ^ l *
      Real.exp (-(j * (n - j) * (N n - l) / n.choose 2)))) atTop (𝓝 0) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog := tendsto_log_natCast
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  -- `n² / binom(n, 2)` tends to `2`
  have hm : Tendsto (fun n : ℕ => 2 / (1 - 1 / (n : ℝ))) atTop (𝓝 2) := by
    have := (tendsto_const_nhds (x := (2 : ℝ))).div (hinv.const_sub 1) (by norm_num)
    rw [sub_zero, div_one] at this
    exact this
  set a : ℕ → ℝ := fun n => N n / (n * Real.log n) with ha
  set m : ℕ → ℝ := fun n => 2 / (1 - 1 / (n : ℝ)) with hmdef
  -- the exponent, divided by `log n`
  set b : ℕ → ℝ := fun n => j * (1 - j * (1 / (n : ℝ))) *
    (a n - l * (1 / (n : ℝ) * (1 / Real.log n))) * m n with hb
  have hb' : Tendsto b atTop (𝓝 (j / k)) := by
    have h1 : Tendsto (fun n : ℕ => 1 / Real.log n) atTop (𝓝 0) := by
      exact hlog.inv_tendsto_atTop.congr fun n => by rw [Pi.inv_apply, one_div]
    have h2 := (((hinv.const_mul (j : ℝ)).const_sub 1).const_mul (j : ℝ)).mul
      (hN.sub ((hinv.mul h1).const_mul (l : ℝ))) |>.mul hm
    have h3 : (j : ℝ) * (1 - j * 0) * (1 / (2 * k) - l * (0 * 0)) * 2 = j / k := by
      field_simp; ring
    rwa [h3] at h2
  set r := ((j : ℝ) / k - (j - l)) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hlim : Tendsto (fun n : ℕ => (a n * m n) ^ l *
      (Real.log n ^ (l : ℝ) * Real.exp (-r * Real.log n))) atTop (𝓝 0) := by
    have h1 := ((hN.mul hm).pow l).mul
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero l r hr0).comp hlog)
    rw [mul_zero] at h1
    exact h1
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with n
    positivity
  filter_upwards [hb'.eventually_const_lt (by linarith : (j : ℝ) / k - r < j / k),
    hlog.eventually_gt_atTop 0, eventually_ge_atTop 2] with n hbn hL hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hmn : m n = 2 * n / (n - 1) := by
    rw [hmdef]; field_simp
  have e1 : (N n : ℝ) / n.choose 2 = a n * m n * Real.log n / n := by
    rw [hmn, ha, Nat.cast_choose_two]; field_simp
  have e2 : (j : ℝ) * (n - j) * (N n - l) / n.choose 2 = b n * Real.log n := by
    rw [hb]
    simp only [hmn, ha]
    rw [Nat.cast_choose_two]; field_simp
  have e3 : (n : ℝ) ^ j = Real.exp (j * Real.log n) := by
    rw [Real.exp_natCast_mul, Real.exp_log hn0]
  have e4 : (n : ℝ) ^ l = Real.exp (l * Real.log n) := by
    rw [Real.exp_natCast_mul, Real.exp_log hn0]
  have ha0 : 0 ≤ a n := by rw [ha]; positivity
  have hm0 : 0 ≤ m n := by rw [hmn]; positivity
  calc (n : ℝ) ^ j * (((N n : ℝ) / n.choose 2) ^ l *
        Real.exp (-(j * (n - j) * (N n - l) / n.choose 2)))
      = (a n * m n) ^ l * (Real.log n ^ l * (Real.exp (j * Real.log n) /
          Real.exp (l * Real.log n) * Real.exp (-(b n * Real.log n)))) := by
        rw [e1, e2, ← e3, ← e4, div_pow, mul_pow (a n * m n)]
        ring
    _ ≤ (a n * m n) ^ l * (Real.log n ^ (l : ℝ) * Real.exp (-r * Real.log n)) := by
        rw [Real.rpow_natCast, ← Real.exp_sub, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (by positivity)) (by positivity)
        have h1 : (j - l : ℝ) - b n ≤ -r := by rw [hr] at hbn ⊢; linarith
        nlinarith

/-- When `48 k ≤ j ≤ n/2`, the mean number of the components with `j` points is at most `1/n²`, for
all large `n`. -/
theorem firstMoment_large_le (hk : 1 ≤ k)
    (hN : Tendsto (fun n : ℕ => N n / (n * Real.log n)) atTop (𝓝 (1 / (2 * k)))) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, 48 * k ≤ j → 2 * j ≤ n →
      n.choose j * (j : ℝ) ^ (j - 2) * (((N n : ℝ) / n.choose 2) ^ (j - 1) *
        Real.exp (-(j * (n - j) * (N n - (j - 1 : ℕ)) / n.choose 2))) ≤ 1 / (n : ℝ) ^ 2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h1 : (1 : ℝ) / (2 * k) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h2 : (1 : ℝ) / (4 * k) < 1 / (2 * k) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  -- `4 e log n` is at most `n^{1/16k}`
  have h3 : ∀ᶠ n : ℕ in atTop, Real.log n ^ (1 : ℝ) * Real.exp (-(1 / (16 * k)) * Real.log n) <
      1 / (4 * Real.exp 1) :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / (16 * k)) (by positivity)).comp
      tendsto_log_natCast).eventually_lt_const (by positivity)
  filter_upwards [hN.eventually_lt_const h1, hN.eventually_const_lt h2, h3,
    tendsto_log_natCast.eventually_ge_atTop (4 * k), eventually_ge_atTop 2]
    with n hN1 hN2 hL1 hL hn j hj hjn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log n with hLdef
  have hL0 : 0 < L := by linarith
  have hL4 : 4 ≤ L := by linarith
  rw [div_lt_one (by positivity)] at hN1
  rw [lt_div_iff₀ (by positivity)] at hN2
  have hNn : (n : ℝ) ≤ N n := by
    refine le_trans ?_ hN2.le
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hL hn0.le
  have hj1 : 1 ≤ j := by omega
  have hj' : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
  have hjn' : 2 * (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hj48 : 48 * (k : ℝ) ≤ j := by exact_mod_cast hj
  have hM1 : (n : ℝ) ^ 2 / 4 ≤ n.choose 2 := by rw [Nat.cast_choose_two]; nlinarith
  have hM2 : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [Nat.cast_choose_two]; nlinarith
  have hM0 : (0 : ℝ) < n.choose 2 := lt_of_lt_of_le (by positivity) hM1
  -- the number of the trees
  have e1 : (n.choose j : ℝ) * (j : ℝ) ^ (j - 2) ≤ (n : ℝ) ^ j * Real.exp j := by
    have h4 : (n.choose j : ℝ) ≤ (n : ℝ) ^ j / j.factorial := Nat.choose_le_pow_div j n
    have h5 : (j : ℝ) ^ (j - 2) ≤ (j : ℝ) ^ j :=
      pow_le_pow_right₀ (by exact_mod_cast hj1) (Nat.sub_le _ _)
    have h6 := Real.pow_div_factorial_le_exp (x := j) hj0 j
    calc (n.choose j : ℝ) * (j : ℝ) ^ (j - 2) ≤ (n : ℝ) ^ j / j.factorial * (j : ℝ) ^ j :=
          mul_le_mul h4 h5 (by positivity) (by positivity)
      _ = (n : ℝ) ^ j * ((j : ℝ) ^ j / j.factorial) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  -- the probability of the edges
  have e2 : (n : ℝ) ^ j * ((N n : ℝ) / n.choose 2) ^ (j - 1) ≤ n * (4 * L) ^ j := by
    have h4 : (N n : ℝ) / n.choose 2 ≤ 4 * L / n := by
      rw [div_le_div_iff₀ hM0 hn0]
      calc (N n : ℝ) * n ≤ n * L * n := mul_le_mul_of_nonneg_right hN1.le hn0.le
        _ = 4 * L * ((n : ℝ) ^ 2 / 4) := by ring
        _ ≤ 4 * L * n.choose 2 := mul_le_mul_of_nonneg_left hM1 (by positivity)
    calc (n : ℝ) ^ j * ((N n : ℝ) / n.choose 2) ^ (j - 1)
        ≤ (n : ℝ) ^ j * (4 * L / n) ^ (j - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 _) (by positivity)
      _ = n * (4 * L) ^ (j - 1) := by
          obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          rw [Nat.add_sub_cancel, div_pow, pow_succ]; field_simp
      _ ≤ n * (4 * L) ^ j := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)) hn0.le
  -- the probability that there is no other edge
  have e3 : (j : ℝ) * (L / (8 * k)) ≤
      j * (n - j) * (N n - (j - 1 : ℕ)) / n.choose 2 := by
    rw [hj', le_div_iff₀ hM0]
    have h4 : (n : ℝ) / 2 * (N n / 2) ≤ (n - j) * (N n - (j - 1)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    have h5 : L / (8 * k) * n.choose 2 ≤ (n : ℝ) / 2 * (N n / 2) := by
      calc L / (8 * k) * n.choose 2 ≤ L / (8 * k) * ((n : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hM2 (by positivity)
        _ = n / 4 * (1 / (4 * k) * (n * L)) := by field_simp; ring
        _ ≤ n / 4 * N n := mul_le_mul_of_nonneg_left hN2.le (by positivity)
        _ = _ := by ring
    calc (j : ℝ) * (L / (8 * k)) * n.choose 2 = j * (L / (8 * k) * n.choose 2) := by ring
      _ ≤ j * ((n - j) * (N n - (j - 1))) := mul_le_mul_of_nonneg_left (h5.trans h4) hj0
      _ = _ := by ring
  have e4 : 4 * Real.exp 1 * L ≤ Real.exp (1 / (16 * k) * L) := by
    rw [Real.rpow_one, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_div_iff₀ (Real.exp_pos _) (by positivity)] at hL1
    linarith
  calc n.choose j * (j : ℝ) ^ (j - 2) * (((N n : ℝ) / n.choose 2) ^ (j - 1) *
        Real.exp (-(j * (n - j) * (N n - (j - 1 : ℕ)) / n.choose 2)))
      ≤ (n : ℝ) ^ j * Real.exp j * (((N n : ℝ) / n.choose 2) ^ (j - 1) *
          Real.exp (-(j * (L / (8 * k))))) :=
        mul_le_mul e1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg e3))
          (by positivity)) (by positivity) (by positivity)
    _ = (n : ℝ) ^ j * ((N n : ℝ) / n.choose 2) ^ (j - 1) *
          (Real.exp j * Real.exp (-(j * (L / (8 * k))))) := by ring
    _ ≤ n * (4 * L) ^ j * (Real.exp j * Real.exp (-(j * (L / (8 * k))))) :=
        mul_le_mul_of_nonneg_right e2 (by positivity)
    _ = n * ((4 * Real.exp 1 * L) ^ j * Real.exp (-(j * (L / (8 * k))))) := by
        rw [show Real.exp (j : ℝ) = Real.exp 1 ^ j by rw [← Real.exp_natCast_mul, mul_one]]
        rw [mul_pow, mul_pow, mul_pow]; ring
    _ ≤ n * (Real.exp (1 / (16 * k) * L) ^ j * Real.exp (-(j * (L / (8 * k))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) e4 j) (Real.exp_pos _).le) hn0.le
    _ = Real.exp L * Real.exp (-(j * (L / (16 * k)))) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, hLdef, Real.exp_log hn0]
        congr 2; field_simp; ring
    _ ≤ Real.exp L * Real.exp (-(3 * L)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        nlinarith
    _ = 1 / (n : ℝ) ^ 2 := by
        rw [← Real.exp_add, show L + -(3 * L) = -((2 : ℕ) * L) by push_cast; ring, Real.exp_neg,
          Real.exp_natCast_mul, hLdef, Real.exp_log hn0, one_div]

/-- With probability tending to `1` there is no component with more than `k` and at most `n/2`
points, when `N(n) ~ (1/2k) n log n`. -/
theorem tendsto_prob_middle_component (hk : 1 ≤ k)
    (hN : Tendsto (fun n : ℕ => N n / (n * Real.log n)) atTop (𝓝 (1 / (2 * k)))) :
    Tendsto (fun n => prob n (N n) fun G => ∃ C : G.ConnectedComponent,
      k < C.supp.ncard ∧ 2 * C.supp.ncard ≤ n) atTop (𝓝 0) := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let E : ℕ → ℕ → ℝ := fun n j => (n : ℝ) ^ j * (((N n : ℝ) / n.choose 2) ^ (j - 1) *
    Real.exp (-(j * (n - j) * (N n - (j - 1 : ℕ)) / n.choose 2)))
  have h1 : Tendsto (fun n : ℕ => ∑ j ∈ Icc (k + 1) (48 * k), (j : ℝ) ^ (j - 2) * E n j +
      1 / (n : ℝ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => ∑ j ∈ Icc (k + 1) (48 * k), (j : ℝ) ^ (j - 2) * E n j) atTop
        (𝓝 (∑ j ∈ Icc (k + 1) (48 * k), (j : ℝ) ^ (j - 2) * 0)) := by
      refine tendsto_finsetSum _ fun j hj => (tendsto_firstMoment_fixed hk hN ?_).const_mul _
      have hj1 : k + 1 ≤ j := (mem_Icc.1 hj).1
      have hj2 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hj1
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_sub_cancel, lt_div_iff₀ hk']
      linarith
    simpa using h2.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ h1
  filter_upwards [admissible_of_tendsto_log hk hN, firstMoment_large_le hk hN,
    eventually_ge_atTop 1] with n hn hlarge hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  let X : ℕ → SimpleGraph (Fin n) → ℕ := fun j G =>
    {C : G.ConnectedComponent | C.supp.ncard = j}.ncard
  have hX : ∀ j : ℕ, ∀ G : SimpleGraph (Fin n), (∃ C : G.ConnectedComponent, C.supp.ncard = j) →
      0 < X j G := fun j G ⟨C, hC⟩ => (Set.ncard_pos (Set.toFinite _)).2 ⟨C, hC⟩
  have h2 : (prob n (N n) fun G => ∃ C : G.ConnectedComponent,
      k < C.supp.ncard ∧ 2 * C.supp.ncard ≤ n) ≤
      (prob n (N n) fun G => ∃ j ∈ Icc (k + 1) (48 * k), 0 < X j G) +
        prob n (N n) fun G => ∃ j ∈ Ioc (48 * k) (n / 2), 0 < X j G := by
    refine (prob_mono fun G _ h => ?_).trans (prob_or_le _ _)
    obtain ⟨C, hC1, hC2⟩ := h
    rcases le_or_gt C.supp.ncard (48 * k) with h | h
    · exact Or.inl ⟨_, mem_Icc.2 ⟨hC1, h⟩, hX _ G ⟨C, rfl⟩⟩
    · exact Or.inr ⟨_, mem_Ioc.2 ⟨h, by omega⟩, hX _ G ⟨C, rfl⟩⟩
  have hb : ∀ j, 1 ≤ j → prob n (N n) (fun G => 0 < X j G) ≤ n.choose j * (j : ℝ) ^ (j - 2) *
      (((N n : ℝ) / n.choose 2) ^ (j - 1) *
        Real.exp (-(j * (n - j) * (N n - (j - 1 : ℕ)) / n.choose 2))) := fun j hj =>
    (prob_pos_le_mean _).trans (mean_ncard_components_le hn hj)
  refine h2.trans (add_le_add ?_ ?_)
  · refine (prob_exists_le _ _).trans (sum_le_sum fun j hj => ?_)
    refine (hb j (by have := (mem_Icc.1 hj).1; omega)).trans ?_
    have h3 : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
    calc _ ≤ (n : ℝ) ^ j * (j : ℝ) ^ (j - 2) * (((N n : ℝ) / n.choose 2) ^ (j - 1) *
          Real.exp (-(j * (n - j) * (N n - (j - 1 : ℕ)) / n.choose 2))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity))
            (by positivity)
      _ = _ := by simp only [E]; ring
  · refine (prob_exists_le _ _).trans
      ((sum_le_card_nsmul _ _ (1 / (n : ℝ) ^ 2) fun j hj => ?_).trans ?_)
    · rw [mem_Ioc] at hj
      exact (hb j (by omega)).trans (hlarge j hj.1.le (by omega))
    · rw [nsmul_eq_mul, Nat.card_Ioc]
      have h4 : ((n / 2 - 48 * k : ℕ) : ℝ) ≤ n := by
        exact_mod_cast (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
      calc ((n / 2 - 48 * k : ℕ) : ℝ) * (1 / (n : ℝ) ^ 2) ≤ n * (1 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = 1 / n := by field_simp

/-- With probability tending to `1` all components with at most `k` points are trees, when
`N(n) ~ (1/2k) n log n`. -/
theorem tendsto_prob_small_not_isTree (hk : 1 ≤ k)
    (hN : Tendsto (fun n : ℕ => N n / (n * Real.log n)) atTop (𝓝 (1 / (2 * k)))) :
    Tendsto (fun n => prob n (N n) fun G => ∃ C : G.ConnectedComponent,
      C.supp.ncard ≤ k ∧ ¬ (G.induce C.supp).IsTree) atTop (𝓝 0) := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let I : Finset (ℕ × ℕ) := (Icc 1 k ×ˢ range (k.choose 2 + 1)).filter fun p => p.1 ≤ p.2
  let E : ℕ → ℕ × ℕ → ℝ := fun n p => (n : ℝ) ^ p.1 * (((N n : ℝ) / n.choose 2) ^ p.2 *
    Real.exp (-(p.1 * (n - p.1) * (N n - p.2) / n.choose 2)))
  have h1 : Tendsto (fun n : ℕ => ∑ p ∈ I, (Nat.card (SimpleGraph (Fin p.1)) : ℝ) * E n p) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => ∑ p ∈ I, (Nat.card (SimpleGraph (Fin p.1)) : ℝ) * E n p) atTop
        (𝓝 (∑ p ∈ I, (Nat.card (SimpleGraph (Fin p.1)) : ℝ) * 0)) := by
      refine tendsto_finsetSum _ fun p hp => (tendsto_firstMoment_fixed hk hN ?_).const_mul _
      obtain ⟨h3, h4⟩ := mem_filter.1 hp
      have h5 : (0 : ℝ) < p.1 := by exact_mod_cast (mem_Icc.1 (mem_product.1 h3).1).1
      have h6 : (p.1 : ℝ) ≤ p.2 := by exact_mod_cast h4
      have : (0 : ℝ) < p.1 / k := by positivity
      linarith
    simpa using h2
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ h1
  filter_upwards [admissible_of_tendsto_log hk hN] with n hn
  have h2 : (prob n (N n) fun G => ∃ C : G.ConnectedComponent,
      C.supp.ncard ≤ k ∧ ¬ (G.induce C.supp).IsTree) ≤
      prob n (N n) fun G => ∃ p ∈ I, 0 < componentCount p.1 p.2 G := by
    refine prob_mono fun G _ h => ?_
    obtain ⟨C, hC1, hC2⟩ := h
    have h3 := ((isTree_or_le_edgesOf C).resolve_left fun h => hC2 h.1).2
    refine ⟨(C.supp.ncard, edgesOf C), mem_filter.2 ⟨mem_product.2
      ⟨mem_Icc.2 ⟨ncard_supp_pos C, hC1⟩, mem_range.2 (Nat.lt_succ_of_le
        ((edgesOf_le_choose C).trans (Nat.choose_le_choose 2 hC1)))⟩, h3⟩, ?_⟩
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨C, rfl, rfl⟩
  refine h2.trans ((prob_exists_le _ _).trans (sum_le_sum fun p _ => ?_))
  refine (prob_pos_le_mean _).trans ((mean_componentCount_le_exp hn p.1 p.2).trans ?_)
  have h3 : (n.choose p.1 : ℝ) ≤ (n : ℝ) ^ p.1 := by exact_mod_cast Nat.choose_le_pow n p.1
  calc _ ≤ (n : ℝ) ^ p.1 * (Nat.card (SimpleGraph (Fin p.1)) : ℝ) *
        (((N n : ℝ) / n.choose 2) ^ p.2 *
          Real.exp (-(p.1 * (n - p.1) * (N n - p.2) / n.choose 2))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _))
          (by positivity)
    _ = _ := by simp only [E]; ring

end Range

end Erdos1960.Section9
