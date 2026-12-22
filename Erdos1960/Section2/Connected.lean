module

public import Erdos1960.Section2.Moments
public import Mathlib.Algebra.Order.Field.GeomSum

/-! # Section 2: the components of the random graph near the threshold of its connectedness

The probability that `Γ_{n,N}` has a component with a given number of points, bounded by the mean
number of the trees that span one. For `N ~ (1/2) n log n + yn` a random graph without isolated
points is connected with probability tending to `1`, because it has no component with at least two
and at most `n / 2` points. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset

variable {n N : ℕ}

/-! ### The mean number of trees that span a component -/

/-- The pairs with one point in `A` and the other one outside `A`. -/
private noncomputable def crossing (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) := by
  classical exact (A ×ˢ Aᶜ).image fun p => s(p.1, p.2)

private theorem mem_crossing {A : Finset (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ crossing A ↔ ∃ u ∈ A, ∃ v ∉ A, s(u, v) = e := by
  classical
  simp only [crossing, mem_image, mem_product, mem_compl, Prod.exists]
  exact ⟨fun ⟨u, v, h, he⟩ => ⟨u, h.1, v, h.2, he⟩, fun ⟨u, hu, v, hv, he⟩ => ⟨u, v, ⟨hu, hv⟩, he⟩⟩

private theorem card_crossing (A : Finset (Fin n)) : #(crossing A) = #A * (n - #A) := by
  classical
  rw [crossing, card_image_of_injOn, card_product, card_compl, Fintype.card_fin]
  rintro ⟨u, v⟩ h ⟨u', v'⟩ h' he
  simp only [coe_product, Set.mem_prod, mem_coe, mem_compl] at h h'
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd h.1 h'.2

private theorem crossing_subset_pairs (A : Finset (Fin n)) : crossing A ⊆ pairs n := fun e he => by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_crossing.1 he
  rw [mem_pairs, Sym2.mk_isDiag_iff]
  rintro rfl
  exact hv hu

/-- A component with `s` points is spanned by a tree of order `s`; no edge of the graph joins the
points of the tree with the other points. -/
private theorem exists_spanning_tree {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent) :
    ∃ S ∈ trees C.supp.ncard n, S.edgeSet ⊆ G.edgeSet ∧ S.verts = C.supp := by
  have hc : (G.induce C.supp).Connected := C.connected_toSimpleGraph
  obtain ⟨T, hT, hTt⟩ := hc.exists_isTree_le
  let S : (⊤ : SimpleGraph (Fin n)).Subgraph :=
    { verts := C.supp
      Adj := fun u v => ∃ (hu : u ∈ C.supp) (hv : v ∈ C.supp), T.Adj ⟨u, hu⟩ ⟨v, hv⟩
      adj_sub := fun ⟨hu, hv, h⟩ => fun he => h.ne (Subtype.ext he)
      edge_vert := fun ⟨hu, _, _⟩ => hu
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩ }
  have hS : S.coe = T := by
    ext a b
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨a.2, b.2, h⟩⟩
  refine ⟨S, ⟨by rw [hS]; exact hTt, rfl⟩, ?_, rfl⟩
  rintro ⟨u, v⟩ ⟨hu, hv, h⟩
  exact hT h

/-- The probability that `Γ_{n,N}` has a component with `s` points is at most the mean number of the
trees that span such a component. -/
theorem prob_exists_component_le {s : ℕ} (hs : 1 ≤ s) (hN : s - 1 ≤ N) :
    prob n N (fun G => ∃ C : G.ConnectedComponent, C.supp.ncard = s) ≤
      n.choose s * (s : ℝ) ^ (s - 2) *
        (((n.choose 2 - (s - 1) - s * (n - s)).choose (N - (s - 1)) : ℝ) /
          (n.choose 2).choose N) := by
  classical
  have hfin : (trees s n).Finite := Set.toFinite _
  have h1 : ∀ S ∈ hfin.toFinset,
      prob n N (fun G => ((S.edgeSet.toFinset : Finset _) : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
        Disjoint ((crossing S.verts.toFinset : Finset _) : Set (Sym2 (Fin n))) G.edgeSet) =
      ((n.choose 2 - (s - 1) - s * (n - s)).choose (N - (s - 1)) : ℝ) / (n.choose 2).choose N := by
    intro S hS
    have hS : S ∈ trees s n := hfin.mem_toFinset.1 hS
    have h2 : #S.edgeSet.toFinset = s - 1 := by
      rw [← Set.ncard_eq_toFinset_card']; exact ncard_edgeSet_of_mem_trees hS
    have h3 : #(crossing S.verts.toFinset) = s * (n - s) := by
      rw [card_crossing, ← Set.ncard_eq_toFinset_card', hS.2]
    have h4 : S.edgeSet.toFinset ⊆ pairs n := fun e he => by
      rw [pairs, SimpleGraph.mem_edgeFinset]
      exact S.edgeSet_subset (Set.mem_toFinset.1 he)
    have h5 : Disjoint S.edgeSet.toFinset (crossing S.verts.toFinset) := by
      rw [Finset.disjoint_left]
      intro e he he'
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_crossing.1 he'
      exact hv (Set.mem_toFinset.2 (S.edge_vert (Set.mem_toFinset.1 he : S.Adj u v).symm))
    rw [prob_edges h4 (crossing_subset_pairs _) h5 (by rw [h2]; exact hN), h2, h3]
  have h2 : prob n N (fun G => ∃ C : G.ConnectedComponent, C.supp.ncard = s) ≤
      prob n N fun G => ∃ S ∈ hfin.toFinset,
        ((S.edgeSet.toFinset : Finset _) : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
          Disjoint ((crossing S.verts.toFinset : Finset _) : Set (Sym2 (Fin n))) G.edgeSet := by
    refine prob_mono fun G _ ⟨C, hC⟩ => ?_
    obtain ⟨S, hS, hSG, hSC⟩ := exists_spanning_tree C
    rw [hC] at hS
    refine ⟨S, hfin.mem_toFinset.2 hS, by simpa using hSG, Set.disjoint_left.2 fun e he heG => ?_⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_crossing.1 (mem_coe.1 he)
    rw [Set.mem_toFinset, hSC] at hu hv
    exact hv (C.mem_supp_of_adj_mem_supp hu heG)
  refine h2.trans ((prob_exists_le _ _).trans ?_)
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin,
    ncard_trees hs]
  push_cast
  exact le_rfl

/-- `s - 1` edges of a tree of order `s ≥ 1` and the `s (n - s)` pairs with one point in the tree
are at most all pairs. -/
private theorem crossing_add_le {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    s * (n - s) + (s - 1) ≤ n.choose 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hsn
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hs
  have h1 : (w : ℝ) ≤ (w : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero w
  have h2 : (0 : ℝ) ≤ (m : ℝ) * (m - 1) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  have : (((1 + w) * (1 + w + m - (1 + w)) + (1 + w - 1) : ℕ) : ℝ) ≤
      (((1 + w + m).choose 2 : ℕ) : ℝ) := by
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.cast_choose_two]
    push_cast
    nlinarith
  exact_mod_cast this

/-- The mean number of trees that span a component with `s ≤ n / 2` points is at most
`(n² / 4N) (4 e^{3/2} (N/n) e^{-N/n})^s`. -/
theorem prob_exists_component_le_pow {s : ℕ} (hs : 1 ≤ s) (hsn : 2 * s ≤ n) (hN : s ≤ N)
    (h : N ≤ n.choose 2) :
    prob n N (fun G => ∃ C : G.ConnectedComponent, C.supp.ncard = s) ≤
      (n : ℝ) ^ 2 / (4 * N) * (4 * Real.exp (3 / 2) * (N / n * Real.exp (-(N / n)))) ^ s := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsn' : 2 * (s : ℝ) ≤ n := by exact_mod_cast hsn
  have hcr := crossing_add_le hs (by omega : s ≤ n)
  set M := n.choose 2 with hM
  have hMr : (M : ℝ) = n * (n - 1) / 2 := by rw [hM, Nat.cast_choose_two]
  have hM1 : (n : ℝ) ^ 2 / 4 ≤ M := by rw [hMr]; nlinarith
  have hM2 : (M : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [hMr]; nlinarith
  have hM0 : (0 : ℝ) < M := by nlinarith
  refine (prob_exists_component_le hs (by omega)).trans ?_
  -- the number of trees
  have h1 : (n.choose s : ℝ) * (s : ℝ) ^ (s - 2) ≤ (n * Real.exp 1) ^ s := by
    have h2 : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s n
    have h3 : (s : ℝ) ^ s / s.factorial ≤ Real.exp s :=
      Real.pow_div_factorial_le_exp (s : ℝ) hs0.le s
    have h4 : (s : ℝ) ^ (s - 2) ≤ (s : ℝ) ^ s :=
      pow_le_pow_right₀ (by exact_mod_cast hs) (Nat.sub_le s 2)
    calc (n.choose s : ℝ) * (s : ℝ) ^ (s - 2) ≤ (n : ℝ) ^ s / s.factorial * (s : ℝ) ^ s := by gcongr
      _ = (n : ℝ) ^ s * ((s : ℝ) ^ s / s.factorial) := by ring
      _ ≤ (n : ℝ) ^ s * Real.exp s := by gcongr
      _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul, mul_one]
  -- the edges of the tree
  have h2 : (N.descFactorial (s - 1) : ℝ) / M.descFactorial (s - 1) ≤
      (4 * N / (n : ℝ) ^ 2) ^ s * ((n : ℝ) ^ 2 / (4 * N)) := by
    refine (descFactorial_div_descFactorial_le (by omega) h).trans ?_
    have h3 : (N : ℝ) / M ≤ 4 * N / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hM0 (by positivity)]
      nlinarith
    calc ((N : ℝ) / M) ^ (s - 1) ≤ (4 * N / (n : ℝ) ^ 2) ^ (s - 1) := by gcongr
      _ = _ := by
        obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hs
        rw [Nat.add_sub_cancel_left, pow_add, pow_one]
        field_simp
  -- the pairs that join the tree with the other points
  have h3 : (((M - (s - 1) - s * (n - s) : ℕ) : ℝ) / (M - (s - 1) : ℕ)) ^ (N - (s - 1)) ≤
      Real.exp (-(s * (N / n)) + s / 2) := by
    have hc : ((s * (n - s) : ℕ) : ℝ) = s * (n - s) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    have hc0 : (0 : ℝ) < s * (n - s) := mul_pos hs0 (by linarith)
    have hcM : ((s * (n - s) : ℕ) : ℝ) ≤ (M - (s - 1) : ℕ) := by exact_mod_cast (by omega)
    have hd : (0 : ℝ) < (M - (s - 1) : ℕ) := by rw [hc] at hcM; linarith
    have hdM : ((M - (s - 1) : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le _ _
    have h4 : (s : ℝ) / n ≤ (s * (n - s)) / (M - (s - 1) : ℕ) := by
      calc (s : ℝ) / n ≤ (s * (n - s)) / M := by
            rw [div_le_div_iff₀ hn0 hM0]
            have : (M : ℝ) ≤ (n - s) * n := by nlinarith
            calc (s : ℝ) * M ≤ s * ((n - s) * n) := by gcongr
              _ = _ := by ring
        _ ≤ _ := by gcongr
    have h5 : ((M - (s - 1) - s * (n - s) : ℕ) : ℝ) / (M - (s - 1) : ℕ) ≤ Real.exp (-(s / n)) := by
      rw [Nat.cast_sub (by omega), hc, sub_div, div_self hd.ne']
      have := Real.add_one_le_exp (-((s : ℝ) / n))
      linarith
    refine (pow_le_pow_left₀ (by positivity) h5 _).trans ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    have h6 : (N : ℝ) - s ≤ ((N - (s - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hs]; push_cast; linarith
    have h7 : (0 : ℝ) ≤ s / n := by positivity
    have h8 : (s : ℝ) * (s / n) ≤ s / 2 := by
      have : (s : ℝ) / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
      nlinarith
    have h9 : (s : ℝ) * (N / n) = N * (s / n) := by ring
    rw [h9]
    nlinarith
  calc _ ≤ (n * Real.exp 1) ^ s * ((N.descFactorial (s - 1) : ℝ) / M.descFactorial (s - 1) *
        (((M - (s - 1) - s * (n - s) : ℕ) : ℝ) / (M - (s - 1) : ℕ)) ^ (N - (s - 1))) := by
        gcongr
        exact choose_div_choose_le (by omega) h (by omega)
    _ ≤ (n * Real.exp 1) ^ s * ((4 * N / (n : ℝ) ^ 2) ^ s * ((n : ℝ) ^ 2 / (4 * N)) *
        Real.exp (-(s * (N / n)) + s / 2)) := by gcongr
    _ = _ := by
      have h4 : Real.exp (-(s * (N / n)) + s / 2) =
          Real.exp (-(N / n)) ^ s * Real.exp (1 / 2) ^ s := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1; ring
      have h5 : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      rw [h4, h5]
      have h6 : (4 * (Real.exp 1 * Real.exp (1 / 2)) * (N / n * Real.exp (-(N / n)))) =
          (n * Real.exp 1) * (4 * N / (n : ℝ) ^ 2) * Real.exp (-(N / n)) * Real.exp (1 / 2) := by
        field_simp
      rw [h6, mul_pow, mul_pow, mul_pow]
      ring

/-! ### The random graph with about `(1/2) n log n` edges -/

/-- A component with one or two points is a tree. -/
theorem isTree_of_ncard_le_two {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent)
    (h : C.supp.ncard ≤ 2) : (G.induce C.supp).IsTree := by
  classical
  have hc : (G.induce C.supp).Connected := C.connected_toSimpleGraph
  have h1 := hc.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card (G.induce C.supp).edgeSet ≤ (C.supp.ncard).choose 2 := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Set.ncard_eq_toFinset_card',
      Set.toFinset_card]
    exact SimpleGraph.card_edgeFinset_le_card_choose_two
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨hc, le_antisymm ?_ h1⟩
  have h3 : 0 < C.supp.ncard := (Set.ncard_pos (Set.toFinite _)).2 C.nonempty_supp
  have h4 : ∀ s : ℕ, 0 < s → s ≤ 2 → s.choose 2 + 1 ≤ s := fun s _ _ => by
    interval_cases s <;> decide
  have h5 := h4 _ h3 h
  rw [Nat.card_coe_set_eq C.supp]
  omega

/-- `N / n` tends to infinity and `n e^{-2N/n}` tends to `e^{-2y}`. -/
private theorem orders_of_connected {y : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ => (N n - 1 / 2 * n * Real.log n) / n) atTop (𝓝 y)) :
    Tendsto (fun n => (N n : ℝ) / n) atTop atTop ∧
      Tendsto (fun n => n * Real.exp (-(2 * (N n / n)))) atTop (𝓝 (Real.exp (-2 * y))) := by
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  constructor
  · refine (tendsto_atTop_add_right_of_le' _ (y - 1) (hL.const_mul_atTop one_half_pos)
      (hN.eventually_const_le (sub_one_lt y))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    ring
  · refine ((Real.continuous_exp.tendsto _).comp (hN.const_mul (-2))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ∀ x : ℝ, n * Real.exp x = Real.exp (Real.log n + x) := fun x => by
      rw [Real.exp_add, Real.exp_log hn0]
    simp only [Function.comp]
    rw [h1]
    congr 1
    field_simp
    ring

/-- If `N(n) = (1/2) n log n + yn + o(n)`, the probability that `Γ_{n,N}` has a component with at
least two and at most `n / 2` points tends to `0`. -/
theorem tendsto_prob_exists_component {y : ℝ} {N : ℕ → ℕ} (hadm : Admissible N)
    (hN : Tendsto (fun n : ℕ => (N n - 1 / 2 * n * Real.log n) / n) atTop (𝓝 y)) :
    Tendsto (fun n => prob n (N n) fun G =>
      ∃ C : G.ConnectedComponent, 2 ≤ C.supp.ncard ∧ 2 * C.supp.ncard ≤ n) atTop (𝓝 0) := by
  obtain ⟨ht, hexp⟩ := orders_of_connected hN
  -- the isolated trees of order `2`
  obtain ⟨C₂, hC0, hC₂⟩ := mean_choose_treeCount_le (k := 2) (by norm_num)
  have h2 : Tendsto (fun n => C₂ * treeMean 2 n (N n)) atTop (𝓝 0) := by
    have h3 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (ht.const_mul_atTop two_pos)).mul hexp
    have h4 := (h3.mul_const (1 / 2)).const_mul C₂
    simp only [zero_mul, mul_zero] at h4
    refine h4.congr fun n => ?_
    have h5 : Real.exp (-(2 * (2 * N n / n))) =
        Real.exp (-(2 * (N n / n))) * Real.exp (-(2 * (N n / n))) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [Function.comp, treeMean, m, Nat.cast_ofNat, h5, Nat.sub_self, pow_zero,
      Nat.factorial_two, show 2 - 1 = 1 from rfl, pow_one]
    ring
  -- the larger components
  set q : ℕ → ℝ := fun n => 4 * Real.exp (3 / 2) * (N n / n * Real.exp (-(N n / n))) with hq
  have hq0 : ∀ n, 0 ≤ q n := fun n => by positivity
  have hqlim : Tendsto q atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul
      (4 * Real.exp (3 / 2))
  have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / (4 * N n) * (2 * q n ^ 3)) atTop (𝓝 0) := by
    have h4 := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht).mul hexp).const_mul
      ((4 * Real.exp (3 / 2)) ^ 3 / 2)
    simp only [zero_mul, mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0, ht.eventually_gt_atTop 0] with n hn hn'
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hN0 : (0 : ℝ) < N n := by
      rcases (Nat.cast_nonneg (N n) : (0 : ℝ) ≤ N n).eq_or_lt with h | h
      · rw [← h] at hn'; simp at hn'
      · exact h
    have h5 : Real.exp (-(2 * (N n / n) : ℝ)) = Real.exp (-(N n / n)) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    simp only [Function.comp, hq, h5]
    field_simp
    ring
  have h4 := h2.add h3
  rw [add_zero] at h4
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ h4
  filter_upwards [hadm, eventually_ge_atTop 2, ht.eventually_ge_atTop 1,
    hqlim.eventually_le_const one_half_pos] with n hn hn2 hNn hqn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnN : n ≤ N n := by
    rw [le_div_iff₀ hn0, one_mul] at hNn
    exact_mod_cast hNn
  have h5 : prob n (N n) (fun G => ∃ C : G.ConnectedComponent, C.supp.ncard = 2) ≤
      C₂ * treeMean 2 n (N n) := by
    have h6 := hC₂ 1 n (N n) (by omega) hn
    simp only [Nat.choose_one_right, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h6
    refine (prob_mono fun G _ ⟨C, hC⟩ => ?_).trans ((prob_pos_le_mean (treeCount 2)).trans h6)
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨C, hC, isTree_of_ncard_le_two C hC.le⟩
  have h6 : prob n (N n) (fun G => ∃ s ∈ ({s ∈ Ico 3 (n + 1) | 2 * s ≤ n} : Finset ℕ),
      ∃ C : G.ConnectedComponent, C.supp.ncard = s) ≤
        (n : ℝ) ^ 2 / (4 * N n) * (2 * q n ^ 3) := by
    refine (prob_exists_le _ _).trans ?_
    calc ∑ s ∈ ({s ∈ Ico 3 (n + 1) | 2 * s ≤ n} : Finset ℕ),
          prob n (N n) (fun G => ∃ C : G.ConnectedComponent, C.supp.ncard = s)
        ≤ ∑ s ∈ ({s ∈ Ico 3 (n + 1) | 2 * s ≤ n} : Finset ℕ),
          (n : ℝ) ^ 2 / (4 * N n) * q n ^ s := by
          refine sum_le_sum fun s hs => ?_
          obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
          have := (mem_Ico.1 hs1).1
          exact prob_exists_component_le_pow (by omega) hs2 (by omega) hn
      _ ≤ ∑ s ∈ Ico 3 (n + 1), (n : ℝ) ^ 2 / (4 * N n) * q n ^ s :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ =>
            mul_nonneg (by positivity) (pow_nonneg (hq0 n) s)
      _ = (n : ℝ) ^ 2 / (4 * N n) * ∑ s ∈ Ico 3 (n + 1), q n ^ s := by rw [mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (geom_sum_Ico_le_of_lt_one (hq0 n) (by linarith)).trans ?_
          rw [div_le_iff₀ (by linarith)]
          nlinarith [pow_nonneg (hq0 n) 3]
  refine ((prob_mono fun G _ ⟨C, hC2, hCn⟩ => ?_).trans (prob_or_le _ _)).trans (add_le_add h5 h6)
  rcases hC2.eq_or_lt with h | h
  · exact Or.inl ⟨C, h.symm⟩
  · exact Or.inr ⟨_, mem_filter.2 ⟨mem_Ico.2 ⟨h, by omega⟩, hCn⟩, C, rfl⟩

/-- A graph with at least two points and without isolated points that is not connected has a
component with at least two points and at most half of all points. -/
theorem exists_component_of_not_connected {G : SimpleGraph (Fin n)} (hn : 2 ≤ n)
    (h1 : treeCount 1 G = 0) (h : ¬ G.Connected) :
    ∃ C : G.ConnectedComponent, 2 ≤ C.supp.ncard ∧ 2 * C.supp.ncard ≤ n := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨u, v, huv⟩ : ∃ u v, ¬ G.Reachable u v := by
    by_contra hcon
    push Not at hcon
    exact h ⟨hcon⟩
  have hne : G.connectedComponentMk u ≠ G.connectedComponentMk v := fun he =>
    huv (SimpleGraph.ConnectedComponent.eq.1 he)
  have hd := SimpleGraph.pairwise_disjoint_supp_connectedComponent G hne
  have h2 : (G.connectedComponentMk u).supp.ncard + (G.connectedComponentMk v).supp.ncard ≤ n := by
    rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
    have := Set.ncard_le_ncard (Set.subset_univ
      ((G.connectedComponentMk u).supp ∪ (G.connectedComponentMk v).supp))
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have h3 : ∀ C : G.ConnectedComponent, 2 ≤ C.supp.ncard := fun C => by
    have h4 : 0 < C.supp.ncard := (Set.ncard_pos (Set.toFinite _)).2 C.nonempty_supp
    by_contra h5
    have h6 : C.supp.ncard = 1 := by omega
    have h7 : 0 < treeCount 1 G :=
      (Set.ncard_pos (Set.toFinite _)).2 ⟨C, h6, isTree_of_ncard_le_two C (by omega)⟩
    omega
  rcases le_total (G.connectedComponentMk u).supp.ncard (G.connectedComponentMk v).supp.ncard
    with h4 | h4
  · exact ⟨G.connectedComponentMk u, h3 _, by omega⟩
  · exact ⟨G.connectedComponentMk v, h3 _, by omega⟩

/-- A connected graph with at least two points has no isolated point. -/
theorem treeCount_one_of_connected {G : SimpleGraph (Fin n)} (hn : 2 ≤ n) (h : G.Connected) :
    treeCount 1 G = 0 := by
  rw [treeCount, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  rintro C ⟨hC, -⟩
  have h1 : C.supp = Set.univ := by
    induction C using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      ext v
      simp only [Set.mem_univ, iff_true]
      exact SimpleGraph.ConnectedComponent.eq.2 (h.preconnected v u)
  rw [h1, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hC
  omega

end Erdos1960
