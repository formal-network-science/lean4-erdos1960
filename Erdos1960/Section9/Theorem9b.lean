module

public import Erdos1960.Model.Exploration
public import Erdos1960.Section7.Theorem7c
public import Erdos1960.Section9.Theorem9a

/-! # Section 9: Theorem 9b

The size of the greatest component of `Γ_{n,N}`: of order `log n` for `N ~ cn` with `c < 1/2`, of
order `n^{2/3}` for `N = n/2 + O(n^{2/3})`, and asymptotically `G(c) n` for `c > 1/2`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

variable {c : ℝ} {N : ℕ → ℕ}

/-! ### The greatest component, and the function `G` -/

/-- A component has at most as many points as the greatest one. -/
theorem Section9.ncard_supp_le_greatestComponent {n : ℕ} {G : SimpleGraph (Fin n)}
    (C : G.ConnectedComponent) : C.supp.ncard ≤ greatestComponent G :=
  le_ciSup (f := fun C : G.ConnectedComponent => C.supp.ncard) (Set.finite_range _).bddAbove C

/-- Some component has the greatest number of points. -/
theorem Section9.exists_ncard_eq_greatestComponent {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    ∃ C : G.ConnectedComponent, C.supp.ncard = greatestComponent G := by
  have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨0, hn⟩⟩
  exact exists_eq_ciSup_of_finite (f := fun C : G.ConnectedComponent => C.supp.ncard)

/-- An isolated tree has at most as many points as the greatest one. -/
theorem Section9.ncard_supp_le_greatestTree {n : ℕ} {G : SimpleGraph (Fin n)}
    {C : G.ConnectedComponent} (hC : (G.induce C.supp).IsTree) : C.supp.ncard ≤ greatestTree G := by
  refine le_csSup ⟨n, ?_⟩ ?_
  · rintro k hk
    obtain ⟨D, hD, -⟩ := Set.nonempty_of_ncard_ne_zero (Nat.pos_iff_ne_zero.1 hk)
    rw [← hD]
    have := Set.ncard_le_card D.supp
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  · exact (Set.ncard_pos (Set.toFinite _)).2 ⟨C, rfl, hC⟩

/-- `0 < G(c) < 1` for `c > 1/2`. -/
private theorem giant_mem_Ioo {c : ℝ} (hc : 1 / 2 < c) : 0 < giant c ∧ giant c < 1 := by
  obtain ⟨h1, h2, -⟩ := (x_eq_root (by linarith) hc.ne').1
  have hc2 : 0 < 2 * c := by linarith
  constructor
  · rw [giant, sub_pos, div_lt_one hc2]; linarith
  · rw [giant, sub_lt_self_iff]; exact div_pos h1 hc2

/-- `G(c)` is continuous, because the series of `x(c)` converges uniformly. -/
theorem Section9.continuousAt_giant {c : ℝ} (hc : 0 < c) : ContinuousAt giant c := by
  have hx : ContinuousOn x (Set.Ici 0) := by
    refine continuousOn_tsum (u := fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ k / (k + 1).factorial *
      (2 * (1 / 2) * Real.exp (-2 * (1 / 2))) ^ (k + 1)) (fun k => ?_)
      (hasSum_x (by norm_num)).summable fun k c hc => ?_
    · fun_prop
    · rw [Set.mem_Ici] at hc
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
      have h1 := Real.add_one_le_exp (2 * c - 1)
      have h2 : Real.exp (-2 * (1 / 2)) = Real.exp (2 * c - 1) * Real.exp (-2 * c) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have h1 : ContinuousAt x c := hx.continuousAt (Ici_mem_nhds hc)
  exact continuousAt_const.sub (h1.div (by fun_prop) (by linarith))

/-! ### Theorem 9b -/

/-- **Theorem 9b** (`thm:9b`). Let `ϱ_{n,N}` denote the size of the greatest component of `Γ_{n,N}`.
If `N(n) ~ cn` with `c > 1/2`, then for any `η > 0` the quotient `ϱ_{n,N(n)} / n` differs from
`G(c) = 1 - x(c) / 2c` by less than `η`, with probability tending to `1`. -/
theorem theorem9b (hc : 1 / 2 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {η : ℝ}
    (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => |(greatestComponent G : ℝ) / n - giant c| < η) atTop
      (𝓝 1) := by
  classical
  have hc0 : 0 < c := by linarith
  have hadm := Section9.admissible_of_tendsto hN
  have hG0 : 0 < giant c := (giant_mem_Ioo hc).1
  -- the upper bound, from (9.5)
  have hup : Tendsto (fun n => prob n (N n) fun G =>
      (greatestComponent G : ℝ) < (giant c + η) * n) atTop (𝓝 1) := by
    obtain ⟨A, hA, hA0⟩ := (((Section9.tendsto_f_giant hc0).eventually_lt_const
      (by linarith : giant c < giant c + η / 2)).and (eventually_ge_atTop 0)).exists
    have hf := f_pos (A := A) hc0
    refine Section9.tendsto_prob_one_mono (equation9_5 (A := A) hc0 hN
      (by positivity : 0 < η / (2 * f A c))) ?_
    filter_upwards [eventually_ge_atTop 1, ((tendsto_natCast_atTop_atTop
      (R := ℝ)).const_mul_atTop hη).eventually_gt_atTop A] with n hn hnA G _ h
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨C, hC⟩ := Section9.exists_ncard_eq_greatestComponent hn G
    rw [← hC]
    rcases le_or_gt (C.supp.ncard : ℝ) A with h1 | h1
    · nlinarith
    · have h2 : (C.supp.ncard : ℝ) ≤ (largePoints A G).ncard := by
        refine Nat.cast_le.2 (Set.ncard_le_ncard (fun v hv => ?_) (Set.toFinite _))
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv
        change A < (G.connectedComponentMk v).supp.ncard
        rw [hv]; exact h1
      have h3 : η / (2 * f A c) * (n * f A c) = η / 2 * n := by field_simp
      rw [h3] at h
      nlinarith [(abs_lt.1 h).2]
  -- the lower bound, from Theorem 9a
  have hlow : Tendsto (fun n => prob n (N n) fun G =>
      (giant c - η) * n < (greatestComponent G : ℝ)) atTop (𝓝 1) := by
    set δ := min (η / 4) (1 / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
    have hδη : δ ≤ η / 4 := min_le_left _ _
    -- `ε` is so small that `G(c - ε)` is near `G(c)`
    obtain ⟨ε, hε, hcε, hGε⟩ :
        ∃ ε : ℝ, 0 < ε ∧ 1 / 2 < c - ε ∧ giant c - η / 2 < giant (c - ε) := by
      have h1 : Tendsto (fun ε : ℝ => c - ε) (𝓝[>] 0) (𝓝 c) := by
        have : Tendsto (fun ε : ℝ => c - ε) (𝓝 0) (𝓝 (c - 0)) := tendsto_const_nhds.sub tendsto_id
        rw [sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h2 := (Section9.continuousAt_giant hc0).tendsto.comp h1
      obtain ⟨ε, ⟨h3, h4⟩, h5⟩ := (((h1.eventually_const_lt hc).and
        (h2.eventually_const_lt (by linarith : giant c - η / 2 < giant c))).and
          self_mem_nhdsWithin).exists
      exact ⟨ε, h5, h3, h4⟩
    have hcε0 : 0 < c - ε := by linarith
    set A := 50 / (ε ^ 2 * δ ^ 2)
    have hA0 : 0 ≤ A := by positivity
    let N₁ : ℕ → ℕ := fun n => ⌊(c - ε) * (n : ℝ)⌋₊
    have hN₁ : Tendsto (fun n => (N₁ n : ℝ) / n) atTop (𝓝 (c - ε)) :=
      (tendsto_nat_floor_mul_div_atTop hcε0.le).comp tendsto_natCast_atTop_atTop
    have hadm₁ := Section9.admissible_of_tendsto hN₁
    have h1 := (theorem9a hε hcε.le hδ0 (by linarith) le_rfl hN₁ hN).const_sub 1
    have h2 := (Section9.tendsto_prob_one_iff hadm₁).1 (equation9_5 (A := A) hcε0 hN₁ hδ0)
    rw [sub_self] at h1
    have h3 := h1.add h2
    rw [add_zero] at h3
    rw [Section9.tendsto_prob_one_iff hadm]
    refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ h3
    filter_upwards [hadm, hadm₁, eventually_ge_atTop 1] with n hn hn₁ hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [← process hn, ← process hn₁, ← probOrder_not]
    refine (probOrder_mono fun σ hσ => ?_).trans (probOrder_or_le _ _)
    by_contra h4
    rw [not_or, not_not, not_not] at h4
    obtain ⟨⟨C, hC⟩, h5⟩ := h4
    refine hσ ?_
    have h6 : (largePoints A (σ.graph (N₁ n)) ∩ C.supp).ncard ≤ greatestComponent (σ.graph (N n)) :=
      (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans
        (Section9.ncard_supp_le_greatestComponent C)
    have h7 : ((largePoints A (σ.graph (N₁ n)) ∩ C.supp).ncard : ℝ) ≤
        greatestComponent (σ.graph (N n)) := by exact_mod_cast h6
    have h8 := giant_le_f (A := A) hcε0
    have h9 := (giant_mem_Ioo hcε)
    have h10 := (abs_lt.1 h5).1
    set H : ℝ := ((largePoints A (σ.graph (N₁ n))).ncard : ℝ)
    have h11 : (1 - δ) * (n * giant (c - ε)) ≤ H := by
      have : (1 - δ) * (n * giant (c - ε)) ≤ (1 - δ) * (n * f A (c - ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 hn0.le) (by linarith)
      linarith
    have h12 : (1 - δ) * ((1 - δ) * (n * giant (c - ε))) ≤ (1 - δ) * H :=
      mul_le_mul_of_nonneg_left h11 (by linarith)
    have h13 : giant c - η ≤ (1 - δ) * ((1 - δ) * giant (c - ε)) := by nlinarith [h9.1, h9.2]
    calc (giant c - η) * n ≤ (1 - δ) * ((1 - δ) * giant (c - ε)) * n :=
          mul_le_mul_of_nonneg_right h13 hn0.le
      _ = (1 - δ) * ((1 - δ) * (n * giant (c - ε))) := by ring
      _ ≤ (1 - δ) * H := h12
      _ < _ := hC.trans_le h7
  refine Section9.tendsto_prob_one_mono (Section9.tendsto_prob_one_and hup hlow hadm) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn G _ h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := (div_lt_iff₀ hn0).2 h.1
  have h2 := (lt_div_iff₀ hn0).2 h.2
  rw [abs_lt]; constructor <;> linarith

/-- **Section 9** (`s9:giant`). `0 < G(c) < 1` for `c > 1/2`, and `G(c)` tends to `1` when `c` tends
to infinity. -/
theorem giant_pos_lt_one : (∀ c : ℝ, 1 / 2 < c → 0 < giant c ∧ giant c < 1) ∧
    Tendsto giant atTop (𝓝 1) := by
  refine ⟨fun c hc => giant_mem_Ioo hc, ?_⟩
  have h := tendsto_x_div.const_sub 1
  rwa [sub_zero] at h

/-- `(1/α_n) (log n - (5/2) log log n)` is asymptotically `(log n) / α`, for `α_n = α(N(n)/n)`. -/
private theorem tendsto_treeSize_div_log (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => treeSize (alpha (N n / n)) n / Real.log n) atTop
      (𝓝 (1 / alpha c)) := by
  have hα : 0 < alpha c := (equation7_3 hc).2 hc'
  have hlogt : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n => alpha (N n / n)) atTop (𝓝 (alpha c)) := by
    have : ContinuousAt alpha c := by
      unfold alpha
      have h2 : (2 : ℝ) * c ≠ 0 := by positivity
      fun_prop (disch := assumption)
    exact this.tendsto.comp hN
  have h2 : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogt
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).div h1 hα.ne' |>.mul
    ((h2.const_mul (5 / 2)).const_sub 1)
  rw [mul_zero, sub_zero, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [hlogt.eventually_gt_atTop 0] with n hn
  rw [treeSize]
  simp only [Pi.div_apply]
  field_simp

/-- The points that belong to isolated trees of order greater than `T_n` are only `o(n)`, for any
sequence `T_n` tending to infinity. The mean number of the points in isolated trees is
asymptotically `n x(c) / 2c` by Theorem 4b, and by (4.10) the trees of order at most `K` contain
already all but a small part of it, if `K` is large. -/
theorem Section9.tendsto_prob_points_large_trees (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => η * n ≤
      ({v : Fin n | (G.induce (G.connectedComponentMk v).supp).IsTree ∧
        T n < (G.connectedComponentMk v).supp.ncard}.ncard : ℝ)) atTop (𝓝 0) := by
  have hc0 : 0 < c := by linarith
  set g : ℕ → ℝ := fun k => k * (1 / (2 * c) * ((k : ℝ) ^ (k - 2) / k.factorial *
    (2 * c * Real.exp (-2 * c)) ^ k)) with hg
  -- the sum of the series in (4.10)
  have hsum : Tendsto (fun K => ∑ k ∈ Finset.Icc 1 K, g k) atTop (𝓝 (x c / (2 * c))) := by
    have h1 := ((hasSum_x hc0.le).tendsto_sum_nat).const_mul (1 / (2 * c))
    rw [one_div_mul_eq_div] at h1
    refine h1.congr fun K => ?_
    have h2 := sum_Icc_one_eq (fun k : ℕ => (k : ℝ) ^ (k - 1) / k.factorial *
      (2 * c * Real.exp (-2 * c)) ^ k) K
    simp only [Nat.add_sub_cancel] at h2
    rw [← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 := (Finset.mem_Icc.1 hk).1
    have h3 : (k : ℝ) ^ (k - 1) = k * (k : ℝ) ^ (k - 2) := by
      rcases Nat.lt_or_ge k 2 with h | h
      · obtain rfl : k = 1 := by omega
        simp
      · rw [show k - 1 = k - 2 + 1 by omega, pow_succ]; ring
    simp only [hg, h3]; ring
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (prob_nonneg _), fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := (hsum.eventually (lt_mem_nhds (sub_lt_self (x c / (2 * c))
    (mul_pos hε hη)))).exists
  -- the mean number of the points in the trees of order greater than `K`
  have h4 : Tendsto (fun n => (mean n (N n) fun G => (treePoints G : ℝ)) / n -
      ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * (1 / (n : ℝ) * mean n (N n) fun G => (treeCount k G : ℝ)))
      atTop (𝓝 (x c / (2 * c) - ∑ k ∈ Finset.Icc 1 K, g k)) := by
    have h5 := theorem4b hc0 hN
    rw [ite_eq_right (not_le.2 hc)] at h5
    exact h5.sub (tendsto_finsetSum _ fun k hk =>
      (equation4_10 (Finset.mem_Icc.1 hk).1 hc0 hN).const_mul (k : ℝ))
  filter_upwards [h4.eventually (gt_mem_nhds (show _ < ε * η by linarith)),
    hT.eventually_ge_atTop (K : ℝ), eventually_ge_atTop (K + 1)] with n h5 h6 h7
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h8 : mean n (N n) (fun G => (treePointsFrom (K + 1) G : ℝ)) =
      (mean n (N n) fun G => (treePoints G : ℝ)) -
        ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * mean n (N n) fun G => (treeCount k G : ℝ) := by
    simp_rw [← mean_const_mul]
    rw [← mean_sum, ← mean_sub]
    refine mean_congr fun G _ => ?_
    have h9 : treePoints G = ∑ k ∈ Finset.Icc 1 K, k * treeCount k G +
        treePointsFrom (K + 1) G := by
      rw [equation4_8, treePointsFrom_eq, ← Finset.sum_union]
      · exact Finset.sum_congr (by ext; simp; omega) fun _ _ => rfl
      · exact Finset.disjoint_left.2 fun k h1 h2 => by simp at h1 h2; omega
    rw [h9]; push_cast; ring
  have h10 : mean n (N n) (fun G => (treePointsFrom (K + 1) G : ℝ)) / n < ε * η := by
    refine lt_of_eq_of_lt ?_ h5
    rw [h8, sub_div, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  calc prob n (N n) (fun G => η * n ≤ ({v : Fin n |
        (G.induce (G.connectedComponentMk v).supp).IsTree ∧
          T n < (G.connectedComponentMk v).supp.ncard}.ncard : ℝ))
      ≤ prob n (N n) fun G => η * n ≤ (treePointsFrom (K + 1) G : ℝ) := by
        refine prob_mono fun G _ h => h.trans ?_
        rw [treePointsFrom]
        refine Nat.cast_le.2 (Set.ncard_le_ncard (fun v hv => ⟨?_, hv.1⟩) (Set.toFinite _))
        exact Nat.succ_le_of_lt (by exact_mod_cast h6.trans_lt hv.2)
    _ ≤ mean n (N n) (fun G => (treePointsFrom (K + 1) G : ℝ)) / (η * n) :=
        prob_le_mean_div (fun G _ => Nat.cast_nonneg _) (by positivity)
    _ < ε := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hn0] at h10
        linarith

/-- **Section 9** (`s9:almost-all`). If `N(n) ~ cn` with `c > 1/2`, all but `o(n)` points of
`Γ_{n,N(n)}` belong either to a component which is a tree, of size at most
`(1/α) (log n - (5/2) log log n)` with `α = 2c - 1 - log 2c`, or to a single component, whose size
divided by `n` differs from `G(c)` by less than `η`.

Departure from the paper: the paper refers to Theorem 6, which is about the number of the
components, and takes the bound for the size of the trees, with a term `O(1)`, from Theorem 7a,
whose bound (7.1) for all the trees needs `α(N(n)/n)` in the place of `α`. Here the points in trees
are counted by (4.22), and those in trees of greater order by Theorem 4b
(`Section9.tendsto_prob_points_large_trees`). -/
theorem almost_all_points (hc : 1 / 2 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => ∃ C₀ : G.ConnectedComponent,
      |(C₀.supp.ncard : ℝ) / n - giant c| < η ∧
      ({v : Fin n | G.connectedComponentMk v ≠ C₀ ∧
        ¬ ((G.induce (G.connectedComponentMk v).supp).IsTree ∧
          ((G.connectedComponentMk v).supp.ncard : ℝ) ≤
            treeSize (alpha c) n)}.ncard : ℝ) < η * n) atTop (𝓝 1) := by
  classical
  have hc0 : 0 < c := by linarith
  have hadm := Section9.admissible_of_tendsto hN
  have hG0 : 0 < giant c := (giant_mem_Ioo hc).1
  have hα : 0 < alpha c := (equation7_3 hc0).2 hc.ne'
  have hlogt : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- the bound for the size of the trees tends to infinity, and it is of smaller order than `n`
  have hT : Tendsto (fun n : ℕ => min (treeSize (alpha c) n) (Real.log n)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => treeSize (alpha c) n) atTop atTop := by
      have h2 : Tendsto (fun n : ℕ => (1 - 5 / 2 * (Real.log (Real.log n) / Real.log n)) *
          Real.log n * (1 / alpha c)) atTop atTop := by
        refine (Tendsto.pos_mul_atTop (C := 1) one_pos ?_ hlogt).atTop_mul_const (by positivity)
        have := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogt).const_mul
          (5 / 2)).const_sub 1
        simpa using this
      refine h2.congr' ?_
      filter_upwards [hlogt.eventually_gt_atTop 0] with n hn
      rw [treeSize]; field_simp
    rw [tendsto_atTop] at h1 hlogt ⊢
    intro b
    filter_upwards [h1 b, hlogt b] with n h1 h2 using le_min h1 h2
  have hsmall : ∀ᶠ n : ℕ in atTop, Real.log n < giant c / 2 * n := by
    filter_upwards [(Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).eventually_lt_const (by positivity : 0 < giant c / 2),
      eventually_ge_atTop 1] with n h3 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact (div_lt_iff₀ hn0).1 h3
  have hη' : 0 < min (η / 3) (giant c / 2) := lt_min (by linarith) (by linarith)
  have h2 : Tendsto (fun n => prob n (N n) fun G => ¬ min (η / 3) (giant c / 2) * n ≤
      ({v : Fin n | (G.induce (G.connectedComponentMk v).supp).IsTree ∧
        min (treeSize (alpha c) n) (Real.log n) <
          (G.connectedComponentMk v).supp.ncard}.ncard : ℝ)) atTop (𝓝 1) := by
    rw [Section9.tendsto_prob_one_iff hadm]
    simpa only [not_not] using Section9.tendsto_prob_points_large_trees hc hN hT hη'
  refine Section9.tendsto_prob_one_mono (Section9.tendsto_prob_one_and (theorem9b hc hN hη')
    (Section9.tendsto_prob_one_and (equation4_22 hc hN (by linarith : 0 < η / 3)) h2 hadm) hadm) ?_
  filter_upwards [hsmall, eventually_ge_atTop 1] with n hs hn G _ h
  obtain ⟨h3, h4, h5⟩ := h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [not_le] at h5
  set L : Set (Fin n) := {v | (G.induce (G.connectedComponentMk v).supp).IsTree ∧
    min (treeSize (alpha c) n) (Real.log n) < (G.connectedComponentMk v).supp.ncard} with hL
  obtain ⟨C₀, hC₀⟩ := Section9.exists_ncard_eq_greatestComponent hn G
  rw [← hC₀, lt_min_iff] at h3
  refine ⟨C₀, h3.1.trans (by linarith), ?_⟩
  -- the greatest component is not a tree, because few points belong to large trees
  have h6 : ¬ (G.induce C₀.supp).IsTree := fun h => by
    have h8 := (abs_lt.1 h3.2).1
    rw [neg_lt_sub_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hn0] at h8
    have h7 : C₀.supp ⊆ L := fun v hv => by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv
      rw [hL, Set.mem_ofPred_eq, hv]
      exact ⟨h, (min_le_right _ _).trans_lt (by linarith)⟩
    have h9 : (C₀.supp.ncard : ℝ) ≤ L.ncard := by
      exact_mod_cast Set.ncard_le_ncard h7 (Set.toFinite _)
    have h10 : min (η / 3) (giant c / 2) * n ≤ giant c / 2 * n := by
      gcongr; exact min_le_right _ _
    linarith
  -- the points that are neither in the greatest component nor in a tree
  set T : Set (Fin n) := {v | (G.induce (G.connectedComponentMk v).supp).IsTree} with hT
  set R : Set (Fin n) := {v : Fin n | G.connectedComponentMk v ≠ C₀ ∧ v ∉ T} with hR
  have hRL : {v : Fin n | G.connectedComponentMk v ≠ C₀ ∧
      ¬ ((G.induce (G.connectedComponentMk v).supp).IsTree ∧
        ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ treeSize (alpha c) n)} ⊆ R ∪ L := by
    rintro v ⟨hv, hv'⟩
    by_cases hvT : v ∈ T
    · exact Or.inr ⟨hvT, (min_le_left _ _).trans_lt (not_le.1 fun h => hv' ⟨hvT, h⟩)⟩
    · exact Or.inl ⟨hv, hvT⟩
  have hsum : T.ncard + (C₀.supp.ncard + R.ncard) ≤ n := by
    have hd : Disjoint C₀.supp R := Set.disjoint_left.2 fun v hv hv' => hv'.1 hv
    rw [← Set.ncard_union_eq hd, ← Set.ncard_union_eq]
    · have := Set.ncard_le_card (T ∪ (C₀.supp ∪ R))
      rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    · refine Set.disjoint_left.2 fun v hv hv' => ?_
      rcases hv' with hv' | hv'
      · rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv'
        rw [← hv'] at h6
        exact h6 hv
      · exact hv'.2 hv
  have hsum' : (treePoints G : ℝ) + (C₀.supp.ncard + R.ncard) ≤ n := by exact_mod_cast hsum
  have h7 := (abs_lt.1 h3.1).1
  have h8 := (abs_lt.1 h4).1
  have h9 : giant c = 1 - x c / (2 * c) := rfl
  have h10 : (treePoints G : ℝ) / n + (C₀.supp.ncard / n + R.ncard / n) ≤ 1 := by
    rw [← add_div, ← add_div, div_le_one hn0]; exact hsum'
  have h11 : (L.ncard : ℝ) / n < η / 3 := by
    rw [div_lt_iff₀ hn0]
    refine h5.trans_le ?_
    gcongr; exact min_le_left _ _
  have h12 : (Set.ncard {v : Fin n | G.connectedComponentMk v ≠ C₀ ∧
      ¬ ((G.induce (G.connectedComponentMk v).supp).IsTree ∧
        ((G.connectedComponentMk v).supp.ncard : ℝ) ≤ treeSize (alpha c) n)} : ℝ) / n ≤
      R.ncard / n + L.ncard / n := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hn0.le
    exact_mod_cast (Set.ncard_le_ncard hRL (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  rw [← div_lt_iff₀ hn0]
  linarith

/-- **Section 9** (`s9:number-of-trees`). If `N(n) ~ cn` with `c > 0`, there are approximately
`(n / 2c) (k^{k-2} / k!) (2c e^{-2c})^k` isolated trees of order `k`. -/
theorem treeCount_law_of_large_numbers (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G => |(treeCount k G : ℝ) / n -
      1 / (2 * c) * ((k : ℝ) ^ (k - 2) / k.factorial * (2 * c * Real.exp (-2 * c)) ^ k)| < η) atTop
      (𝓝 1) := by
  have h1 : m k (2 * c) =
      1 / (2 * c) * ((k : ℝ) ^ (k - 2) / k.factorial * (2 * c * Real.exp (-2 * c)) ^ k) := by
    have h2 : (2 * c) ^ k = 2 * c * (2 * c) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [m, mul_pow (2 * c), h2, ← Real.exp_natCast_mul,
      show (k : ℝ) * (-2 * c) = -(k * (2 * c)) by ring]
    field_simp
  rw [← h1]
  exact Section9.tendsto_prob_treeCount hc hN hk hη

/-- **Section 9** (`s9:summary:subcritical`). For `N(n) ~ cn` with `0 < c < 1/2`, the largest
component is of order `log n`: its size divided by `log n` tends to `1/α` in probability. -/
theorem greatestComponent_subcritical (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => prob n (N n) fun G =>
      |(greatestComponent G : ℝ) / Real.log n - 1 / alpha c| < η) atTop (𝓝 1) := by
  have hadm := Section9.admissible_of_tendsto hN
  have hlogt : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hω : Tendsto (fun n : ℕ => √(Real.log n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hlogt
  have hω0 : Tendsto (fun n : ℕ => √(Real.log n) / Real.log n) atTop (𝓝 0) := by
    refine hω.inv_tendsto_atTop.congr' ?_
    filter_upwards [hlogt.eventually_gt_atTop 0] with n hn
    rw [Pi.inv_apply, inv_eq_one_div, div_eq_div_iff (Real.sqrt_pos.2 hn).ne' hn.ne', one_mul,
      Real.mul_self_sqrt hn.le]
  have h1 := theorem7a_upper hc hc'.ne hN hω
  have h2 : Tendsto (fun n => prob n (N n) fun G =>
      ¬ treeSize (alpha (N n / n)) n + √(Real.log n) ≤ greatestTree G) atTop (𝓝 1) := by
    rw [Section9.tendsto_prob_one_iff hadm]
    simpa only [not_not] using h1
  refine Section9.tendsto_prob_one_mono (Section9.tendsto_prob_one_and
    (greatestTree_eq_greatestComponent hc hc' hN) (Section9.tendsto_prob_one_and h2
      (theorem7a_lower hc hc'.ne hN hω) hadm) hadm) ?_
  have h3 := tendsto_treeSize_div_log hc hc'.ne hN
  have h4 := h3.add hω0
  have h5 := h3.sub hω0
  rw [add_zero] at h4
  rw [sub_zero] at h5
  filter_upwards [h4.eventually_lt_const (by linarith : 1 / alpha c < 1 / alpha c + η),
    h5.eventually_const_lt (by linarith : 1 / alpha c - η < 1 / alpha c),
    hlogt.eventually_gt_atTop 0] with n h6 h7 hn G _ h
  obtain ⟨h8, h9, h10⟩ := h
  rw [h8] at h9 h10
  rw [not_le] at h9
  rw [← add_div, div_lt_iff₀ hn] at h6
  rw [← sub_div, lt_div_iff₀ hn] at h7
  rw [abs_sub_lt_iff, sub_lt_iff_lt_add, div_lt_iff₀ hn, sub_lt_comm, lt_div_iff₀ hn]
  constructor <;> linarith

/-- **Section 9** (`s9:summary:critical`). For `N(n) = n/2 + O(n^{2/3})` the largest component is of
order `n^{2/3}`. The paper assumes only `N ~ n/2`, which is not enough: the largest component is of
smaller order when `n/2 - N` is of greater order than `n^{2/3}`, and of greater order when `N - n/2`
is.

Departure from the paper: the paper gives no argument for this summary. Its only result in this
range is Theorem 7c, which is about the components that are trees; it has no estimate for the
components with more than one cycle, which exist with a positive probability. The upper bound for
all components is taken here from the bound for the mean value of the sum of the squares of their
sizes. -/
theorem greatestComponent_critical
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => (n : ℝ) ^ (2 / 3 : ℝ) / ω n ≤ greatestComponent G ∧
      (greatestComponent G : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) * ω n) atTop (𝓝 1) := by
  obtain ⟨a, ha⟩ := hN.bound
  have ho : (fun n => (N n : ℝ) - n / 2) =o[atTop] fun n : ℕ => (n : ℝ) := by
    refine hN.trans_isLittleO ?_
    have h0 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact_mod_cast (by omega : n ≠ 0)
    refine (isLittleO_iff_tendsto' (h0.mono fun n h1 h2 => absurd h2 h1)).2 ?_
    refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [h0] with n hn
    rw [Function.comp_apply, ← Real.rpow_sub_one hn]
    norm_num
  have hN' : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2)) := by
    have h1 := ho.tendsto_div_nhds_zero.add_const (1 / 2)
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
    ring
  have hadm := Section9.admissible_of_tendsto hN'
  have h1 : Tendsto (fun n => prob n (N n) fun G => ¬ ∃ C : G.ConnectedComponent,
      ω n * (n : ℝ) ^ (2 / 3 : ℝ) < C.supp.ncard) atTop (𝓝 1) := by
    rw [Section9.tendsto_prob_one_iff hadm]
    simp only [not_not]
    refine tendsto_prob_component_large (a := a) hadm ?_ hω
    filter_upwards [ha] with n hn
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
    linarith [(abs_le.1 hn).2]
  refine Section9.tendsto_prob_one_mono (Section9.tendsto_prob_one_and (theorem7c_lower hN hω) h1
    hadm) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn G _ h
  obtain ⟨h2, h3⟩ := h
  constructor
  · -- the greatest tree is a component
    have h4 : greatestTree G ≤ greatestComponent G := by
      rcases Nat.eq_zero_or_pos (greatestTree G) with h0 | h0
      · rw [h0]; exact Nat.zero_le _
      · have h5 : greatestTree G ∈ {k | 0 < treeCount k G} := by
          refine Nat.sSup_mem ?_ ⟨n, ?_⟩
          · by_contra h6
            rw [Set.not_nonempty_iff_eq_empty] at h6
            rw [greatestTree, h6, csSup_empty] at h0
            exact lt_irrefl _ h0
          · rintro k hk
            obtain ⟨D, hD, -⟩ := Set.nonempty_of_ncard_ne_zero (Nat.pos_iff_ne_zero.1 hk)
            rw [← hD]
            have := Set.ncard_le_card D.supp
            rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this
        obtain ⟨D, hD, -⟩ := Set.nonempty_of_ncard_ne_zero (Nat.pos_iff_ne_zero.1 h5)
        rw [← hD]; exact Section9.ncard_supp_le_greatestComponent D
    exact h2.trans (by exact_mod_cast h4)
  · obtain ⟨C, hC⟩ := Section9.exists_ncard_eq_greatestComponent hn G
    rw [← hC, mul_comm]
    exact not_lt.1 fun h4 => h3 ⟨C, h4⟩

/-- **(9.17)** (`eq:9.17`), by Lemma 2. If the greatest component of a graph with `n` points has at
most `(1 - α) n` points, then the set of the `n` points can be divided in two subsets `V'` and `V''`
of `n'` and `n''` points, with `α n / 2 ≤ min(n', n'')` and `max(n', n'') ≤ (1 - α/2) n`, such that
no two points belonging to different subsets are connected. -/
theorem equation9_17 {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} {α : ℝ} (hα : 0 < α)
    (h : (greatestComponent G : ℝ) ≤ (1 - α) * n) :
    ∃ V' V'' : Set (Fin n), V' ∪ V'' = Set.univ ∧ Disjoint V' V'' ∧
      α * n / 2 ≤ min (V'.ncard : ℝ) V''.ncard ∧
      max (V'.ncard : ℝ) V''.ncard ≤ (1 - α / 2) * n ∧ ∀ u ∈ V', ∀ v ∈ V'', ¬ G.Adj u v := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcard : (Nat.card (Fin n) : ℝ) = n := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨s, hs, ⟨h1, h2⟩, h3, h4⟩ := Section9.exists_split_of_components_le G hα fun C => by
    rw [hcard]
    exact le_trans (by exact_mod_cast Section9.ncard_supp_le_greatestComponent C) h
  rw [hcard] at h1 h2 h3 h4
  refine ⟨s, sᶜ, Set.union_compl_self s, disjoint_compl_right, le_min ?_ ?_, max_le h2 h4,
    fun u hu v hv huv => hv ((hs u v huv).1 hu)⟩ <;> linarith

/-- **(9.18)** (`eq:9.18`). The probability that the greatest component does not exceed
`(1 - α) n`. -/
theorem equation9_18 {n N : ℕ} (hn : 0 < n) (h : N ≤ n.choose 2) {α : ℝ} (hα : 0 < α)
    (hα' : α < 1) :
    (prob n N fun G => (greatestComponent G : ℝ) ≤ (1 - α) * n) ≤ 2 ^ n * (1 - α / 2) ^ N ∧
      (2 : ℝ) ^ n * (1 - α / 2) ^ N ≤ 2 ^ n * Real.exp (-(N * α / 2)) := by
  classical
  have hq0 : 0 ≤ 1 - α / 2 := by linarith
  refine ⟨?_, mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  · -- the divisions of the points, and the pairs that connect the two parts of a division
    let X : Finset (Fin n) → Finset (Sym2 (Fin n)) := fun W =>
      (W ×ˢ Wᶜ).image fun p => s(p.1, p.2)
    let 𝒲 : Finset (Finset (Fin n)) := {W | (n : ℝ) * (α / 2) ≤ min (W.card : ℝ) Wᶜ.card}
    have h1 : (prob n N fun G => (greatestComponent G : ℝ) ≤ (1 - α) * n) ≤
        prob n N fun G => ∃ W ∈ 𝒲, Disjoint (X W : Set (Sym2 (Fin n))) G.edgeSet := by
      refine prob_mono fun G _ hG => ?_
      obtain ⟨V', V'', hun, hdis, hmin, -, hadj⟩ := equation9_17 hn hα hG
      have hV'' : V'' = V'ᶜ := by
        ext v
        have hv : v ∈ V' ∪ V'' := hun ▸ Set.mem_univ v
        exact ⟨fun h h' => Set.disjoint_left.1 hdis h' h, fun h => hv.resolve_left h⟩
      refine ⟨V'.toFinset, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← Set.toFinset_compl, ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card',
          ← hV'']
        linarith
      · refine Set.disjoint_left.2 fun e he heG => ?_
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
        obtain ⟨hu, hv⟩ := Finset.mem_product.1 huv
        refine hadj u (Set.mem_toFinset.1 hu) v ?_ heG
        rw [hV'']
        simpa using hv
    have h2 : ∀ W ∈ 𝒲, prob n N (fun G => Disjoint (X W : Set (Sym2 (Fin n))) G.edgeSet) ≤
        (1 - α / 2) ^ N := fun W hW => by
      have hW := (Finset.mem_filter.1 hW).2
      have hWn : W.card + Wᶜ.card = n := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      have hXp : X W ⊆ pairs n := fun e he => by
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.1 he
        obtain ⟨hu, hv⟩ := Finset.mem_product.1 huv
        refine mem_pairs.2 fun h => ?_
        rw [Sym2.mk_isDiag_iff] at h
        exact (Finset.mem_compl.1 hv) (h ▸ hu)
      have hXM : (X W).card ≤ n.choose 2 := card_pairs n ▸ Finset.card_le_card hXp
      have h3 := prob_edges (N := N) (Finset.empty_subset _) hXp (Finset.disjoint_empty_left _)
        (Nat.zero_le _)
      simp only [Finset.coe_empty, Set.empty_subset, true_and, Finset.card_empty,
        Nat.sub_zero] at h3
      rw [h3, div_le_iff₀ (by exact_mod_cast Nat.choose_pos h)]
      -- the inequality (9.11)
      have h4 := equation9_11 (h' := W.card) (h'' := Wᶜ.card) hα hα' (by rwa [hWn])
      have h5 : ((X W).card : ℝ) = n.choose 2 - W.card.choose 2 - Wᶜ.card.choose 2 := by
        rw [Section9.card_pairs_between disjoint_compl_right, Nat.cast_choose_two,
          Nat.cast_choose_two, Nat.cast_choose_two]
        have : (n : ℝ) = W.card + Wᶜ.card := by exact_mod_cast hWn.symm
        rw [this]; push_cast; ring
      have h6 := choose_sub_mul_pow_le hXM N
      have h6' : ((n.choose 2 - (X W).card).choose N : ℝ) * (n.choose 2 : ℝ) ^ N ≤
          (n.choose 2).choose N * (n.choose 2 - (X W).card : ℝ) ^ N := by
        rw [← Nat.cast_sub hXM]; exact_mod_cast h6
      rcases Nat.eq_zero_or_pos (n.choose 2) with h0 | h0
      · have hN0 : N = 0 := by omega
        subst hN0; simp
      · have h0' : (0 : ℝ) < n.choose 2 := by exact_mod_cast h0
        rw [hWn, div_le_iff₀ h0'] at h4
        have h7 : (n.choose 2 - (X W).card : ℝ) ≤ (1 - α / 2) * n.choose 2 := by
          rw [h5]
          have := mul_le_mul_of_nonneg_right (h4.2.1.le.trans h4.2.2) h0'.le
          linarith [h4.1]
        refine le_of_mul_le_mul_right (h6'.trans ?_) (pow_pos h0' N)
        calc ((n.choose 2).choose N : ℝ) * (n.choose 2 - (X W).card : ℝ) ^ N
            ≤ (n.choose 2).choose N * ((1 - α / 2) * n.choose 2) ^ N :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀
                (sub_nonneg.2 (by exact_mod_cast hXM)) h7 N) (Nat.cast_nonneg _)
          _ = _ := by rw [mul_pow]; ring
    refine h1.trans ((prob_exists_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h2).trans ?_))
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h3 : 𝒲.card ≤ 2 ^ n := by
      refine (Finset.card_filter_le _ _).trans_eq ?_
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    exact_mod_cast h3
  · have h1 : 1 - α / 2 ≤ Real.exp (-(α / 2)) := by
      have := Real.add_one_le_exp (-(α / 2)); linarith
    calc (1 - α / 2) ^ N ≤ Real.exp (-(α / 2)) ^ N := pow_le_pow_left₀ hq0 h1 N
      _ = Real.exp (-(N * α / 2)) := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- **(9.19), (9.20)** (`eq:9.19`). If `N(n) ~ cn` with `αc > log 4`, the greatest component has at
least `(1 - α) n` points, with probability tending to `1`. -/
theorem equation9_19 {α : ℝ} (hα : 0 < α) (hα' : α < 1) (hc : Real.log 4 < α * c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G => (greatestComponent G : ℝ) ≤ (1 - α) * n) atTop (𝓝 0) ∧
      Tendsto (fun n => prob n (N n) fun G => (1 - α) * n ≤ (greatestComponent G : ℝ)) atTop
        (𝓝 1) := by
  have hadm := Section9.admissible_of_tendsto hN
  have h1 : Tendsto (fun n => prob n (N n) fun G => (greatestComponent G : ℝ) ≤ (1 - α) * n) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) * (Real.log 2 - (N n : ℝ) / n * (α / 2))) atTop
        atBot := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      exact tendsto_natCast_atTop_atTop.atTop_mul_neg (by linarith : Real.log 2 - c * (α / 2) < 0)
        ((hN.mul_const (α / 2)).const_sub (Real.log 2))
    refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_
      (Real.tendsto_exp_atBot.comp h2)
    filter_upwards [hadm, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h3 := equation9_18 (by omega) hn hα hα'
    refine (h3.1.trans h3.2).trans_eq ?_
    rw [Function.comp_apply, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_natCast_mul,
      ← Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    congr 1
    field_simp
    ring
  refine ⟨h1, ?_⟩
  refine Section9.tendsto_prob_one_mono (A := fun n G => ¬ (greatestComponent G : ℝ) ≤ (1 - α) * n)
    ?_ (Eventually.of_forall fun n G _ h => (not_le.1 h).le)
  rw [Section9.tendsto_prob_one_iff hadm]
  simpa only [not_not] using h1

end Erdos1960
