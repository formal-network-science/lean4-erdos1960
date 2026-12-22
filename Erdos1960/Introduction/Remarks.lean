module

public import Erdos1960.Basic.FallingFactorial
public import Erdos1960.Model.Prob
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Binomial

/-! # Remarks of the introduction

The number of edges of the binomial random graph `Γ**_{n,N}`, the comparison of `Γ_{n,N}` with the
random graph `Γ*_{n,N}` that admits parallel edges, the degree of a graph, the number of edges of a
tree, and the asymptotic formula (7) for the binomial coefficients. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics MeasureTheory
open scoped SimpleGraph

/-- The number of edges of a graph is a measurable function. -/
theorem measurable_ncard_edgeSet (n : ℕ) :
    Measurable fun G : SimpleGraph (Fin n) => G.edgeSet.ncard :=
  (by fun_prop : Measurable (Set.ncard : Set (Sym2 (Fin n)) → ℕ)).comp
    SimpleGraph.measurable_edgeSet

open ProbabilityTheory in
/-- The number of edges of the binomial random graph has the binomial law. -/
theorem map_ncard_binomialRandom (n : ℕ) (p : unitInterval) :
    (SimpleGraph.binomialRandom (Fin n) p).map (fun G => G.edgeSet.ncard) =
      binomial (n.choose 2) p := by
  have hu : (Sym2.diagSetᶜ : Set (Sym2 (Fin n))).ncard = n.choose 2 := by
    have h : (Sym2.diagSetᶜ : Set (Sym2 (Fin n))) = pairs n := by
      ext e; simp [mem_pairs]
    rw [h, Set.ncard_coe_finset, card_pairs]
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply (measurable_ncard_edgeSet n) .of_discrete,
    SimpleGraph.binomialRandom_apply', binomial_singleton, ← hu,
    ← map_ncard_setBernoulli_singleton (Set.toFinite _), map_ncard_setBernoulli_apply]
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨G, hG, rfl⟩
    exact ⟨G.edgeSet_subset_compl_diagSet, hG⟩
  · rintro ⟨ht, hk⟩
    have h : (SimpleGraph.fromEdgeSet t).edgeSet = t := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
      exact Set.disjoint_left.2 fun e he => ht he
    exact ⟨SimpleGraph.fromEdgeSet t, by rw [h, hk], h⟩

/-- **Introduction** (`model3`). When each of the `binom(n, 2)` pairs is selected independently with
the probability `p`, the mean number of edges is `binom(n, 2) p`. -/
theorem integral_edges_binomialRandom (n : ℕ) (p : unitInterval) :
    ∫ G, (G.edgeSet.ncard : ℝ) ∂(SimpleGraph.binomialRandom (Fin n) p) = n.choose 2 * p := by
  have h : ProbabilityTheory.HasLaw (fun G : SimpleGraph (Fin n) => (G.edgeSet.ncard : ℝ))
      ((ProbabilityTheory.binomial (n.choose 2) p).map (Nat.cast : ℕ → ℝ))
      (SimpleGraph.binomialRandom (Fin n) p) := by
    refine ⟨(Measurable.of_discrete.comp (measurable_ncard_edgeSet n)).aemeasurable, ?_⟩
    rw [← map_ncard_binomialRandom, Measure.map_map .of_discrete (measurable_ncard_edgeSet n)]
    rfl
  rw [ProbabilityTheory.integral_of_hasLaw_binomial h, mul_comm]

open Classical in
/-- The probability of a property of the random graph `Γ*_{n,N}`: each of the `N` edges is chosen
among all the `binom(n, 2)` pairs, those chosen before included. Parallel edges are counted once in
the graph. -/
noncomputable def probMulti (n N : ℕ) (A : SimpleGraph (Fin n) → Prop) : ℝ :=
  (Finset.card {f : Fin N → pairs n |
    A (SimpleGraph.fromEdgeSet (Set.range fun i => (f i : Sym2 (Fin n))))} : ℝ) / n.choose 2 ^ N

open Classical in
/-- Every graph with `N` edges comes from `N!` sequences of `N` different pairs. -/
theorem card_injective_fromEdgeSet {n N : ℕ} {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N) :
    Finset.card {f : Fin N → pairs n | Function.Injective f ∧
      SimpleGraph.fromEdgeSet (Set.range fun i => (f i : Sym2 (Fin n))) = G} = N.factorial := by
  have hcard : Fintype.card (Fin N) = Fintype.card G.edgeSet := by
    rw [Fintype.card_fin, ← mem_graphs.1 hG, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have h0 := Fintype.card_equiv (Fintype.equivOfCardEq hcard)
  rw [Fintype.card_fin] at h0
  rw [← h0, ← Finset.card_univ]
  symm
  refine Finset.card_bij
    (fun e _ i => ⟨(e i).1, edgeSet_subset_pairs G (e i).2⟩) ?_ ?_ ?_
  · intro e _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i j hij => ?_, ?_⟩
    · exact e.injective (Subtype.ext (Subtype.mk.inj hij))
    · have : (Set.range fun i => ((e i : G.edgeSet) : Sym2 (Fin n))) = G.edgeSet := by
        ext x
        refine ⟨?_, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
        rintro ⟨i, rfl⟩
        exact (e i).2
      simp only [this, SimpleGraph.fromEdgeSet_edgeSet]
  · intro e _ e' _ h
    refine Equiv.ext fun i => Subtype.ext ?_
    exact Subtype.mk.inj (congrFun h i)
  · intro f hf
    obtain ⟨-, hf, hfG⟩ := Finset.mem_filter.1 hf
    have hE : G.edgeSet = Set.range fun i => (f i : Sym2 (Fin n)) := by
      rw [← hfG, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
      refine Set.disjoint_left.2 ?_
      rintro e ⟨i, rfl⟩
      exact mem_pairs.1 (f i).2
    refine ⟨Equiv.ofBijective (fun i => ⟨(f i).1, hE ▸ ⟨i, rfl⟩⟩) ⟨fun i j hij => ?_, ?_⟩,
      Finset.mem_univ _, ?_⟩
    · exact hf (Subtype.ext (Subtype.mk.inj hij))
    · rintro ⟨x, hx⟩
      obtain ⟨i, rfl⟩ := hE ▸ hx
      exact ⟨i, rfl⟩
    · rfl

open Classical in
/-- The number of the sequences of `N` different pairs whose graph has the property `A`. -/
theorem card_injective_filter (n N : ℕ) (A : SimpleGraph (Fin n) → Prop) :
    Finset.card {f : Fin N → pairs n | Function.Injective f ∧
      A (SimpleGraph.fromEdgeSet (Set.range fun i => (f i : Sym2 (Fin n))))} =
        N.factorial * Finset.card {G ∈ graphs n N | A G} := by
  let g : (Fin N → pairs n) → SimpleGraph (Fin n) := fun f =>
    SimpleGraph.fromEdgeSet (Set.range fun i => (f i : Sym2 (Fin n)))
  have hg : ∀ f : Fin N → pairs n, Function.Injective f → g f ∈ graphs n N := fun f hf => by
    have hE : (g f).edgeSet = Set.range fun i => (f i : Sym2 (Fin n)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
      refine Set.disjoint_left.2 ?_
      rintro e ⟨i, rfl⟩
      exact mem_pairs.1 (f i).2
    have hinj : Function.Injective fun i => (f i : Sym2 (Fin n)) := fun i j hij =>
      hf (Subtype.ext hij)
    rw [mem_graphs, hE, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := {G ∈ graphs n N | A G}), mul_comm,
    ← smul_eq_mul, ← Finset.sum_const]
  · refine Finset.sum_congr rfl fun G hG => ?_
    rw [Finset.mem_filter] at hG
    rw [← card_injective_fromEdgeSet hG.1, Finset.filter_filter]
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hG.2⟩, h.2⟩⟩
  · intro f hf
    rw [Finset.mem_coe, Finset.mem_filter] at hf ⊢
    exact ⟨hg f hf.2.1, hf.2.2⟩

/-- The probabilities of a property of `Γ_{n,N}` and of `Γ*_{n,N}` differ at most by the probability
that two of the `N` choices are the same, which is at most `N² / binom(n, 2)`. -/
theorem abs_prob_sub_probMulti_le {n N : ℕ} (h : N ≤ n.choose 2)
    (A : SimpleGraph (Fin n) → Prop) :
    |prob n N A - probMulti n N A| ≤ (N : ℝ) ^ 2 / n.choose 2 := by
  classical
  set M := n.choose 2 with hM
  set a := Finset.card {G ∈ graphs n N | A G} with ha
  set x := Finset.card {f : Fin N → pairs n |
    A (SimpleGraph.fromEdgeSet (Set.range fun i => (f i : Sym2 (Fin n))))} with hx
  have hT : Fintype.card (Fin N → pairs n) = M ^ N := by
    rw [Fintype.card_fun, Fintype.card_coe, card_pairs, Fintype.card_fin]
  have h1 := card_injective_filter n N A
  have h2 := card_injective_filter n N fun _ => True
  simp only [and_true, Finset.filter_true, card_graphs, ← hM] at h2
  have h3 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N → pairs n))) (fun f => Function.Injective f)
  rw [Finset.card_univ, hT, h2] at h3
  have h4 : N.factorial * a ≤ x := by
    rw [← h1]
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun f _ hf => hf.2)
  have h5 : x ≤ N.factorial * a +
      Finset.card {f : Fin N → pairs n | ¬ Function.Injective f} := by
    rw [← h1]
    refine (Finset.card_le_card fun f hf => ?_).trans (Finset.card_union_le _ _)
    rw [Finset.mem_filter] at hf
    by_cases hi : Function.Injective f
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hf.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  have h6 : a ≤ M.choose N := by
    rw [hM, ← card_graphs]; exact Finset.card_filter_le _ _
  have hC : (0 : ℝ) < M.choose N := by exact_mod_cast Nat.choose_pos h
  have hT0 : (0 : ℝ) < (M : ℝ) ^ N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact pow_pos (by exact_mod_cast hN.trans_le h) _
  -- the proportion of the sequences without repetition
  have h7 : 1 - (N : ℝ) ^ 2 / M ≤ N.factorial * M.choose N / (M : ℝ) ^ N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hN.trans_le h
    have h8 : ((M - N : ℕ) : ℝ) ^ N ≤ N.factorial * M.choose N := by
      rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact_mod_cast (Nat.pow_le_pow_left (by omega) N).trans (Nat.pow_sub_le_descFactorial M N)
    have h9 : (N : ℝ) / M ≤ 1 := by rw [div_le_one hM0]; exact_mod_cast h
    have h10 := one_add_mul_le_pow (a := -((N : ℝ) / M)) (by linarith) N
    calc 1 - (N : ℝ) ^ 2 / M = 1 + N * -((N : ℝ) / M) := by ring
      _ ≤ (1 + -((N : ℝ) / M)) ^ N := h10
      _ = ((M - N : ℕ) : ℝ) ^ N / (M : ℝ) ^ N := by
          rw [← div_pow, Nat.cast_sub h]; congr 1; field_simp; ring
      _ ≤ _ := by gcongr
  have e1 : prob n N A = a / M.choose N := by
    rw [prob, card_graphs, ha]
  have e2 : probMulti n N A = x / (M : ℝ) ^ N := by
    rw [probMulti, hx]
  have h3' : (N.factorial * M.choose N : ℝ) +
      Finset.card {f : Fin N → pairs n | ¬ Function.Injective f} = (M : ℝ) ^ N := by
    exact_mod_cast h3
  have h4' : (N.factorial * a : ℝ) ≤ x := by exact_mod_cast h4
  have h5' : (x : ℝ) ≤ N.factorial * a +
      Finset.card {f : Fin N → pairs n | ¬ Function.Injective f} := by exact_mod_cast h5
  set r : ℝ := N.factorial * M.choose N / (M : ℝ) ^ N with hr
  set q : ℝ := a / M.choose N with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hC]; exact_mod_cast h6
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one hT0, ← h3']
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have e3 : (N.factorial * a : ℝ) / (M : ℝ) ^ N = q * r := by
    rw [hq, hr]; field_simp
  have l1 : q * r ≤ x / (M : ℝ) ^ N := by rw [← e3]; gcongr
  have l2 : x / (M : ℝ) ^ N ≤ q * r + (1 - r) := by
    rw [← e3, hr, ← sub_nonneg]
    have : (N.factorial * a : ℝ) / (M : ℝ) ^ N +
        (1 - N.factorial * M.choose N / (M : ℝ) ^ N) - x / (M : ℝ) ^ N =
        (N.factorial * a + ((M : ℝ) ^ N - N.factorial * M.choose N) - x) / (M : ℝ) ^ N := by
      field_simp
    rw [this]
    exact div_nonneg (by linarith) hT0.le
  rw [e1, e2, abs_le]
  constructor <;> nlinarith

/-- **Introduction** (`model2`). The probabilities of the properties of `Γ_{n,N}` and of `Γ*_{n,N}`
are asymptotically equal, uniformly in the property, if the number `N` of edges is not too large,
namely `N = o(n)`. -/
theorem tendsto_prob_sub_probMulti {N : ℕ → ℕ}
    (hN : (fun n => (N n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A : SimpleGraph (Fin n) → Prop,
      |prob n (N n) A - probMulti n (N n) A| < ε := by
  -- `N² / binom(n, 2)` tends to `0`
  have h1 : Tendsto (fun n => ((N n : ℝ) / n) ^ 2 * 4) atTop (𝓝 0) := by
    simpa using (hN.tendsto_div_nhds_zero.pow 2).mul_const 4
  filter_upwards [h1.eventually_lt_const hε,
    hN.tendsto_div_nhds_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_ge_atTop 2] with n h2 h3 hn A
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hM : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by rw [Nat.cast_choose_two]; nlinarith
  have hNM : N n ≤ n.choose 2 := by
    rw [div_le_iff₀ (by linarith)] at h3
    have : (N n : ℝ) ≤ n.choose 2 := by nlinarith
    exact_mod_cast this
  refine (abs_prob_sub_probMulti_le hNM A).trans_lt (lt_of_le_of_lt ?_ h2)
  calc (N n : ℝ) ^ 2 / n.choose 2 ≤ (N n : ℝ) ^ 2 / ((n : ℝ) ^ 2 / 4) := by gcongr
    _ = _ := by field_simp

/-- **Introduction** (`avg-degree`). `2N / n` is the average degree of the vertices of a graph with
`n` vertices and `N` edges. -/
theorem average_degree {n N : ℕ} {G : SimpleGraph (Fin n)} (hG : G ∈ graphs n N) :
    (∑ v, ((G.neighborSet v).ncard : ℝ)) / n = 2 * N / n := by
  classical
  have h := G.sum_degrees_eq_twice_card_edges
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, mem_graphs.1 hG] at h
  have h1 : ∀ v, (G.neighborSet v).ncard = G.degree v := fun v => by
    rw [← SimpleGraph.card_neighborSet_eq_degree, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  simp only [h1]
  congr 1
  exact_mod_cast h

/-- **Introduction** (`tree-edges`). A tree of order `k` has `k - 1` edges. -/
theorem tree_edges {k : ℕ} {T : SimpleGraph (Fin k)} (hT : T.IsTree) :
    T.edgeSet.ncard = k - 1 := by
  classical
  have h := hT.card_edgeFinset
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, Fintype.card_fin] at h
  omega

/-- **(7)** (`eq:7`). `binom(n, k) ~ n^k exp(-k²/2n - k³/6n²) / k!` for `k = o(n^{3/4})`. -/
theorem equation7 {k : ℕ → ℕ}
    (hk : (fun n => (k n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ)) :
    (fun n : ℕ => (n.choose (k n) : ℝ)) ~[atTop] fun n =>
      (n : ℝ) ^ k n * Real.exp (-(k n : ℝ) ^ 2 / (2 * n) - (k n : ℝ) ^ 3 / (6 * n ^ 2)) /
        (k n).factorial := by
  have hn0 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n := by
    filter_upwards [eventually_gt_atTop 0] with n hn using by exact_mod_cast hn
  -- `k / n^{3/4}`, `k / n` and `k^4 / n^3` tend to `0`
  have h1 : Tendsto (fun n => (k n : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ)) atTop (𝓝 0) :=
    hk.tendsto_div_nhds_zero
  have h2 : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have h4 := h1.mul h3
    rw [mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [hn0] with n hn
    rw [Real.rpow_neg hn.le, ← div_eq_mul_inv, div_div, ← Real.rpow_add hn]
    norm_num
  have h5 : Tendsto (fun n => (k n : ℝ) ^ 4 / (n : ℝ) ^ 3) atTop (𝓝 0) := by
    have h6 := h1.pow 4
    rw [zero_pow (by norm_num)] at h6
    refine h6.congr' ?_
    filter_upwards [hn0] with n hn
    rw [div_pow, ← Real.rpow_mul_natCast hn.le]
    norm_num
  have h7 : Tendsto (fun n : ℕ => Real.logFalling n (k n) + (k n : ℝ) ^ 2 / (2 * n) +
      (k n : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h8 := (h2.const_mul 2).add h5
    rw [mul_zero, add_zero] at h8
    refine squeeze_zero_norm' ?_ h8
    filter_upwards [hn0, h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn hkn
    rw [div_le_iff₀ hn] at hkn
    exact Real.abs_logFalling_add_add_le hn (by linarith)
  have h9 := (Real.continuous_exp.tendsto 0).comp h7
  rw [Real.exp_zero] at h9
  refine isEquivalent_of_tendsto_one (h9.congr' ?_)
  filter_upwards [hn0, h2.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with n hn hkn
  rw [div_le_one hn] at hkn
  have hkn : k n ≤ n := by exact_mod_cast hkn
  have h10 := Real.cast_descFactorial_eq_exp hkn
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at h10
  have h11 : (0 : ℝ) < (k n).factorial := by exact_mod_cast (k n).factorial_pos
  have h12 : (n.choose (k n) : ℝ) = (n : ℝ) ^ k n * Real.exp (Real.logFalling n (k n)) /
      (k n).factorial := by rw [eq_div_iff h11.ne', ← h10, mul_comm]
  rw [Pi.div_apply, h12, div_div_div_cancel_right₀ h11.ne',
    mul_div_mul_left _ _ (by positivity), ← Real.exp_sub, Function.comp_apply]
  congr 1
  ring

end Erdos1960
