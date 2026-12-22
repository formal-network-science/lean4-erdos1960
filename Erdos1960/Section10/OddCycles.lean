module

public import Erdos1960.Section3.Moments
public import Erdos1960.Section3.Regular
public import Erdos1960.Section5.CycleMoments
public import Erdos1960.Section8.DiagonalCount
public import Mathlib.Analysis.PSeries

/-! # Section 10: cycles of odd order at `N ~ n/2`

The mean number of the cycles of the orders `3, 5, …, 2m + 1` tends to `∑ 1/2k`, over these orders
`k`, when `N ~ n/2`. By the sieve of Theorem 5b the probability that there is no such cycle tends to
`exp(-∑ 1/2k)`. As the sum tends to infinity with `m`, there is a cycle of odd order with
probability tending to `1`.

The first two moments also suffice: the two cycles of a pair have in general no common point, so
that the variance of the number of these cycles is not larger, in the limit, than its mean value,
and the inequality of Chebyshev applies. -/

@[expose] public section

namespace Erdos1960.Remarks

open Filter Topology Asymptotics Finset Diagonal

variable {n N m : ℕ}

/-- The sum of `1/2k` over the odd numbers `k` diverges. -/
theorem tendsto_sum_odd :
    Tendsto (fun m : ℕ => ∑ i ∈ range m, 1 / (2 * ((2 * i + 3 : ℕ) : ℝ))) atTop atTop := by
  have h1 := Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (by norm_num : (0 : ℝ) < 1 / 6)
  refine tendsto_atTop_mono (fun m => ?_) h1
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have : (0 : ℝ) ≤ i := i.cast_nonneg
  linarith

/-! ### The sieve -/

/-- For `N(n) ~ n/2` the probability that there is no cycle of the orders `3, 5, …, 2m + 1` tends to
`e^{-λ}`, where `λ` is the sum of `1/2k` over these orders `k`. By Lemma 1, as in (5.7): the
binomial moments of the number of these cycles tend to those of a Poisson distribution. -/
theorem tendsto_prob_no_cycle_of_odd_orders {N : ℕ → ℕ} (m : ℕ)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => prob n (N n) fun G => ∑ i ∈ range m, cycleCount (2 * i + 3) G = 0) atTop
      (𝓝 (Real.exp (-∑ i ∈ range m, 1 / (2 * ((2 * i + 3 : ℕ) : ℝ))))) := by
  have hinj : Set.InjOn (fun i : ℕ => 2 * i + 3) (range m) := fun i _ j _ h => by
    have : 2 * i + 3 = 2 * j + 3 := h
    omega
  have hI : ∀ k ∈ (range m).image fun i => 2 * i + 3, 3 ≤ k := fun k hk => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hk
    omega
  have h := tendsto_prob_poisson (admissible_of_tendsto_div hN)
    (fun n G => ∑ k ∈ (range m).image fun i => 2 * i + 3, cycleCount k G)
    (fun r _ => ShortCycles.tendsto_mean_choose_of_orders (by norm_num) hN hI r) 0
  simpa [sum_image hinj] using h

/-- For `N(n) ~ n/2` there is no cycle of odd order with probability tending to `0`. By the sieve
the probability that there is no cycle of the orders `3, 5, …, 2m + 1` has a limit, which tends to
`0` as `m` tends to infinity. -/
theorem tendsto_prob_no_odd_cycle {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => prob n (N n) fun G => ¬ ∃ k, 3 ≤ k ∧ Odd k ∧ 0 < cycleCount k G) atTop
      (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (prob_nonneg _),
    fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
    tendsto_sum_odd).eventually_lt_const hε).exists
  filter_upwards [(tendsto_prob_no_cycle_of_odd_orders m hN).eventually_lt_const hm] with n hn
  refine (prob_mono fun G _ hG => sum_eq_zero fun i _ => ?_).trans_lt hn
  by_contra h0
  exact hG ⟨2 * i + 3, by omega, ⟨i + 1, by ring⟩, Nat.pos_of_ne_zero h0⟩

/-! ### The first two moments -/

/-- The cycles of the orders `3, 5, …, 2m + 1` in the complete graph. -/
def oddCycles (m n : ℕ) : Set (⊤ : SimpleGraph (Fin n)).Subgraph :=
  {S | ∃ i ∈ range m, Nonempty (SimpleGraph.cycleGraph (2 * i + 3) ≃g S.coe)}

/-- The number of the cycles of the orders `3, 5, …, 2m + 1` contained in `G`. -/
noncomputable def oddCount (m : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  {S ∈ oddCycles m n | S.edgeSet ⊆ G.edgeSet}.ncard

theorem oddCycles_edges {S : (⊤ : SimpleGraph (Fin n)).Subgraph} (hS : S ∈ oddCycles m n) :
    S.verts.ncard = S.edgeSet.ncard ∧ S ∈ regularSubgraphs 2 (2 * m + 1) n := by
  obtain ⟨i, hi, h⟩ := hS
  obtain ⟨hv, he⟩ := ncard_edgeSet_of_cycle (by omega : 3 ≤ 2 * i + 3) h
  obtain ⟨h2, h3, h4⟩ := mem_regularSubgraphs_of_iso (n := n)
    (connected_cycleGraph (by omega : 3 ≤ 2 * i + 3))
    (ncard_neighborSet_cycleGraph (by omega)) h hv
  have := mem_range.1 hi
  exact ⟨hv.trans he.symm, h2, h3, h4.trans (by omega)⟩

theorem mean_oddCount (N : ℕ) : mean n N (fun G => (oddCount m G : ℝ)) =
    ∑ S ∈ (Set.toFinite (oddCycles m n)).toFinset, edgeProb n N S.edgeSet.ncard := by
  classical
  have h1 := mean_card (n := n) (N := N) (Set.toFinite (oddCycles m n)).toFinset
    fun S G => S.edgeSet ⊆ G.edgeSet
  refine Eq.trans (mean_congr fun G _ => ?_) (h1.trans (sum_congr rfl fun S _ => ?_))
  · rw [oddCount, ← Set.ncard_coe_finset]
    congr 2
    ext S
    simp
  · have h2 : S.edgeSet.toFinset ⊆ pairs n := fun e he => by
      rw [pairs, SimpleGraph.mem_edgeFinset]
      exact S.edgeSet_subset (Set.mem_toFinset.1 he)
    have h3 := prob_subset_eq_edgeProb (N := N) h2
    rw [Set.coe_toFinset, ← Set.ncard_eq_toFinset_card'] at h3
    exact h3

/-- The mean number of the cycles of the orders `3, 5, …, 2m + 1`, by their orders. -/
theorem mean_oddCount_eq (h : N ≤ n.choose 2) : mean n N (fun G => (oddCount m G : ℝ)) =
    ∑ i ∈ range m, mean n N fun G => (cycleCount (2 * i + 3) G : ℝ) := by
  classical
  rw [mean_oddCount]
  have h1 : (Set.toFinite (oddCycles m n)).toFinset = (range m).biUnion fun i =>
      {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
        Nonempty (SimpleGraph.cycleGraph (2 * i + 3) ≃g S.coe)}.toFinset := by
    ext S
    simp [oddCycles]
  rw [h1, sum_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    have h3 : 3 ≤ 2 * i + 3 := by omega
    rw [mean_cycleCount h3 h, ← ncard_cycles_top h3, Set.ncard_eq_toFinset_card',
      ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun S hS => ?_
    have h4 : Nonempty (SimpleGraph.cycleGraph (2 * i + 3) ≃g S.coe) := by simpa using hS
    rw [(ncard_edgeSet_of_cycle h3 h4).2]
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro S hS hS'
    have h4 : Nonempty (SimpleGraph.cycleGraph (2 * i + 3) ≃g S.coe) := by simpa using hS
    have h5 : Nonempty (SimpleGraph.cycleGraph (2 * j + 3) ≃g S.coe) := by simpa using hS'
    have h2 := (ncard_edgeSet_of_cycle (by omega : 3 ≤ 2 * i + 3) h4).1
    have h3 := (ncard_edgeSet_of_cycle (by omega : 3 ≤ 2 * j + 3) h5).1
    omega

/-- The second factorial moment of the number of the cycles of the orders `3, 5, …, 2m + 1`: the
pairs without a common point give at most the square of the mean value. -/
theorem mean_descFactorial_oddCount_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n N : ℕ, N ≤ n.choose 2 →
    mean n N (fun G => ((oddCount m G).descFactorial 2 : ℝ)) ≤
      mean n N (fun G => (oddCount m G : ℝ)) ^ 2 + C * √((N : ℝ) / n.choose 2) *
        ∑ v ∈ range (2 * (2 * m + 1) + 1), (n * √((N : ℝ) / n.choose 2) ^ 2) ^ v := by
  classical
  obtain ⟨C, hC0, hC⟩ := sum_overlapping_le 2 (2 * m + 1) 2
  refine ⟨C, hC0, fun n N h => ?_⟩
  have h0 := ShortCycles.edgeProb_nonneg n N
  have h1 : mean n N (fun G => ((oddCount m G).descFactorial 2 : ℝ)) =
    ∑ S ∈ injectiveTuples 2 (oddCycles m n), edgeProb n N (unionEdges univ S).ncard :=
    mean_descFactorial_ncard_subgraphs (oddCycles m n) 2
  rw [h1, ← sum_filter_add_sum_filter_not _
    fun S => S ∈ disjointTuples 2 (oddCycles m n)]
  refine add_le_add ?_ (hC n N h _ fun S hS => ?_)
  · rw [mean_oddCount, sq, sum_mul_sum, ← sum_product']
    have h2 : ∀ S ∈ (injectiveTuples 2 (oddCycles m n)).filter
        fun S => S ∈ disjointTuples 2 (oddCycles m n),
        edgeProb n N (unionEdges univ S).ncard ≤
          (fun q : (⊤ : SimpleGraph (Fin n)).Subgraph × (⊤ : SimpleGraph (Fin n)).Subgraph =>
            edgeProb n N q.1.edgeSet.ncard * edgeProb n N q.2.edgeSet.ncard) (S 0, S 1) := by
      intro S hS
      obtain ⟨-, h2⟩ := mem_disjointTuples.1 (mem_filter.1 hS).2
      rw [ncard_unionEdges_of_disjoint h2, Fin.sum_univ_two]
      exact ShortCycles.edgeProb_add_le h _ _
    refine (sum_le_sum h2).trans ?_
    have hinj : Set.InjOn (fun S : Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph => (S 0, S 1))
        ((injectiveTuples 2 (oddCycles m n)).filter
          fun S => S ∈ disjointTuples 2 (oddCycles m n)) := by
      intro S _ S' _ hSS
      funext i
      have h3 := Prod.ext_iff.1 hSS
      fin_cases i
      · exact h3.1
      · exact h3.2
    rw [← sum_image (f := fun q : (⊤ : SimpleGraph (Fin n)).Subgraph ×
      (⊤ : SimpleGraph (Fin n)).Subgraph =>
        edgeProb n N q.1.edgeSet.ncard * edgeProb n N q.2.edgeSet.ncard) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_)
      fun q _ _ => mul_nonneg (h0 _) (h0 _)
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hq
    obtain ⟨h2, -⟩ := mem_injectiveTuples.1 (mem_filter.1 hS).1
    exact mem_product.2 ⟨(Set.Finite.mem_toFinset _).2 (h2 0), (Set.Finite.mem_toFinset _).2 (h2 1)⟩
  · obtain ⟨h2, h3⟩ := mem_filter.1 hS
    obtain ⟨h4, h5⟩ := mem_injectiveTuples.1 h2
    refine ⟨fun i => (oddCycles_edges (h4 i)).2, ?_⟩
    by_contra hno
    refine h3 (mem_disjointTuples.2 ⟨h4, fun i j hij => ?_⟩)
    by_contra hdis
    exact hno ⟨i, j, fun h => hij (h5 h), hdis⟩

/-- For `N(n) ~ n/2` the mean number of the cycles of the orders `3, 5, …, 2m + 1` tends to the sum
of `1/2k` over these orders `k`. -/
theorem tendsto_mean_oddCount {N : ℕ → ℕ} (m : ℕ)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => mean n (N n) fun G => (oddCount m G : ℝ)) atTop
      (𝓝 (∑ i ∈ range m, 1 / (2 * ((2 * i + 3 : ℕ) : ℝ)))) := by
  have hadm := admissible_of_tendsto_div hN
  have hinf : Tendsto N atTop atTop := tendsto_atTop_of_tendsto_div (by norm_num) hN
  have hO : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) := by
    refine isBigO_of_div_tendsto_nhds ?_ _ hN
    filter_upwards [eventually_gt_atTop 0] with n hn h
    exact absurd h (by positivity)
  have h1 : ∀ i ∈ range m, Tendsto (fun n => mean n (N n) fun G => (cycleCount (2 * i + 3) G : ℝ))
      atTop (𝓝 (1 / (2 * ((2 * i + 3 : ℕ) : ℝ)))) := by
    intro i _
    refine ((equation3_8 (by omega) hadm hinf hO).tendsto_nhds_iff).2 ?_
    have h2 := ((hN.const_mul 2).pow (2 * i + 3)).div_const (2 * ((2 * i + 3 : ℕ) : ℝ))
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow] at h2
    refine h2.congr fun n => ?_
    rw [mul_div_assoc]
  refine (tendsto_finsetSum _ h1).congr' ?_
  filter_upwards [hadm] with n hn
  exact (mean_oddCount_eq hn).symm

/-- By the inequality of Chebyshev the probability that there is no cycle of the orders
`3, 5, …, 2m + 1` is at most `1/λ + o(1)`, where `λ` is the limit of the mean number. -/
theorem exists_prob_oddCount_le {N : ℕ → ℕ} {m : ℕ} (hm : 0 < m)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (1 / ∑ i ∈ range m, 1 / (2 * ((2 * i + 3 : ℕ) : ℝ)))) ∧
      ∀ᶠ n in atTop, prob n (N n) (fun G => oddCount m G = 0) ≤ f n := by
  set L : ℝ := ∑ i ∈ range m, 1 / (2 * ((2 * i + 3 : ℕ) : ℝ)) with hL
  have hL0 : 0 < L := sum_pos (fun i _ => by positivity) ⟨0, mem_range.2 hm⟩
  have hadm := admissible_of_tendsto_div hN
  have hmean := tendsto_mean_oddCount m hN
  obtain ⟨C, hC0, hC⟩ := mean_descFactorial_oddCount_le m
  set err : ℕ → ℝ := fun n => C * √((N n : ℝ) / n.choose 2) *
    ∑ v ∈ range (2 * (2 * m + 1) + 1), (n * √((N n : ℝ) / n.choose 2) ^ 2) ^ v with herr
  have hp : Tendsto (fun n : ℕ => (n : ℝ) * ((N n : ℝ) / n.choose 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h3 := h2.inv₀ (by norm_num)
      rw [sub_zero, inv_one] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with n hn
      have h4 : (1 : ℝ) < n := by exact_mod_cast hn
      have h5 : (n : ℝ) - 1 ≠ 0 := by linarith
      have h6 : (n : ℝ) ≠ 0 := by linarith
      field_simp
    have h2 := (hN.const_mul 2).mul h1
    rw [show (2 : ℝ) * (1 / 2) * 1 = 1 by norm_num] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have h4 : (1 : ℝ) < n := by exact_mod_cast hn
    have h5 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h6 : (n : ℝ) ≠ 0 := by linarith
    rw [Nat.cast_choose_two]
    field_simp
  have hp0 : Tendsto (fun n => (N n : ℝ) / n.choose 2) atTop (𝓝 0) := by
    have h1 := hp.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h6 : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hB : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * ((N n : ℝ) / n.choose 2) ^ 2 ≤ 2 := by
    have h1 := hp.pow 2
    rw [one_pow] at h1
    filter_upwards [h1.eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with n hn
    rw [← mul_pow]
    exact hn.le
  have herr0 : Tendsto err atTop (𝓝 0) := tendsto_overlapping hp0 hB C _
  refine ⟨fun n => (err n + mean n (N n) fun G => (oddCount m G : ℝ)) /
    (mean n (N n) fun G => (oddCount m G : ℝ)) ^ 2, ?_, ?_⟩
  · have h1 := (herr0.add hmean).div (hmean.pow 2) (by positivity)
    rwa [zero_add, show L / L ^ 2 = 1 / L by field_simp] at h1
  · filter_upwards [hadm, hmean.eventually_const_lt hL0] with n hn hpos
    refine (prob_eq_zero_le (oddCount m) hpos).trans
      (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [variance_eq hn]
    have h1 : mean n (N n) (fun G => (oddCount m G : ℝ) ^ 2) =
        mean n (N n) (fun G => ((oddCount m G).descFactorial 2 : ℝ)) +
          mean n (N n) (fun G => (oddCount m G : ℝ)) := by
      rw [← mean_add]
      refine mean_congr fun G _ => ?_
      rcases Nat.eq_zero_or_pos (oddCount m G) with h0 | h0
      · simp [h0]
      · rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub h0]
        push_cast
        ring
    have h2 := hC n (N n) hn
    rw [h1]
    change _ ≤ C * √((N n : ℝ) / n.choose 2) * _ + _
    linarith

/-- For `N(n) ~ n/2` there is no cycle of odd order with probability tending to `0`, by the
inequality of Chebyshev for the number of the cycles of the orders `3, 5, …, 2m + 1`, from the first
two moments of this number. -/
theorem tendsto_prob_no_odd_cycle_of_chebyshev {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => prob n (N n) fun G => ¬ ∃ k, 3 ≤ k ∧ Odd k ∧ 0 < cycleCount k G) atTop
      (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (prob_nonneg _),
    fun ε hε => ?_⟩
  obtain ⟨m, hm, hm0⟩ := ((tendsto_sum_odd.eventually_gt_atTop (1 / ε)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨f, hf, hle⟩ := exists_prob_oddCount_le hm0 hN
  have h1 : 1 / ∑ i ∈ range m, 1 / (2 * ((2 * i + 3 : ℕ) : ℝ)) < ε := by
    have h2 : (0 : ℝ) < 1 / ε := by positivity
    rw [div_lt_iff₀ (h2.trans hm), mul_comm]
    exact (div_lt_iff₀ hε).1 hm
  filter_upwards [hle, hf.eventually_lt_const h1] with n hn hn'
  refine (prob_mono fun G _ hG => ?_).trans_lt (hn.trans_lt hn')
  by_contra h0
  obtain ⟨S, ⟨i, -, hS⟩, hSG⟩ :=
    (Set.ncard_pos (Set.toFinite _)).1 (Nat.pos_of_ne_zero h0)
  refine hG ⟨2 * i + 3, by omega, ⟨i + 1, by ring⟩, ?_⟩
  rw [cycleCount_eq]
  exact (Set.ncard_pos (Set.toFinite _)).2 ⟨S, ⟨(ncard_edgeSet_of_cycle (by omega) hS).1, hS⟩, hSG⟩

end Erdos1960.Remarks
