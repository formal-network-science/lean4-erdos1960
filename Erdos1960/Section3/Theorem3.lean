module

public import Erdos1960.Introduction.Thresholds
public import Erdos1960.Section1.Corollaries
public import Erdos1960.Section1.Theorem1
public import Erdos1960.Section2.Lemma1
public import Erdos1960.Section3.Isolated
public import Erdos1960.Section3.Regular

/-! # Section 3: Theorems 3a, 3b and 3c

When `N ~ cn`, the number of cycles of order `k`, the number of isolated cycles of order `k` and the
number of components with `k` points and `k` edges have Poisson distributions in the limit. -/

@[expose] public section

namespace Erdos1960

open Filter Topology

variable {k : ℕ} {c : ℝ} {N : ℕ → ℕ}

/-- **Theorem 3a** (`thm:3a`). If `N(n) ~ cn` with `c > 0`, and `γ_k` denotes the number of cycles
of order `k` contained in `Γ_{n,N}`, then the distribution of `γ_k` tends to the Poisson
distribution with mean value `λ = (2c)^k / 2k`.

Departure from the paper: the paper refers to Lemma 1, which assumes that the binomial moments
converge uniformly in their order. For cycles this fails, because cycles can have common points:
the moments of a high order are governed by a few graphs with very many cycles. Here the moments
converge for each order, which is enough. The families of cycles without common points give the
limit `λ^r / r!`. The union of any other family has more edges than points, so that the mean number
of these families tends to `0`. -/
theorem theorem3a (hk : 3 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => cycleCount k G = j) atTop
      (𝓝 (((2 * c) ^ k / (2 * k)) ^ j * Real.exp (-((2 * c) ^ k / (2 * k))) / j.factorial)) := by
  have hAd := admissible_of_tendsto_div hN
  have h2 := tendsto_two_mul_div hN
  have hsq : Tendsto (fun n : ℕ => 2 * N n / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have h3 := h2.mul (tendsto_natCast_div_atTop tendsto_id 1)
    rw [mul_zero] at h3
    refine h3.congr fun n => ?_
    rw [id]; ring
  have hB : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ((N n : ℝ) / n.choose 2) ^ 2) atTop
      (𝓝 ((2 * c) ^ 2)) := by
    refine (((Asymptotics.IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) ^ 2)).mul
      ((div_choose_two_isEquivalent N).pow 2)).symm.tendsto_nhds ?_)
    refine (h2.pow 2).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn : (n : ℝ) ≠ 0 := by positivity
    simp only [Pi.mul_apply, Pi.pow_apply]
    field_simp
  have hL : Tendsto (fun n : ℕ => (n : ℝ) ^ k * (2 * N n / (n : ℝ) ^ 2) ^ k) atTop
      (𝓝 ((2 * c) ^ k)) := by
    refine (h2.pow k).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn : (n : ℝ) ≠ 0 := by positivity
    rw [← mul_pow]
    congr 1
    field_simp
  have h := tendsto_prob_isoCount (connected_cycleGraph hk) (ncard_neighborSet_cycleGraph hk)
    (ncard_edgeSet_cycleGraph hk) hAd (tendsto_atTop_of_tendsto_div hc hN)
    ((div_choose_two_isEquivalent N).symm.tendsto_nhds hsq)
    (hB.eventually_le_const (lt_add_one _)) hL (a := (2 * c) ^ k / (2 * k)) (by
      rw [cast_card_cycles hk, ← Nat.mul_factorial_pred (by omega : k ≠ 0)]
      have h1 : (k : ℝ) ≠ 0 := by positivity
      have h2 : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp) j
  refine h.congr fun n => prob_congr fun G _ => ?_
  rw [cycleCount_eq]
  exact Iff.rfl

/-- **Theorem 3a** (`thm:3a:distribution`). The threshold distribution corresponding to the
threshold function `A(n) = n` for the property that the graph contains a cycle of order `k` is
`1 - e^{-(2c)^k / 2k}`. -/
theorem isRegularThreshold_cycle (hk : 3 ≤ k) :
    IsRegularThreshold (fun n G => (SimpleGraph.cycleGraph k).IsContained G) (fun n => n)
      (fun c => 1 - Real.exp (-((2 * c) ^ k / (2 * k)))) := by
  have h1 : ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      (SimpleGraph.cycleGraph k).IsContained G ↔ ¬ cycleCount k G = 0 := by
    intro _ G
    rw [SimpleGraph.isContained_iff_exists_iso_subgraph, cycleCount,
      Set.ncard_eq_zero (Set.toFinite _), ← Ne, Set.ne_empty_iff_nonempty]
    rfl
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨corollary3 hk, fun c hc => ?_, fun c hc c' _ hcc => ?_, ?_, fun c hc _ N hN h => ?_⟩
  · rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
    positivity
  · have hc : 0 < c := hc
    have : (2 * c) ^ k / (2 * k) ≤ (2 * c') ^ k / (2 * k) := by gcongr
    exact sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg this)) _
  · have h2 : Tendsto (fun c : ℝ => (2 * c) ^ k / (2 * k)) atTop atTop :=
      ((tendsto_pow_atTop (by omega)).comp (tendsto_id.const_mul_atTop two_pos)).atTop_div_const
        (by positivity)
    have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_sub 1
    rwa [sub_zero] at h3
  · have h2 := (theorem3a hk hc h 0).const_sub 1
    rw [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one] at h2
    refine h2.congr' ?_
    filter_upwards [hN] with n hn
    rw [← prob_not hn]
    exact prob_congr fun G _ => (h1 G).symm

/-- **Theorem 3b** (`thm:3b`). If `N(n) ~ cn` with `c > 0`, and `γ*_k` denotes the number of
isolated cycles of order `k` contained in `Γ_{n,N}`, then the distribution of `γ*_k` tends to the
Poisson distribution with mean value `μ = (2c e^{-2c})^k / 2k`. -/
theorem theorem3b (hk : 3 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => isolatedCycleCount k G = j) atTop
      (𝓝 (((2 * c * Real.exp (-(2 * c))) ^ k / (2 * k)) ^ j *
        Real.exp (-((2 * c * Real.exp (-(2 * c))) ^ k / (2 * k))) / j.factorial)) := by
  refine tendsto_prob_poisson_of_isolated hk hc hN (fun n G => isolatedCycleCount k G)
    (T := 1 / (2 * k)) (by positivity)
    (fun n r => mean_descFactorial_isolatedCycleCount hk r) j ?_
  ring

/-- **Section 3** (`s3:remark:max`). The limit `1 - e^{-μ}` of the probability of an isolated cycle
of order `k` reaches its maximum `1 - e^{-1/(2k e^k)}` for `c = 1/2`, and then decreases. -/
theorem isolatedCycle_limit_max (hk : 3 ≤ k) :
    (∀ c : ℝ, 0 ≤ c → 1 - Real.exp (-((2 * c * Real.exp (-(2 * c))) ^ k / (2 * k))) ≤
        1 - Real.exp (-(1 / (2 * k * Real.exp k)))) ∧
      1 - Real.exp (-((2 * (1 / 2) * Real.exp (-(2 * (1 / 2 : ℝ)))) ^ k / (2 * k))) =
        1 - Real.exp (-(1 / (2 * k * Real.exp k))) ∧
      StrictAntiOn (fun c : ℝ => 1 - Real.exp (-((2 * c * Real.exp (-(2 * c))) ^ k / (2 * k))))
        (Set.Ici (1 / 2)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have he : ((Real.exp (-1)) ^ k / (2 * k) : ℝ) = 1 / (2 * k * Real.exp k) := by
    rw [← Real.exp_natCast_mul, mul_neg_one, Real.exp_neg]
    field_simp
  refine ⟨fun c hc => ?_, ?_, ?_⟩
  · rw [← he]
    have h1 : 2 * c * Real.exp (-(2 * c)) ≤ Real.exp (-1) := by
      have h2 := Real.add_one_le_exp (2 * c - 1)
      rw [sub_add_cancel] at h2
      calc 2 * c * Real.exp (-(2 * c)) ≤ Real.exp (2 * c - 1) * Real.exp (-(2 * c)) := by gcongr
        _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : (2 * c * Real.exp (-(2 * c))) ^ k / (2 * k) ≤ Real.exp (-1) ^ k / (2 * k) := by
      gcongr
    exact sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg h2)) _
  · rw [← he]
    norm_num
  · intro c hc c' _ hcc
    have hc : 1 / 2 ≤ c := hc
    have h1 : 2 * c' * Real.exp (-(2 * c')) < 2 * c * Real.exp (-(2 * c)) := by
      have h2 := Real.add_one_lt_exp (x := 2 * c' - 2 * c) (by linarith)
      have h3 : 2 * c' ≤ 2 * c * (2 * c' - 2 * c + 1) := by nlinarith
      calc 2 * c' * Real.exp (-(2 * c'))
          ≤ 2 * c * (2 * c' - 2 * c + 1) * Real.exp (-(2 * c')) := by gcongr
        _ < 2 * c * Real.exp (2 * c' - 2 * c) * Real.exp (-(2 * c')) := by gcongr
        _ = 2 * c * Real.exp (-(2 * c)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h2 : (2 * c' * Real.exp (-(2 * c'))) ^ k / (2 * k) <
        (2 * c * Real.exp (-(2 * c))) ^ k / (2 * k) := by
      have h3 : 0 ≤ 2 * c' * Real.exp (-(2 * c')) :=
        mul_nonneg (by linarith) (Real.exp_pos _).le
      exact div_lt_div_of_pos_right (pow_lt_pow_left₀ h1 h3 (by omega)) (by positivity)
    exact sub_lt_sub_left (Real.exp_lt_exp.2 (neg_lt_neg h2)) _

/-- A sequence of numbers of edges that is given for the orders `φ(0) < φ(1) < …`, with
`M(i) / φ(i)` tending to `c`, is a part of a sequence `N(n) ~ cn`. -/
theorem exists_extension {φ : ℕ → ℕ} (hφ : StrictMono φ) {c : ℝ} (hc : 0 ≤ c) {M : ℕ → ℕ}
    (hM : Tendsto (fun i => (M i : ℝ) / φ i) atTop (𝓝 c)) :
    ∃ N : ℕ → ℕ, (∀ i, N (φ i) = M i) ∧ Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c) := by
  classical
  refine ⟨Function.extend φ M fun n => ⌊c * n⌋₊, fun i => hφ.injective.extend_apply _ _ i, ?_⟩
  have h1 : Tendsto (fun n : ℕ => (⌊c * n⌋₊ : ℝ) / n) atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop hc).comp tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds] at hM h1 ⊢
  intro ε hε
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hM ε hε)
  filter_upwards [h1 ε hε, eventually_ge_atTop (φ i₀)] with n h2 h3
  by_cases h : ∃ i, φ i = n
  · obtain ⟨i, rfl⟩ := h
    rw [hφ.injective.extend_apply]
    exact hi₀ i (hφ.le_iff_le.1 h3)
  · rwa [Function.extend_apply' _ _ _ h]

/-- A bound of the mean number of isolated cycles of order `k`, for every number of edges. It is
small when `N / n` is small, and when `N / n` is large. -/
theorem mean_isolatedCycleCount_le (hk : 3 ≤ k) {n N : ℕ} (hn : 2 * k ≤ n) (h : N ≤ n.choose 2) :
    mean n N (fun G => (isolatedCycleCount k G : ℝ)) ≤
      (4 * (N / n) * min 1 (Real.exp (1 - N / n)) : ℝ) ^ k := by
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast (by omega : 6 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn : (2 * k : ℝ) ≤ n := by exact_mod_cast hn
  have hM : (n.choose 2 : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have hkM : (k : ℝ) < n.choose 2 := by rw [hM]; nlinarith
  have hkM' : k ≤ n.choose 2 := by exact_mod_cast hkM.le
  -- the probability that a given cycle is isolated
  have hiso : isoProb n N k k ≤ ((N : ℝ) / n.choose 2) ^ k * min 1 (Real.exp (1 - N / n)) ^ k := by
    have h0 : 0 ≤ ((N : ℝ) / n.choose 2) ^ k * min 1 (Real.exp (1 - N / n)) ^ k := by positivity
    by_cases hkN : k ≤ N
    · have h1 : ((n - k).choose 2 : ℝ) ≤ (n.choose 2 - k) * (1 - k / n) := by
        have h2 : (n.choose 2 - k : ℝ) * (1 - k / n) =
            n * (n - 1) / 2 - k - k * (n - 1) / 2 + k ^ 2 / n := by
          rw [hM]; field_simp; ring
        have h3 : (0 : ℝ) ≤ (k : ℝ) ^ 2 / n := by positivity
        rw [h2, Nat.cast_choose_two, Nat.cast_sub (by omega)]
        nlinarith
      have h1' : (n - k).choose 2 + k ≤ n.choose 2 := by
        have h2 : ((n - k).choose 2 : ℝ) + k ≤ n.choose 2 := by
          have h3 : (n.choose 2 - k : ℝ) * (1 - k / n) ≤ n.choose 2 - k :=
            mul_le_of_le_one_right (by linarith) (by
              have : (0 : ℝ) ≤ k / n := by positivity
              linarith)
          linarith
        exact_mod_cast h2
      have h2 := isoProb_le hkN h h1'
      have h3 : (N.descFactorial k : ℝ) / (n.choose 2).descFactorial k = edgeProb n N k := by
        rw [edgeProb_eq hkN h, Real.cast_descFactorial_eq_exp hkN,
          Real.cast_descFactorial_eq_exp hkM', Real.exp_sub, div_pow, mul_div_mul_comm]
      have h4 : ((n - k).choose 2 : ℝ) / (n.choose 2 - k : ℕ) ≤ Real.exp (-(k / n)) := by
        rw [Nat.cast_sub hkM', div_le_iff₀ (by linarith), mul_comm]
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        have := Real.add_one_le_exp (-(k / n : ℝ))
        linarith
      have h5 : (((n - k).choose 2 : ℝ) / (n.choose 2 - k : ℕ)) ^ (N - k) ≤
          min 1 (Real.exp (1 - N / n)) ^ k := by
        refine (pow_le_pow_left₀ (by positivity) h4 _).trans ?_
        rw [← Real.exp_natCast_mul, Nat.cast_sub hkN]
        have hNk : (k : ℝ) ≤ N := by exact_mod_cast hkN
        rcases le_total 1 (Real.exp (1 - N / n)) with h6 | h6
        · rw [min_eq_left h6, one_pow, Real.exp_le_one_iff, mul_neg, neg_nonpos]
          exact mul_nonneg (by linarith) (by positivity)
        · rw [min_eq_right h6, ← Real.exp_natCast_mul, Real.exp_le_exp]
          have h7 : (k : ℝ) * (k / n) ≤ k * 1 := by
            gcongr
            rw [div_le_one hn0]; linarith
          have h8 : ((N : ℝ) - k) * -(k / n) = k * (k / n) - k * (N / n) := by ring
          rw [h8]; linarith
      rw [h3] at h2
      refine h2.trans (mul_le_mul (edgeProb_le h k) h5 (by positivity) (by positivity))
    · rw [isoProb, ite_eq_right hkN]
      exact h0
  have h1 := mean_descFactorial_isolatedCycleCount (n := n) (N := N) hk 1
  simp only [Nat.descFactorial_one, pow_one, one_mul] at h1
  have h2 : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.descFactorial_le_pow n k
  have h3 : (n : ℝ) * (N / n.choose 2) ≤ 4 * (N / n) := by
    rw [hM, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by nlinarith) hn0]
    have : (0 : ℝ) ≤ N * n := by positivity
    nlinarith
  have h4 : (1 / (2 * k) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  rw [h1]
  calc 1 / (2 * k) * (n.descFactorial k : ℝ) * isoProb n N k k
      ≤ 1 * (n : ℝ) ^ k * (((N : ℝ) / n.choose 2) ^ k * min 1 (Real.exp (1 - N / n)) ^ k) := by
        have := isoProb_nonneg n N k k
        gcongr
    _ = (n * (N / n.choose 2) * min 1 (Real.exp (1 - N / n))) ^ k := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ _ := by gcongr

/-- **Section 3** (`s3:remark`). The probability that `Γ_{n,N}` contains an isolated cycle of order
`k` never approaches `1`: for large `n` it is, for every `N`, at most
`1 - e^{-1/(2k e^k)} + ε`. -/
theorem prob_isolatedCycle_lt (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ N ≤ n.choose 2, prob n N (fun G => 0 < isolatedCycleCount k G) <
      1 - Real.exp (-(1 / (2 * k * Real.exp k))) + ε := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set m : ℝ := 1 - Real.exp (-(1 / (2 * k * Real.exp k))) with hm
  have hm0 : 0 ≤ m := by
    rw [hm, sub_nonneg, Real.exp_le_one_iff, neg_nonpos]; positivity
  -- the numbers of edges of smaller and of larger order than `n`
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ (4 * η) ^ k < ε := by
    have h1 : Tendsto (fun x : ℝ => (4 * x) ^ k) (𝓝 0) (𝓝 0) := by
      have : Continuous fun x : ℝ => (4 * x) ^ k := by fun_prop
      have h2 := this.tendsto 0
      rwa [mul_zero, zero_pow (by omega)] at h2
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.1 (h1.eventually_lt_const hε)
    exact ⟨δ / 2, by positivity, hδ (by
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]; linarith)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ y ≥ K, (4 * y * Real.exp (1 - y)) ^ k < ε := by
    have h1 : Tendsto (fun y : ℝ => (4 * y * Real.exp (1 - y)) ^ k) atTop (𝓝 0) := by
      have h2 := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul
        (4 * Real.exp 1)).pow k)
      rw [mul_zero, zero_pow (by omega)] at h2
      refine h2.congr fun y => ?_
      rw [Real.exp_sub, Real.exp_neg, pow_one]
      congr 1
      field_simp
    exact eventually_atTop.1 (h1.eventually_lt_const hε)
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ N ≤ n.choose 2, ((N : ℝ) / n ≤ η ∨ K ≤ (N : ℝ) / n) →
      prob n N (fun G => 0 < isolatedCycleCount k G) < m + ε := by
    filter_upwards [eventually_ge_atTop (2 * k)] with n hn N hN h
    have h1 := (prob_pos_le_mean (n := n) (N := N) fun G => isolatedCycleCount k G).trans
      (mean_isolatedCycleCount_le hk hn hN)
    have h2 : (4 * (N / n) * min 1 (Real.exp (1 - N / n)) : ℝ) ^ k < ε := by
      have hy : (0 : ℝ) ≤ (N : ℝ) / n := by positivity
      rcases h with h | h
      · refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) ?_ k) hη
        calc 4 * (N / n) * min 1 (Real.exp (1 - N / n)) ≤ 4 * η * 1 :=
              mul_le_mul (by linarith) (min_le_left _ _) (by positivity) (by positivity)
          _ = 4 * η := mul_one _
      · refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) ?_ k) (hK _ h)
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    linarith
  -- otherwise there are numbers of edges `N ~ cn` with a larger probability than the limit
  by_contra hcon
  have hfreq : ∃ᶠ n : ℕ in atTop, ∃ N ≤ n.choose 2, m + ε ≤
      prob n N (fun G => 0 < isolatedCycleCount k G) := by
    rw [Filter.not_eventually] at hcon
    exact hcon.mono fun n hn => by push Not at hn; exact hn
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop
    ((hfreq.and_eventually hsmall).and_eventually (eventually_gt_atTop 0))
  choose hbad hpos using hbad
  choose hbad hgood using hbad
  choose L hL hLbad using hbad
  have hrange : ∀ i, (L i : ℝ) / φ i ∈ Set.Icc η K := by
    intro i
    by_contra hno
    refine (hgood i (L i) (hL i) ?_).not_ge (hLbad i)
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hno
    exact hno.imp le_of_lt le_of_lt
  obtain ⟨c, hc, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hrange
  have hc0 : 0 < c := hη0.trans_le hc.1
  obtain ⟨N, hNφ, hN⟩ := exists_extension (hφ.comp hψ) hc0.le (M := L ∘ ψ) hlim
  have h1 := (theorem3b hk hc0 hN 0).const_sub 1
  rw [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one] at h1
  have h2 := h1.eventually_lt_const (u := m + ε)
    (lt_of_le_of_lt ((isolatedCycle_limit_max hk).1 c hc0.le) (by linarith))
  obtain ⟨i, hi, hiA⟩ := ((hφ.comp hψ).tendsto_atTop.eventually
    (h2.and (admissible_of_tendsto_div hN))).exists
  have h3 := hLbad (ψ i)
  have h4 : N (φ (ψ i)) = L (ψ i) := hNφ i
  simp only [Function.comp_apply] at hi hiA
  rw [← prob_not hiA, h4] at hi
  refine hi.not_ge (h3.trans_eq (prob_congr fun G _ => ?_))
  exact Nat.pos_iff_ne_zero

/-- **Section 3** (`s3:remark:threshold`). For isolated cycles of order `k` there is no threshold in
the ordinary sense. -/
theorem not_isThreshold_isolatedCycle (hk : 3 ≤ k) :
    ¬ ∃ A : ℕ → ℝ, IsThreshold (fun _ G => 0 < isolatedCycleCount k G) A := by
  rintro ⟨A, hA⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set m : ℝ := 1 - Real.exp (-(1 / (2 * k * Real.exp k))) with hm
  have hm0 : 0 < m := by
    rw [hm, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]; positivity
  have hm1 : m < 1 := by
    rw [hm]; linarith [Real.exp_pos (-(1 / (2 * k * Real.exp k)))]
  have hA0 := hA.tendsto_atTop.eventually_gt_atTop 0
  by_cases hcase : Tendsto (fun n : ℕ => (n.choose 2 : ℝ) / A n) atTop atTop
  · -- with all edges the probability would tend to `1`
    have h1 := hA.one (fun n => n.choose 2) (Eventually.of_forall fun n => le_rfl) hcase
    have h2 := prob_isolatedCycle_lt hk (ε := (1 - m) / 2) (by linarith)
    obtain ⟨n, h3, h4⟩ := (h2.and (h1.eventually_const_lt
      (show m + (1 - m) / 2 < 1 by linarith))).exists
    exact (h3 _ le_rfl).not_gt h4
  · -- otherwise `A(n)` is of the order of magnitude `n²` for infinitely many `n`
    rw [tendsto_atTop] at hcase
    push Not at hcase
    obtain ⟨C, hC⟩ := hcase
    classical
    let S : Set ℕ := {n | (n.choose 2 : ℝ) / A n < C}
    let N : ℕ → ℕ := fun n => if n ∈ S then ⌊(1 / 2 : ℝ) * n⌋₊ else 0
    have hhalf : Tendsto (fun n : ℕ => (⌊(1 / 2 : ℝ) * n⌋₊ : ℝ) / n) atTop (𝓝 (1 / 2)) :=
      (tendsto_nat_floor_mul_div_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have hNle : ∀ n, N n ≤ ⌊(1 / 2 : ℝ) * n⌋₊ := fun n => by
      simp only [N]; split_ifs <;> simp
    have hNA : Tendsto (fun n => (N n : ℝ) / A n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => C * 2 / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_natCast_div_atTop (tendsto_sub_atTop_nat 1) _
      refine squeeze_zero' (hA0.mono fun n hn => by positivity) ?_ h1
      filter_upwards [hA0, eventually_ge_atTop 2] with n h2 h3
      have h4 : (2 : ℝ) ≤ n := by exact_mod_cast h3
      have h5 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [h5]
      by_cases hS : n ∈ S
      · have h6 : (n.choose 2 : ℝ) / A n < C := hS
        rw [div_lt_iff₀ h2, Nat.cast_choose_two] at h6
        have h7 : (N n : ℝ) ≤ 1 / 2 * n :=
          (Nat.cast_le.2 (hNle n)).trans (Nat.floor_le (by positivity))
        rw [div_le_div_iff₀ h2 (by linarith)]
        nlinarith
      · have hC0 : 0 ≤ C := by
          have h6 : C ≤ (n.choose 2 : ℝ) / A n := not_lt.1 hS
          by_contra hneg
          obtain ⟨n', h7, h8⟩ := (hC.and_eventually hA0).exists
          have : (0 : ℝ) ≤ (n'.choose 2 : ℝ) / A n' := by positivity
          linarith
        simp only [N, ite_eq_right hS, Nat.cast_zero, zero_div]
        have : (0 : ℝ) < n - 1 := by linarith
        positivity
    have hNad : Admissible N :=
      (admissible_of_tendsto_div hhalf).mono fun n hn => (hNle n).trans hn
    have h1 := hA.zero N hNad hNA
    have h2 := (theorem3b hk (by norm_num) hhalf 0).const_sub 1
    rw [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one,
      (isolatedCycle_limit_max hk).2.1, ← hm] at h2
    obtain ⟨n, ⟨⟨hnS, h3⟩, h4⟩, h5⟩ := (((hC.and_eventually (h1.eventually_lt_const
      (half_pos hm0))).and_eventually (h2.eventually_const_lt (half_lt_self hm0))).and_eventually
      (admissible_of_tendsto_div hhalf)).exists
    have h6 : N n = ⌊(1 / 2 : ℝ) * n⌋₊ := ite_eq_left hnS
    rw [h6] at h3
    rw [← prob_not h5] at h4
    refine (h3.trans (h4.trans_eq (prob_congr fun G _ => ?_))).false
    exact Nat.pos_iff_ne_zero.symm

/-- **Theorem 3c** (`thm:3c`). If `N(n) ~ cn` with `c > 0`, and `δ_k` denotes the number of
components of `Γ_{n,N}` that consist of `k ≥ 3` points and `k` edges, then the distribution of `δ_k`
tends to the Poisson distribution with mean value
`ω = ((2c e^{-2c})^k / 2k) (1 + k + k²/2! + … + k^{k-3} / (k-3)!)`. -/
theorem theorem3c (hk : 3 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => componentCount k k G = j) atTop
      (𝓝 (unicyclicParameter k c ^ j * Real.exp (-unicyclicParameter k c) / j.factorial)) := by
  refine tendsto_prob_poisson_of_isolated hk hc hN (fun n G => componentCount k k G)
    (T := External.Renyi1959Connected.theta k / k.factorial) (by positivity)
    (fun n r => mean_descFactorial_componentCount k k r) j ?_
  rw [← sum_div_eq_theta hk, unicyclicParameter]
  ring

/-- **Section 3** (`s3:similar`). Similar results hold for other types of subgraphs, for example the
complete subgraphs of order `k`: if `N(n) ~ c n^{2(1 - 1/(k-1))}` with `c > 0`, the distribution of
their number tends to the Poisson distribution with mean value `(2c)^{binom(k, 2)} / k!`. -/
theorem tendsto_prob_completeCount (hk : 3 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => N n / (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ)))) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => copies {(⊤ : SimpleGraph (Fin k))} G = j) atTop
      (𝓝 (((2 * c) ^ k.choose 2 / k.factorial) ^ j *
        Real.exp (-((2 * c) ^ k.choose 2 / k.factorial)) / j.factorial)) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn0 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n := tendsto_natCast_atTop_atTop.eventually_gt_atTop 0
  -- `2N / n²` by the quotient that tends to `c`
  have hN2 : ∀ n : ℕ, (0 : ℝ) < n → 2 * N n / (n : ℝ) ^ 2 =
      2 * (N n / (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ)))) * (n : ℝ) ^ (-(2 / (k - 1 : ℝ))) := by
    intro n hn
    have h1 : (n : ℝ) ^ (-(2 / (k - 1 : ℝ))) =
        (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ))) / (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn]
      congr 1
      push_cast; ring
    have h2 : (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
    rw [h1]
    field_simp
  have hsq : Tendsto (fun n : ℕ => 2 * N n / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(2 / (k - 1 : ℝ)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    have h2 := (hN.const_mul 2).mul h1
    rw [mul_zero] at h2
    exact h2.congr' (hn0.mono fun n hn => (hN2 n hn).symm)
  have hp := (div_choose_two_isEquivalent N).symm.tendsto_nhds hsq
  have hAd : Admissible N := by
    filter_upwards [hp.eventually_le_const one_pos, eventually_ge_atTop 2] with n h1 h2
    have h3 : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos h2
    rw [div_le_one h3] at h1
    exact_mod_cast h1
  have hinf : Tendsto N atTop atTop := by
    have h1 : (0 : ℝ) < 2 * (1 - 1 / (k - 1 : ℝ)) := by
      have : 1 / (k - 1 : ℝ) ≤ 1 / 2 := by gcongr
      linarith
    have h2 := hN.pos_mul_atTop hc ((tendsto_rpow_atTop h1).comp tendsto_natCast_atTop_atTop)
    refine tendsto_natCast_atTop_iff.1 (h2.congr' (hn0.mono fun n hn => ?_))
    have h3 : (n : ℝ) ^ (2 * (1 - 1 / (k - 1 : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
    simp only [Function.comp_apply]
    field_simp
  -- the powers of `n` cancel
  have hpow : ∀ a b : ℕ, 2 * a = b * (k - 1) → Tendsto (fun n : ℕ => (n : ℝ) ^ b *
      (2 * N n / (n : ℝ) ^ 2) ^ a) atTop (𝓝 ((2 * c) ^ a)) := by
    intro a b hab
    refine ((hN.const_mul 2).pow a).congr' (hn0.mono fun n hn => ?_)
    dsimp only
    rw [hN2 n hn, mul_pow _ ((n : ℝ) ^ _), ← Real.rpow_natCast ((n : ℝ) ^ (-(2 / (k - 1 : ℝ)))),
      ← Real.rpow_mul hn.le, mul_left_comm, ← Real.rpow_natCast (n : ℝ) b, ← Real.rpow_add hn]
    have h1 : (b : ℝ) + -(2 / (k - 1 : ℝ)) * a = 0 := by
      have h2 : (2 * a : ℝ) = b * (k - 1) := by rw [← hk1]; exact_mod_cast hab
      have h3 : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      linarith
    rw [h1, Real.rpow_zero, mul_one]
  have hB : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ((N n : ℝ) / n.choose 2) ^ (k - 1)) atTop
      (𝓝 ((2 * c) ^ (k - 1))) :=
    ((Asymptotics.IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) ^ 2)).mul
      ((div_choose_two_isEquivalent N).pow (k - 1))).symm.tendsto_nhds (hpow _ _ rfl)
  have hl : (⊤ : SimpleGraph (Fin k)).edgeSet.ncard = k.choose 2 := by
    classical
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hd : ∀ v : Fin k, ((⊤ : SimpleGraph (Fin k)).neighborSet v).ncard = k - 1 := by
    intro v
    rw [SimpleGraph.neighborSet_top, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hT : {H : SimpleGraph (Fin k) | Nonempty ((⊤ : SimpleGraph (Fin k)) ≃g H)} = {⊤} := by
    ext H
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨φ⟩
      ext u v
      rw [SimpleGraph.top_adj, ← φ.symm.map_rel_iff, SimpleGraph.top_adj]
      exact φ.symm.injective.ne_iff
    · rintro rfl
      exact ⟨SimpleGraph.Iso.refl⟩
  have : NeZero k := ⟨by omega⟩
  have h := tendsto_prob_isoCount (F := (⊤ : SimpleGraph (Fin k))) SimpleGraph.connected_top hd hl
    hAd hinf hp (hB.eventually_le_const (lt_add_one _)) (hpow (k.choose 2) k (by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]))
    (a := (2 * c) ^ k.choose 2 / k.factorial) (by
      rw [hT, Set.ncard_singleton]; push_cast; ring) j
  refine h.congr fun n => prob_congr fun G _ => ?_
  have h1 : copies {(⊤ : SimpleGraph (Fin k))} G = isoCount (⊤ : SimpleGraph (Fin k)) G := by
    rw [isoCount, ← ncard_inComplete fun S => S.verts.ncard = k ∧
      Nonempty ((⊤ : SimpleGraph (Fin k)) ≃g S.coe), copies]
    congr 1
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
    constructor
    · rintro ⟨φ⟩
      have := Nat.card_congr φ.toEquiv
      rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at this
      exact ⟨this, ⟨φ.symm⟩⟩
    · rintro ⟨-, ⟨φ⟩⟩
      exact ⟨φ.symm⟩
  rw [h1]

end Erdos1960
