module

public import Erdos1960.Section7.Poisson

/-! # Section 7: the number of isolated trees of large order, for `c ≠ 1/2`

The number of isolated trees of order `h = (1/α_n) (log n - (5/2) log log n) + l_n`, and the number
of those of order at least `h`, have approximately Poisson laws when `l_n` is bounded. The laws are
stated with a sequence `l'_n` in the mean value, for which `l_n - l'_n → 0`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset Asymptotics

variable {c : ℝ} {N : ℕ → ℕ} {h : ℕ → ℕ} {l l' : ℕ → ℝ}

/-- From `U_n e^{α_n l_n} → q` to `U_n - q e^{-α l'_n} → 0`, for bounded `l_n` and
`l_n - l'_n → 0`. -/
theorem tendsto_sub_mul_exp (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (hl : l =O[atTop] fun _ => (1 : ℝ)) (hl' : Tendsto (fun n => l n - l' n) atTop (𝓝 0))
    {U : ℕ → ℝ} {q : ℝ}
    (hU : Tendsto (fun n => U n * Real.exp (alpha (N n / n) * l n)) atTop (𝓝 q)) :
    Tendsto (fun n => U n - q * Real.exp (-(alpha c * l' n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => alpha (N n / n) * l n - alpha c * l' n) atTop (𝓝 0) := by
    have h2 : (fun n => (alpha (N n / n) - alpha c) * l n) =o[atTop] fun _ => (1 : ℝ) := by
      have h3 : (fun n => alpha (N n / n) - alpha c) =o[atTop] fun _ => (1 : ℝ) := by
        rw [isLittleO_one_iff]
        simpa using (tendsto_alpha_ratio hc hN).sub_const (alpha c)
      simpa using h3.mul_isBigO hl
    have h4 := ((isLittleO_one_iff ℝ).1 h2).add (hl'.const_mul (alpha c))
    rw [mul_zero, add_zero] at h4
    refine h4.congr fun n => ?_
    ring
  -- `e^{-α l'_n}` is bounded
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ᶠ n in atTop, Real.exp (-(alpha c * l' n)) ≤ B := by
    obtain ⟨B, hB, h2⟩ := hl.exists_pos
    refine ⟨Real.exp (|alpha c| * (B + 1)), ?_⟩
    filter_upwards [h2.bound, hl'.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
      hl'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n h3 h4 h5
    rw [norm_one, mul_one, Real.norm_eq_abs] at h3
    refine Real.exp_le_exp.2 ((neg_le_abs _).trans ?_)
    rw [abs_mul]
    gcongr
    rw [abs_le] at h3 ⊢
    constructor <;> linarith [h3.1, h3.2]
  have h2 : Tendsto (fun n => U n * Real.exp (alpha (N n / n) * l n) *
      Real.exp (-(alpha (N n / n) * l n - alpha c * l' n)) - q) atTop (𝓝 0) := by
    have := (hU.mul ((Real.continuous_exp.tendsto _).comp h1.neg)).sub_const q
    simpa using this
  have h3 : (fun n => Real.exp (-(alpha c * l' n))) =O[atTop] fun _ => (1 : ℝ) := by
    refine IsBigO.of_bound B ?_
    filter_upwards [hB] with n h4
    rwa [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, mul_one]
  have h4 := ((isLittleO_one_iff ℝ).2 h2).mul_isBigO h3
  rw [mul_one, isLittleO_one_iff] at h4
  refine h4.congr fun n => ?_
  rw [sub_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [show alpha (N n / n) * l n + (-(alpha (N n / n) * l n - alpha c * l' n) +
    -(alpha c * l' n)) = 0 by ring, Real.exp_zero, mul_one]

/-- The binomial moments of the number of isolated trees of order `k`, by the mean number of
tuples. -/
theorem mean_choose_treeCount_eq_tupleMean {n N k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    mean n N (fun G => ((treeCount k G).choose r : ℝ)) =
      tupleMean n N (fun _ : Fin r => k) / r.factorial := by
  rw [mean_choose_treeCount_eq_isoProb hk, tupleMean]
  simp only [sum_const, prod_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- The sum of the mean numbers of tuples of isolated trees with orders `O(log n)` in a set `s_n`
approaches `λ_n^r`, when the sum of the terms `treeTerm` over `s_n` approaches `λ_n`. -/
theorem tendsto_sum_tupleMean_sub_pow (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {K : ℝ} {s : ℕ → Finset ℕ}
    (hs : ∀ᶠ n in atTop, ∀ k ∈ s n, 1 ≤ k ∧ (k : ℝ) ≤ K * Real.log n) {lam : ℕ → ℝ}
    (hlam : lam =O[atTop] fun _ => (1 : ℝ))
    (hU : Tendsto (fun n => ∑ k ∈ s n, treeTerm n (N n) k - lam n) atTop (𝓝 0)) {r : ℕ}
    (hr : 1 ≤ r) :
    Tendsto (fun n => ∑ κ ∈ Fintype.piFinset fun _ : Fin r => s n, tupleMean n (N n) κ -
      lam n ^ r) atTop (𝓝 0) := by
  obtain ⟨C, hC, h1⟩ := tupleMean_eq_prod_treeTerm hc hc' hN K hr
  have h2 := tendsto_pow_sub_pow hlam hU r
  have hb : Tendsto (fun n : ℕ => C * (Real.log n ^ 2 / n)) atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div 2).const_mul C
  have h3 : Tendsto (fun n => ∑ κ ∈ Fintype.piFinset fun _ : Fin r => s n,
      tupleMean n (N n) κ - (∑ k ∈ s n, treeTerm n (N n) k) ^ r) atTop (𝓝 0) := by
    have hUO : (fun n => ∑ k ∈ s n, treeTerm n (N n) k) =O[atTop] fun _ => (1 : ℝ) := by
      simpa using ((isLittleO_one_iff ℝ).2 hU).isBigO.add hlam
    have h4 := ((isLittleO_one_iff ℝ).2 (hb.const_mul 2 |>.trans (by simp))).mul_isBigO
      (hUO.pow r)
    simp only [one_pow, mul_one] at h4
    refine squeeze_zero_norm' ?_ ((isLittleO_one_iff ℝ).1 h4)
    filter_upwards [h1, hs, hb.eventually (gt_mem_nhds one_pos)] with n h5 h6 h7
    rw [sum_pow', ← sum_sub_distrib, mul_sum]
    refine norm_sum_le_of_le _ fun κ hκ => ?_
    have h8 := fun i => h6 _ (Fintype.mem_piFinset.1 hκ i)
    obtain ⟨θ, h9, h10⟩ := h5 κ (fun i => (h8 i).1) fun i => (h8 i).2
    have h11 : 0 ≤ ∏ i, treeTerm n (N n) (κ i) := prod_nonneg fun i _ => treeTerm_nonneg _ _ _
    rw [h10, ← mul_sub_one, norm_mul, Real.norm_of_nonneg h11, mul_comm, Real.norm_eq_abs]
    gcongr
    exact (Real.abs_exp_sub_one_le (h9.trans h7.le)).trans (by gcongr)
  simpa using h3.add h2

/-- The sum of the terms `treeTerm` over the orders between `h` and `K log n`: the terms after the
first one form a geometric series with the quotient `e^{-α}`. -/
theorem tendsto_sum_treeTerm_mul_exp (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =o[atTop] fun n : ℕ => Real.log n) {K : ℝ} (hK : 1 / alpha c < K) :
    Tendsto (fun n : ℕ => (∑ k ∈ Icc (h n) ⌊K * Real.log n⌋₊, treeTerm n (N n) k) *
      Real.exp (alpha (N n / n) * l n)) atTop
        (𝓝 (alpha c ^ (5 / 2 : ℝ) / (2 * c * √(2 * Real.pi)) * (1 - Real.exp (-alpha c))⁻¹)) := by
  have hα := alpha_pos hc hc'
  have hr : Real.exp (-alpha c) < 1 := by simpa using hα
  set q : ℝ := alpha c ^ (5 / 2 : ℝ) / (2 * c * √(2 * Real.pi)) with hq
  have hq0 : 0 < q := by positivity
  set F : ℕ → ℕ → ℝ := fun n j => if h n + j ≤ ⌊K * Real.log n⌋₊ then
    treeTerm n (N n) (h n + j) * Real.exp (alpha (N n / n) * l n) else 0 with hF
  have hshift : ∀ j : ℕ, (fun n => l n + j) =o[atTop] fun n : ℕ => Real.log n := fun j =>
    hl.add (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_log_nat_atTop)))
  have hhshift : ∀ j : ℕ, ∀ᶠ n in atTop, ((h n + j : ℕ) : ℝ) =
      treeSize (alpha (N n / n)) n + (l n + j) := fun j => by
    filter_upwards [hh] with n h1
    push_cast; rw [h1]; ring
  -- every term
  have hlim : ∀ j, Tendsto (F · j) atTop (𝓝 (q * Real.exp (-alpha c) ^ j)) := by
    intro j
    have h1 := (tendsto_treeTerm_mul_exp hc hc' hN (hhshift j) (hshift j)).mul
      ((Real.continuous_exp.tendsto _).comp ((tendsto_alpha_ratio hc hN).mul_const (j : ℝ)).neg)
    have h2 : Real.exp (-(alpha c * j)) = Real.exp (-alpha c) ^ j := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [(tendsto_order_div hc hc' hN (hhshift j) (hshift j)).eventually
      (gt_mem_nhds hK), tendsto_log_nat_atTop.eventually_gt_atTop 0] with n h3 h4
    have h5 : h n + j ≤ ⌊K * Real.log n⌋₊ := Nat.le_floor ((div_lt_iff₀ h4).1 h3).le
    simp only [hF, ite_eq_left h5, Function.comp_apply]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  -- a common bound
  have hbound : ∀ᶠ n in atTop, ∀ j, ‖F n j‖ ≤
      Real.exp 1 * (q + 1) * Real.exp (-(alpha c / 2)) ^ j := by
    filter_upwards [(tendsto_treeTerm_mul_exp hc hc' hN hh hl).eventually
      (gt_mem_nhds (lt_add_one q)), (tendsto_order_atTop hc hc' hN hh hl).eventually_ge_atTop 1,
      (tendsto_alpha_ratio hc hN).eventually (lt_mem_nhds (half_lt_self hα))] with n h1 h2 h3 j
    have h4 : 0 ≤ Real.exp 1 * (q + 1) * Real.exp (-(alpha c / 2)) ^ j := by positivity
    simp only [hF]
    split_ifs with h5
    · rw [Real.norm_of_nonneg (mul_nonneg (treeTerm_nonneg _ _ _) (Real.exp_pos _).le)]
      have h6 : treeWeight (h n + j) ≤ Real.exp 1 * treeWeight (h n) := by
        have h7 := le_treeWeight h2
        have h8 : (0 : ℝ) < h n := by exact_mod_cast h2
        calc treeWeight (h n + j) ≤ 1 / ((h n + j : ℕ) : ℝ) ^ (5 / 2 : ℝ) :=
              treeWeight_le (by omega)
          _ ≤ 1 / (h n : ℝ) ^ (5 / 2 : ℝ) := by
              gcongr
              exact Nat.le_add_right _ _
          _ = Real.exp 1 * (Real.exp (-1) / (h n : ℝ) ^ (5 / 2 : ℝ)) := by
              rw [← mul_div_assoc, ← Real.exp_add]; norm_num
          _ ≤ _ := by gcongr
      have h7 : treeTerm n (N n) (h n + j) ≤ Real.exp 1 * treeTerm n (N n) (h n) *
          Real.exp (-(alpha c / 2)) ^ j := by
        have h8 : Real.exp (-(alpha (N n / n) * (h n + j : ℕ))) ≤
            Real.exp (-(alpha (N n / n) * h n)) * Real.exp (-(alpha c / 2)) ^ j := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          push_cast
          nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
        have h9 := treeWeight_nonneg (h n)
        calc treeTerm n (N n) (h n + j) ≤ n / (2 * (N n / n)) * (Real.exp 1 * treeWeight (h n)) *
              (Real.exp (-(alpha (N n / n) * h n)) * Real.exp (-(alpha c / 2)) ^ j) := by
              unfold treeTerm
              gcongr
          _ = _ := by unfold treeTerm; ring
      calc treeTerm n (N n) (h n + j) * Real.exp (alpha (N n / n) * l n)
          ≤ Real.exp 1 * treeTerm n (N n) (h n) * Real.exp (-(alpha c / 2)) ^ j *
              Real.exp (alpha (N n / n) * l n) := by gcongr
        _ = Real.exp 1 * (treeTerm n (N n) (h n) * Real.exp (alpha (N n / n) * l n)) *
              Real.exp (-(alpha c / 2)) ^ j := by ring
        _ ≤ _ := by gcongr
    · rwa [norm_zero]
  have hsum : Summable fun j : ℕ =>
      Real.exp 1 * (q + 1) * Real.exp (-(alpha c / 2)) ^ j :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (by simpa using hα)).mul_left _
  have h1 := tendsto_tsum_of_dominated_convergence hsum hlim hbound
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr] at h1
  refine h1.congr fun n => ?_
  have h2 : Icc (h n) ⌊K * Real.log n⌋₊ = Ico (h n) (⌊K * Real.log n⌋₊ + 1) := by
    ext k; simp only [mem_Icc, mem_Ico]; omega
  rw [h2, sum_Ico_eq_sum_range, sum_mul,
    tsum_eq_sum (s := range (⌊K * Real.log n⌋₊ + 1 - h n)) fun j hj => ?_]
  · refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    exact ite_eq_left (by omega)
  · have : ¬ j < ⌊K * Real.log n⌋₊ + 1 - h n := fun h3 => hj (mem_range.2 h3)
    exact ite_eq_right (by omega)

/-- A bounded sequence of positive numbers of the form `q e^{-α l'_n}`. -/
private theorem exists_mean_bounds (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) (hl' : Tendsto (fun n => l n - l' n) atTop (𝓝 0)) {q : ℝ}
    (hq : 0 < q) : ∃ B : ℝ, ∀ᶠ n in atTop, 0 ≤ q * Real.exp (-(alpha c * l' n)) ∧
      q * Real.exp (-(alpha c * l' n)) ≤ B := by
  have hα := alpha_pos hc hc'
  obtain ⟨B, hB, h2⟩ := hl.exists_pos
  refine ⟨q * Real.exp (alpha c * (B + 1)), ?_⟩
  filter_upwards [h2.bound, hl'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n h3 h4
  rw [norm_one, mul_one, Real.norm_eq_abs, abs_le] at h3
  refine ⟨by positivity, ?_⟩
  gcongr
  rw [← mul_neg]
  gcongr
  linarith [h3.1]

/-- Theorem 7b, with a sequence `l'_n` in the mean value for which `l_n - l'_n → 0`. -/
theorem tendsto_prob_treeCount_large (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) (hl' : Tendsto (fun n => l n - l' n) atTop (𝓝 0))
    (j : ℕ) :
    Tendsto (fun n => (prob n (N n) fun G => treeCount (h n) G = j) -
      (alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l' n)) / (2 * c * √(2 * Real.pi))) ^ j *
        Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l' n)) /
          (2 * c * √(2 * Real.pi)))) / j.factorial) atTop (𝓝 0) := by
  have hα := alpha_pos hc hc'
  have hlo : l =o[atTop] fun n : ℕ => Real.log n := hl.trans_isLittleO
    (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_log_nat_atTop)))
  obtain ⟨a, b, _, _, _, hev⟩ := exists_ratio_bounds hc hc' hN
  have hU := tendsto_sub_mul_exp hc hN hl hl' (tendsto_treeTerm_mul_exp hc hc' hN hh hlo)
  simp_rw [mul_div_right_comm (alpha c ^ (5 / 2 : ℝ))]
  set q : ℝ := alpha c ^ (5 / 2 : ℝ) / (2 * c * √(2 * Real.pi)) with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨B, hB⟩ := exists_mean_bounds hc hc' hl hl' hq0
  refine tendsto_prob_sub_poisson (hev.mono fun n hn => hn.2.2.1) (fun n G => treeCount (h n) G)
    hB (fun r hr => ?_) j
  have h1 := tendsto_sum_tupleMean_sub_pow hc hc' hN (K := 1 / alpha c + 1) (s := fun n => {h n})
    ?_ (lam := fun n => q * Real.exp (-(alpha c * l' n))) ?_ (by simpa using hU) hr
  · have h2 := h1.div_const (r.factorial : ℝ)
    rw [zero_div] at h2
    refine h2.congr' ?_
    filter_upwards [(tendsto_order_atTop hc hc' hN hh hlo).eventually_ge_atTop 1] with n hn
    rw [mean_choose_treeCount_eq_tupleMean hn, sub_div, Fintype.piFinset_singleton, sum_singleton]
  · filter_upwards [(tendsto_order_atTop hc hc' hN hh hlo).eventually_ge_atTop 1,
      eventually_order_le hc hc' hN hh hlo] with n h2 h3 k hk
    rw [mem_singleton.1 hk]
    exact ⟨h2, h3⟩
  · refine IsBigO.of_bound B ?_
    filter_upwards [hB] with n hn
    rw [Real.norm_of_nonneg hn.1, norm_one, mul_one]
    exact hn.2

/-- Theorem 7b for the trees of order at least `h`, with a sequence `l'_n` in the mean value for
which `l_n - l'_n → 0`. -/
theorem tendsto_prob_treeCountFrom_large (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =O[atTop] fun _ => (1 : ℝ)) (hl' : Tendsto (fun n => l n - l' n) atTop (𝓝 0))
    (j : ℕ) :
    Tendsto (fun n => (prob n (N n) fun G => treeCountFrom (h n) G = j) -
      (alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l' n)) /
        (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c)))) ^ j *
        Real.exp (-(alpha c ^ (5 / 2 : ℝ) * Real.exp (-(alpha c * l' n)) /
          (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c))))) / j.factorial) atTop (𝓝 0) := by
  have hα := alpha_pos hc hc'
  have hr0 : 0 < 1 - Real.exp (-alpha c) := by
    have : Real.exp (-alpha c) < 1 := by simpa using hα
    linarith
  have hlo : l =o[atTop] fun n : ℕ => Real.log n := hl.trans_isLittleO
    (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_log_nat_atTop)))
  obtain ⟨a, b, _, _, _, hev⟩ := exists_ratio_bounds hc hc' hN
  simp_rw [mul_div_right_comm (alpha c ^ (5 / 2 : ℝ))]
  set q : ℝ := alpha c ^ (5 / 2 : ℝ) / (2 * c * √(2 * Real.pi) * (1 - Real.exp (-alpha c)))
    with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨B, hB⟩ := exists_mean_bounds hc hc' hl hl' hq0
  refine tendsto_prob_sub_poisson (hev.mono fun n hn => hn.2.2.1)
    (fun n G => treeCountFrom (h n) G) hB (fun r hr => ?_) j
  obtain ⟨r, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨K₀, _, hK₀⟩ := tendsto_sum_tupleMean_large hc hc' hN r
  -- the orders up to `K log n`
  set K : ℝ := max K₀ (1 / alpha c + 1) with hK
  have hKα : 1 / alpha c < K := (lt_add_one _).trans_le (le_max_right _ _)
  have hK0 : 0 < K := (one_div_pos.2 hα).trans hKα
  set R : ℕ → ℕ := fun n => ⌊K * Real.log n⌋₊ with hR
  have hU := tendsto_sub_mul_exp hc hN hl hl' (tendsto_sum_treeTerm_mul_exp hc hc' hN hh hlo hKα)
  have hqq : alpha c ^ (5 / 2 : ℝ) / (2 * c * √(2 * Real.pi)) * (1 - Real.exp (-alpha c))⁻¹ =
      q := by rw [hq, ← div_eq_mul_inv, div_div]
  rw [hqq] at hU
  have h1 := tendsto_sum_tupleMean_sub_pow hc hc' hN (K := K) (s := fun n => Icc (h n) (R n))
    ?_ (lam := fun n => q * Real.exp (-(alpha c * l' n))) ?_ hU hr
  · have h2 := hK₀ K (le_max_left _ _)
      (fun n => (Fintype.piFinset fun _ : Fin (r + 1) => Icc (max (h n) 1) n) \
        Fintype.piFinset fun _ : Fin (r + 1) => Icc (max (h n) 1) (R n)) fun n κ hκ => by
          rw [Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset] at hκ
          have h3 := fun i => mem_Icc.1 (hκ.1 i)
          refine ⟨fun i => ⟨(le_max_right _ _).trans (h3 i).1, (h3 i).2⟩, ?_⟩
          obtain ⟨i, hi⟩ := not_forall.1 hκ.2
          refine ⟨i, Nat.lt_of_floor_lt (not_le.1 fun h4 => hi (mem_Icc.2 ⟨(h3 i).1, h4⟩))⟩
    have h3 := (h2.add h1).div_const ((r + 1).factorial : ℝ)
    rw [add_zero, zero_div] at h3
    have h4 := (tendsto_log_pow_div 1).const_mul K
    rw [mul_zero] at h4
    refine h3.congr' ?_
    filter_upwards [(tendsto_order_atTop hc hc' hN hh hlo).eventually_ge_atTop 1,
      h4.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with n h5 h6 h7
    have h7' : (0 : ℝ) < n := by exact_mod_cast h7
    have h8 : R n ≤ n := by
      rw [pow_one, mul_div_assoc', div_lt_one h7'] at h6
      exact Nat.floor_le_of_le h6.le
    have h9 : (Fintype.piFinset fun _ : Fin (r + 1) => Icc (max (h n) 1) (R n)) ⊆
        Fintype.piFinset fun _ : Fin (r + 1) => Icc (max (h n) 1) n :=
      Fintype.piFinset_subset _ _ fun _ => Icc_subset_Icc le_rfl h8
    rw [mean_choose_treeCountFrom, ← sum_sdiff h9, max_eq_left h5, ← sub_div, add_sub_assoc]
  · filter_upwards [(tendsto_order_atTop hc hc' hN hh hlo).eventually_ge_atTop 1,
      tendsto_log_nat_atTop.eventually_gt_atTop 0] with n h2 h3 k hk
    have h4 := mem_Icc.1 hk
    exact ⟨h2.trans h4.1, (Nat.le_floor_iff (by positivity)).1 h4.2⟩
  · refine IsBigO.of_bound B ?_
    filter_upwards [hB] with n hn
    rw [Real.norm_of_nonneg hn.1, norm_one, mul_one]
    exact hn.2

/-- There is no isolated tree of order at least `h` when the greatest one has fewer than `h`
points. -/
theorem not_le_greatestTree_iff {n h : ℕ} (hh : 1 ≤ h) (G : SimpleGraph (Fin n)) :
    ¬ h ≤ greatestTree G ↔ treeCountFrom h G = 0 := by
  constructor
  · intro h1
    by_contra h2
    exact h1 (le_greatestTree_of_treeCountFrom_ne_zero h2)
  · intro h1 h2
    have h3 : (h : ℝ) ≤ greatestTree G := by exact_mod_cast h2
    obtain ⟨k, hk, hpos⟩ := (le_greatestTree_iff (by exact_mod_cast hh)).1 h3
    rw [mem_filter, mem_Icc] at hk
    rw [treeCountFrom_eq, sum_eq_zero_iff] at h1
    refine hpos.ne' (h1 k (mem_Icc.2 ⟨max_le ?_ hk.1.1, hk.1.2⟩))
    exact_mod_cast hk.2

end Erdos1960
