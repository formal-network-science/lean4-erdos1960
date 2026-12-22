module

public import Erdos1960.Section2.MeanExtension
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 2: the analytic function that interpolates the mean number of isolated trees

The exact mean number of isolated trees of order `k` is a product of falling factorials. The number
of its factors depends on the number of edges: the last factors are interpolated by Newton's formula
for the sum of the logarithms. The result is an analytic function in the disc of
`Erdos1960.treeDisc`, and it is `n m_k(2N / n) (1 + O((k-1)/N + 1/n + N/n² + N²/n³))` there. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset Metric
open scoped fwdDiff

variable {k : ℕ} {N : ℕ → ℕ} {l : Filter ℕ}

/-! ### Falling factorials and binomial coefficients of complex numbers -/

/-- The falling factorial of an integer as a product of complex numbers. -/
theorem prod_range_natCast_sub (m q : ℕ) :
    ∏ i ∈ range q, ((m : ℂ) - i) = (m.descFactorial q : ℂ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [prod_range_succ, ih, Nat.descFactorial_succ]
    rcases Nat.lt_or_ge m q with h | h
    · rw [Nat.descFactorial_of_lt h]; simp
    · push_cast [Nat.cast_sub h]; ring

/-- The binomial coefficient `y (y - 1) ⋯ (y - q + 1) / q!` of a complex number. -/
noncomputable def chooseExt (y : ℂ) (q : ℕ) : ℂ :=
  (∏ i ∈ range q, (y - i)) / q.factorial

/-- At the integers, the polynomial is the binomial coefficient. -/
theorem chooseExt_natCast (m q : ℕ) : chooseExt m q = (m.choose q : ℂ) := by
  rw [chooseExt, prod_range_natCast_sub, Nat.descFactorial_eq_factorial_mul_choose]
  have : ((q.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  push_cast
  field_simp

/-! ### The sum of the logarithms -/

/-- The sum of the logarithms `logTerm k n z i` for `i < N - (k-1)(z+1)`, interpolated between the
integers `z ≤ J` by Newton's formula. -/
noncomputable def logSum (k n N J : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ range (N - (k - 1) * (J + 1)), logTerm k n z i +
    ∑ q ∈ range ((k - 1) * J + 1), chooseExt (((k - 1 : ℕ) : ℂ) * (J - z)) (q + 1) *
      Δ_[1]^[q] (logTerm k n z) ((N - (k - 1) * (J + 1) : ℕ) : ℂ)

/-- At the integers `j ≤ J`, the interpolation is the sum of the logarithms. -/
theorem logSum_natCast {k n N J j : ℕ} (hj : j ≤ J) (hN : (k - 1) * (J + 1) ≤ N) :
    logSum k n N J j = ∑ i ∈ range (N - (k - 1) * (j + 1)), logTerm k n j i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 : N - (k - 1) * (j + 1) = N - (k - 1) * (j + d + 1) + (k - 1) * d := by
    have : (k - 1) * (j + d + 1) = (k - 1) * (j + 1) + (k - 1) * d := by ring
    omega
  rw [h1, sum_range_add, logSum]
  congr 1
  have h2 := sum_range_shift_eq_sum_fwdDiff_iter 1 (logTerm k n j)
    ((N - (k - 1) * (j + d + 1) : ℕ) : ℂ) ((k - 1) * d)
  have h3 : ((k - 1 : ℕ) : ℂ) * (((j + d : ℕ) : ℂ) - j) = (((k - 1) * d : ℕ) : ℂ) := by
    push_cast; ring
  rw [h3]
  simp only [chooseExt_natCast]
  refine Eq.trans ?_ (h2.symm.trans (sum_congr rfl fun i _ => by push_cast; simp))
  have h4 : (k - 1) * d ≤ (k - 1) * (j + d) + 1 := by
    have : (k - 1) * (j + d) = (k - 1) * j + (k - 1) * d := by ring
    omega
  symm
  refine (sum_subset (range_mono h4) fun q _ hq => ?_).trans
    (sum_congr rfl fun q _ => by rw [nsmul_eq_mul])
  rw [mem_range, not_lt] at hq
  rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]

/-- The error terms without the number of edges, `1/n + N/n² + N²/n³`. -/
noncomputable def pointError (N : ℕ → ℕ) (n : ℕ) : ℝ :=
  1 / n + N n / (n : ℝ) ^ 2 + (N n : ℝ) ^ 2 / (n : ℝ) ^ 3

/-- The error tends to `0`. -/
theorem TreeRegime.tendsto_pointError (H : TreeRegime k N l) : Tendsto (pointError N) l (𝓝 0) := by
  have h := (H.tendsto_inv.add H.tendsto_div_sq).add H.small
  rw [add_zero, add_zero] at h
  exact h

/-- The error is not negative. -/
theorem pointError_nonneg (N : ℕ → ℕ) (n : ℕ) : 0 ≤ pointError N n := by
  unfold pointError; positivity

/-- The number of edges is small against `n²`. -/
theorem TreeRegime.eventually_edges_lt (H : TreeRegime k N l) (a : ℕ) :
    ∀ᶠ n in l, (N n : ℝ) + a < (n : ℝ) ^ 2 / 64 := by
  have h1 := H.tendsto_div_sq.eventually_lt_const (show (0 : ℝ) < 1 / 128 by norm_num)
  filter_upwards [h1, H.points.eventually_ge_atTop (128 * a + 1)] with n h2 h3
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h4 : (0 : ℝ) < n := by linarith
  rw [div_lt_iff₀ (by positivity)] at h2
  nlinarith

/-- The finite differences of the logarithms with respect to `u`. -/
theorem TreeRegime.isBigO_fwdDiff_logTerm (H : TreeRegime k N l) (J m : ℕ) :
    (fun p : ℕ × ℂ => Δ_[1]^[m] (logTerm k p.1 p.2) ((N p.1 - (k - 1) * (J + 1) : ℕ) : ℂ))
      =O[treeDisc k N l] fun p => 1 / (p.1 : ℝ) * (1 / (p.1 : ℝ) ^ 2) ^ m := by
  obtain ⟨C, hC⟩ := H.isBigO_logTerm.bound
  have hs := H.eventually_slitPlane
  rw [pairDisc, eventually_discFilter] at hC hs
  refine IsBigO.of_bound (C * (64 * (m + 1)) ^ m) ?_
  filter_upwards [hC, hs, H.eventually_disc, H.tendsto_fst.eventually (H.eventually_edges_lt m)]
    with p h1 h2 h3 h4
  have hn := h3.1
  have hρ : 1 / 16 / (1 / (p.1 : ℝ) ^ 2) = (p.1 : ℝ) ^ 2 / 16 := by field_simp
  rw [hρ] at h1 h2
  have hm : (0 : ℝ) < 64 * (m + 1) := by positivity
  have hδ : 0 < (p.1 : ℝ) ^ 2 / (64 * (m + 1)) := by positivity
  have hd : DifferentiableOn ℂ (logTerm k p.1 p.2) (ball 0 ((p.1 : ℝ) ^ 2 / 16)) := fun u hu => by
    obtain ⟨h5, h6⟩ := h2 u hu
    have h7 : DifferentiableAt ℂ (fun u : ℂ => 1 - (k * pointsExt k p.1 p.2 - k * (k + 1) / 2) /
        (pointsExt k p.1 p.2 * (pointsExt k p.1 p.2 - 1) / 2 - u)) u :=
      (differentiableAt_const _).sub ((differentiableAt_const _).div
        ((differentiableAt_const _).sub differentiableAt_id) h5)
    exact (h7.clog h6).differentiableWithinAt
  have h5 := norm_fwdDiff_iter_le m hδ hd h1 ((N p.1 - (k - 1) * (J + 1) : ℕ) : ℂ) (by
    rw [mem_ball_zero_iff, Complex.norm_natCast]
    have h6 : ((N p.1 - (k - 1) * (J + 1) : ℕ) : ℝ) ≤ N p.1 := by exact_mod_cast Nat.sub_le _ _
    have h7 : (m : ℝ) * ((p.1 : ℝ) ^ 2 / (64 * (m + 1))) ≤ (p.1 : ℝ) ^ 2 / 64 := by
      rw [mul_div_assoc', div_le_div_iff₀ hm (by norm_num)]
      nlinarith [sq_nonneg (p.1 : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h8 : (m : ℝ) * ((p.1 : ℝ) ^ 2 / (64 * (m + 1)) + 1) =
        m * ((p.1 : ℝ) ^ 2 / (64 * (m + 1))) + m := by ring
    rw [h8]
    linarith)
  refine h5.trans_eq ?_
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), div_pow, div_pow]
  field_simp
  rw [one_pow, mul_one]

/-- The argument of the binomial coefficients of Newton's formula is `O(N)`. -/
theorem TreeRegime.isBigO_newton (H : TreeRegime k N l) (J : ℕ) :
    (fun p : ℕ × ℂ => ((k - 1 : ℕ) : ℂ) * (J - p.2)) =O[treeDisc k N l]
      fun p => (N p.1 : ℝ) := by
  by_cases hk : k - 1 = 0
  · simp only [hk, Nat.cast_zero, zero_mul]
    exact isBigO_zero _ _
  · refine IsBigO.of_bound 2 ?_
    filter_upwards [H.eventually_disc, H.tendsto_fst.eventually
      ((H.edges hk).eventually_ge_atTop (((k - 1 : ℕ) : ℝ) * J))] with p h1 h2
    have h3 : ‖((k - 1 : ℕ) : ℂ) * (J - p.2)‖ ≤ ((k - 1 : ℕ) : ℝ) * J +
        ((k - 1 : ℕ) : ℝ) * ‖p.2‖ := by
      rw [norm_mul, Complex.norm_natCast, ← mul_add]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (Nat.cast_nonneg _)
      rw [Complex.norm_natCast]
    have h4 : (0 : ℝ) ≤ N p.1 := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg h4]
    linarith [h1.2.2.1]

/-- In the disc, the polynomial of degree `m` is `O(N^m)`. -/
theorem TreeRegime.isBigO_chooseExt (H : TreeRegime k N l) (hk : k - 1 ≠ 0) (J m : ℕ) :
    (fun p : ℕ × ℂ => chooseExt (((k - 1 : ℕ) : ℂ) * (J - p.2)) m) =O[treeDisc k N l]
      fun p => (N p.1 : ℝ) ^ m := by
  have h1 : (fun p : ℕ × ℂ => ∏ i ∈ range m, (((k - 1 : ℕ) : ℂ) * (J - p.2) - i))
      =O[treeDisc k N l] fun p => ∏ i ∈ range m, (N p.1 : ℝ) := by
    refine IsBigO.finsetProd fun i _ => (H.isBigO_newton J).sub ?_
    refine (isBigO_const_const (i : ℂ) (one_ne_zero (α := ℝ)) _).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [H.tendsto_fst.eventually ((H.edges hk).eventually_ge_atTop 1)] with p h
    rw [norm_one, one_mul]
    exact h.trans (le_abs_self _)
  simp only [prod_const, card_range] at h1
  refine (h1.const_mul_left (m.factorial : ℂ)⁻¹).congr_left fun p => ?_
  rw [chooseExt, div_eq_inv_mul]

/-- `N (1/n² + N/n³)` is at most the error. -/
theorem mul_inv_sq_add_le (N : ℕ → ℕ) (n : ℕ) :
    (N n : ℝ) * (1 / (n : ℝ) ^ 2 + N n / (n : ℝ) ^ 3) ≤ pointError N n := by
  have h : 0 ≤ 1 / (n : ℝ) := by positivity
  unfold pointError
  calc (N n : ℝ) * (1 / (n : ℝ) ^ 2 + N n / (n : ℝ) ^ 3)
      = N n / (n : ℝ) ^ 2 + (N n : ℝ) ^ 2 / (n : ℝ) ^ 3 := by ring
    _ ≤ _ := by linarith

/-- The logarithms `logTerm k n z u + 2k / (n - kz)` for the integers `u` up to `N`. -/
theorem TreeRegime.exists_logTerm_add_le (H : TreeRegime k N l) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ p in treeDisc k N l, ∀ i : ℕ, i ≤ N p.1 →
      ‖logTerm k p.1 p.2 i + 2 * k * (pointsExt k p.1 p.2)⁻¹‖ ≤
        C * (1 / (p.1 : ℝ) ^ 2 + N p.1 / (p.1 : ℝ) ^ 3) := by
  obtain ⟨C, hC0, hC⟩ := H.isBigO_logTerm_add.exists_nonneg
  refine ⟨C, hC0, ?_⟩
  have h1 := hC.bound
  rw [pairDisc, eventually_discFilter] at h1
  filter_upwards [h1, H.eventually_disc, H.tendsto_fst.eventually (H.eventually_edges_lt 0)]
    with p h1 h2 h3 i hi
  have hn := h2.1
  have hi' : (i : ℝ) ≤ N p.1 := by exact_mod_cast hi
  refine (h1 i ?_).trans ?_
  · rw [mem_ball_zero_iff, Complex.norm_natCast,
      show 1 / 16 / (1 / (p.1 : ℝ) ^ 2) = (p.1 : ℝ) ^ 2 / 16 by field_simp]
    rw [Nat.cast_zero, add_zero] at h3
    linarith [sq_nonneg (p.1 : ℝ)]
  · simp only [Complex.norm_natCast]
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr

/-- The interpolated sum of the logarithms is `-2kN/n`, taken at the remaining points and edges, up
to a small error. -/
theorem TreeRegime.isBigO_logSum_add (H : TreeRegime k N l) (J : ℕ) :
    (fun p : ℕ × ℂ => logSum k p.1 (N p.1) J p.2 +
      2 * k * edgesExt k (N p.1) p.2 * (pointsExt k p.1 p.2)⁻¹) =O[treeDisc k N l]
        fun p => pointError N p.1 := by
  obtain ⟨C, hC0, hC⟩ := H.exists_logTerm_add_le
  -- the sum of a fixed number of terms
  have h1 : (fun p : ℕ × ℂ => ∑ i ∈ range (N p.1 - (k - 1) * (J + 1)),
      (logTerm k p.1 p.2 i + 2 * k * (pointsExt k p.1 p.2)⁻¹)) =O[treeDisc k N l]
        fun p => pointError N p.1 := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hC] with p hp
    rw [Real.norm_of_nonneg (pointError_nonneg _ _)]
    have h2 : ((N p.1 - (k - 1) * (J + 1) : ℕ) : ℝ) ≤ N p.1 := by exact_mod_cast Nat.sub_le _ _
    calc _ ≤ ∑ i ∈ range (N p.1 - (k - 1) * (J + 1)),
          C * (1 / (p.1 : ℝ) ^ 2 + N p.1 / (p.1 : ℝ) ^ 3) :=
          norm_sum_le_of_le _ fun i hi => hp i (by rw [mem_range] at hi; omega)
      _ = (N p.1 - (k - 1) * (J + 1) : ℕ) *
          (C * (1 / (p.1 : ℝ) ^ 2 + N p.1 / (p.1 : ℝ) ^ 3)) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ N p.1 * (C * (1 / (p.1 : ℝ) ^ 2 + N p.1 / (p.1 : ℝ) ^ 3)) := by gcongr
      _ = C * (N p.1 * (1 / (p.1 : ℝ) ^ 2 + N p.1 / (p.1 : ℝ) ^ 3)) := by ring
      _ ≤ C * pointError N p.1 := by gcongr; exact mul_inv_sq_add_le N p.1
  -- the first term of Newton's formula
  have h2 : (fun p : ℕ × ℂ => ((k - 1 : ℕ) : ℂ) * (J - p.2) *
      (logTerm k p.1 p.2 ((N p.1 - (k - 1) * (J + 1) : ℕ) : ℂ) +
        2 * k * (pointsExt k p.1 p.2)⁻¹)) =O[treeDisc k N l] fun p => pointError N p.1 := by
    have h3 : (fun p : ℕ × ℂ => logTerm k p.1 p.2 ((N p.1 - (k - 1) * (J + 1) : ℕ) : ℂ) +
        2 * k * (pointsExt k p.1 p.2)⁻¹) =O[treeDisc k N l]
          fun p => 1 / (p.1 : ℝ) ^ 2 + N p.1 / (p.1 : ℝ) ^ 3 := by
      refine IsBigO.of_bound C ?_
      filter_upwards [hC] with p hp
      rw [Real.norm_of_nonneg (by positivity)]
      exact hp _ (Nat.sub_le _ _)
    refine ((H.isBigO_newton J).mul h3).trans (IsBigO.of_bound 1 (Eventually.of_forall
      fun p => ?_))
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (pointError_nonneg _ _)]
    exact mul_inv_sq_add_le N p.1
  -- the other terms of Newton's formula
  have h3 : (fun p : ℕ × ℂ => ∑ q ∈ range ((k - 1) * J),
      chooseExt (((k - 1 : ℕ) : ℂ) * (J - p.2)) (q + 1 + 1) *
        Δ_[1]^[q + 1] (logTerm k p.1 p.2) ((N p.1 - (k - 1) * (J + 1) : ℕ) : ℂ))
          =O[treeDisc k N l] fun p => pointError N p.1 := by
    refine IsBigO.fun_sum fun q hq => ?_
    have hk : k - 1 ≠ 0 := fun h => by rw [h, zero_mul] at hq; simp at hq
    refine ((H.isBigO_chooseExt hk J _).mul (H.isBigO_fwdDiff_logTerm J _)).trans
      (IsBigO.of_bound 1 ?_)
    filter_upwards [H.eventually_disc, H.tendsto_fst.eventually
      (H.tendsto_div_sq.eventually_le_const one_pos)] with p h4 h5
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (pointError_nonneg _ _)]
    have hn := h4.1
    calc (N p.1 : ℝ) ^ (q + 1 + 1) * (1 / (p.1 : ℝ) * (1 / (p.1 : ℝ) ^ 2) ^ (q + 1))
        = (N p.1 : ℝ) ^ 2 / (p.1 : ℝ) ^ 3 * (N p.1 / (p.1 : ℝ) ^ 2) ^ q := by
          rw [div_pow, div_pow, one_pow, pow_succ, pow_succ, pow_succ _ q]
          field_simp
      _ ≤ (N p.1 : ℝ) ^ 2 / (p.1 : ℝ) ^ 3 * 1 := by
          gcongr
          exact pow_le_one₀ (by positivity) h5
      _ ≤ pointError N p.1 := by
          have h6 : 0 ≤ 1 / (p.1 : ℝ) := by positivity
          have h7 : 0 ≤ (N p.1 : ℝ) / (p.1 : ℝ) ^ 2 := by positivity
          unfold pointError
          linarith
  -- the remaining edges
  have h4 : (fun p : ℕ × ℂ => 2 * k * ((k - 1 : ℕ) : ℂ) * (pointsExt k p.1 p.2)⁻¹)
      =O[treeDisc k N l] fun p => pointError N p.1 := by
    refine (H.isBigO_inv_points.const_mul_left _).trans (IsBigO.of_bound 1 (Eventually.of_forall
      fun p => ?_))
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (pointError_nonneg _ _)]
    have h7 : 0 ≤ (N p.1 : ℝ) / (p.1 : ℝ) ^ 2 := by positivity
    have h8 : 0 ≤ (N p.1 : ℝ) ^ 2 / (p.1 : ℝ) ^ 3 := by positivity
    unfold pointError
    linarith
  have hN : ∀ᶠ p in treeDisc k N l, (k - 1) * (J + 1) ≤ N p.1 := by
    by_cases hk : k - 1 = 0
    · exact Eventually.of_forall fun p => by rw [hk, zero_mul]; exact Nat.zero_le _
    · filter_upwards [H.tendsto_fst.eventually ((H.edges hk).eventually_ge_atTop
        (((k - 1) * (J + 1) : ℕ) : ℝ))] with p hp
      exact_mod_cast hp
  refine (((h1.add h2).add h3).add h4).congr' ?_ EventuallyEq.rfl
  filter_upwards [hN] with p hp
  rw [logSum, sum_range_succ' _ ((k - 1) * J), sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    edgesExt, Nat.cast_sub hp]
  have h5 : chooseExt (((k - 1 : ℕ) : ℂ) * (J - p.2)) (0 + 1) =
      ((k - 1 : ℕ) : ℂ) * (J - p.2) := by simp [chooseExt]
  rw [h5]
  simp only [Function.iterate_zero, id]
  push_cast
  ring

/-- The interpolated sum of the logarithms is analytic in the disc. -/
theorem TreeRegime.differentiableOn_logSum (H : TreeRegime k N l) (J : ℕ) : ∀ᶠ n in l,
    DifferentiableOn ℂ (logSum k n (N n) J) (ball 0 (1 / (8 * k) / treeScale k N n)) := by
  have hs := H.eventually_slitPlane
  rw [pairDisc, eventually_discFilter, treeDisc, eventually_discFilter] at hs
  filter_upwards [hs, H.eventually_pos, H.eventually_edges_lt ((k - 1) * J + 1)]
    with n h1 hn h2 z hz
  have h3 : ∀ u : ℕ, (u : ℝ) ≤ N n + ((k - 1) * J + 1 : ℕ) →
      DifferentiableAt ℂ (fun z => logTerm k n z u) z := by
    intro u hu
    obtain ⟨h4, h5⟩ := h1 z hz u (by
      rw [mem_ball_zero_iff, Complex.norm_natCast,
        show 1 / 16 / (1 / (n : ℝ) ^ 2) = (n : ℝ) ^ 2 / 16 by field_simp]
      linarith [sq_nonneg (n : ℝ)])
    have h6 : DifferentiableAt ℂ (pointsExt k n) z :=
      (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
    have h7 : DifferentiableAt ℂ (fun z => 1 - (k * pointsExt k n z - k * (k + 1) / 2) /
        (pointsExt k n z * (pointsExt k n z - 1) / 2 - u)) z :=
      (differentiableAt_const _).sub (((h6.const_mul _).sub_const _).div
        (((h6.mul (h6.sub_const _)).div_const _).sub_const _) h4)
    exact h7.clog h5
  have h4 : ((N n - (k - 1) * (J + 1) : ℕ) : ℝ) ≤ N n := by exact_mod_cast Nat.sub_le _ _
  refine DifferentiableAt.differentiableWithinAt ?_
  refine DifferentiableAt.add (DifferentiableAt.fun_sum fun i hi => h3 i ?_)
    (DifferentiableAt.fun_sum fun q hq => DifferentiableAt.mul ?_ ?_)
  · have h5 : (i : ℝ) ≤ (N n - (k - 1) * (J + 1) : ℕ) := by
      exact_mod_cast (mem_range.1 hi).le
    have h6 : (0 : ℝ) ≤ ((k - 1) * J + 1 : ℕ) := Nat.cast_nonneg _
    linarith
  · unfold chooseExt
    fun_prop
  · simp only [fwdDiff_iter_eq_sum_shift]
    refine DifferentiableAt.fun_sum fun a ha => ?_
    have h5 : ((N n - (k - 1) * (J + 1) : ℕ) : ℂ) + a • 1 =
        ((N n - (k - 1) * (J + 1) + a : ℕ) : ℂ) := by push_cast; simp
    rw [h5]
    refine (h3 _ ?_).const_smul _
    have h6 : (a : ℝ) ≤ ((k - 1) * J + 1 : ℕ) := by
      rw [mem_range] at ha hq
      exact_mod_cast (by omega : a ≤ (k - 1) * J + 1)
    push_cast at h4 h6 ⊢
    linarith

end Erdos1960
