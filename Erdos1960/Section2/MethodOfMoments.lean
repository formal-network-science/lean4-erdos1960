module

public import Erdos1960.Model.Prob
public import Erdos1960.Section2.MomentRecursion
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Section 2: a distribution whose moments tend to those of the normal distribution

When the moments of a sequence of random variables tend to the moments of the normal distribution,
the distribution functions tend to the normal distribution function. The characteristic functions
converge, because the remainder of their Taylor polynomials is bounded by an even moment, and
P. Lévy's continuity theorem gives the convergence of the laws. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset MeasureTheory ProbabilityTheory
open Complex (I)

/-- The remainder of the Taylor polynomial of `e^{iy}`, for `y ≥ 0` and a sign `s`. -/
theorem norm_exp_sub_sum_le_aux {s : ℝ} (hs : |s| = 1) (n : ℕ) : ∀ y : ℝ, 0 ≤ y →
    ‖Complex.exp ((s * y : ℝ) * I) - ∑ k ∈ range n, (((s * y : ℝ) : ℂ) * I) ^ k / k.factorial‖ ≤
      y ^ n / n.factorial := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => ((s * y : ℝ) : ℂ) * I) (s * I) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => ((s * y : ℝ) : ℂ)) s y := by
      have := ((hasDerivAt_id y).const_mul s).ofReal_comp
      simpa using this
    exact h1.mul_const I
  induction n with
  | zero =>
    intro y _
    rw [range_zero, sum_empty, sub_zero, Complex.norm_exp_ofReal_mul_I]
    simp
  | succ n ih =>
    intro y hy
    set f : ℝ → ℂ := fun y => Complex.exp ((s * y : ℝ) * I) -
      ∑ k ∈ range (n + 1), (((s * y : ℝ) : ℂ) * I) ^ k / k.factorial with hf
    have h1 : ∀ y, HasDerivAt f ((s * I) * (Complex.exp ((s * y : ℝ) * I) -
        ∑ k ∈ range n, (((s * y : ℝ) : ℂ) * I) ^ k / k.factorial)) y := by
      intro y
      have h2 : HasDerivAt (fun y : ℝ => ∑ k ∈ range (n + 1),
          (((s * y : ℝ) : ℂ) * I) ^ k / k.factorial)
          (∑ k ∈ range (n + 1), (k * (((s * y : ℝ) : ℂ) * I) ^ (k - 1) * (s * I)) /
            k.factorial) y :=
        HasDerivAt.fun_sum fun k _ => ((hd y).pow k).div_const _
      refine ((hd y).cexp.sub h2).congr_deriv ?_
      rw [sum_range_succ', mul_sub, mul_sum]
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
      rw [mul_comm (Complex.exp _)]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.factorial_succ]
      push_cast
      have h3 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have h4 : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      field_simp
    have h5 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y ^ (n + 1) / (n + 1).factorial)
        (y ^ n / n.factorial) y := fun y => by
      refine ((hasDerivAt_pow (n + 1) y).div_const _).congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have h6 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := f) (a := 0) (b := y)
      (fun x _ => (h1 x).continuousAt.continuousWithinAt)
      (fun x _ => (h1 x).hasDerivWithinAt) (B := fun y => y ^ (n + 1) / (n + 1).factorial)
      (B' := fun y => y ^ n / n.factorial) ?_ h5 (fun x hx => ?_)
      (Set.right_mem_Icc.2 hy)
    · exact h6
    · simp only [hf]
      rw [sum_range_succ']
      simp
    · rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hs,
        one_mul]
      exact ih x hx.1

/-- The remainder of the Taylor polynomial of `e^{iy}` is at most `|y|^n / n!`. -/
theorem norm_exp_mul_I_sub_sum_le (n : ℕ) (y : ℝ) :
    ‖Complex.exp (y * I) - ∑ k ∈ range n, ((y : ℂ) * I) ^ k / k.factorial‖ ≤
      |y| ^ n / n.factorial := by
  rcases le_total 0 y with h | h
  · have := norm_exp_sub_sum_le_aux (s := 1) (by simp) n y h
    simpa [abs_of_nonneg h] using this
  · have := norm_exp_sub_sum_le_aux (s := -1) (by simp) n (-y) (by linarith)
    simpa [abs_of_nonpos h] using this

/-- The characteristic function differs from its Taylor polynomial of an even order `2q` by at most
`t^{2q} / (2q)!` times the moment of the order `2q`. -/
theorem norm_charFun_sub_sum_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ r : ℕ, Integrable (fun x : ℝ => x ^ r) ν) (q : ℕ) (t : ℝ) :
    ‖charFun ν t - ∑ k ∈ range (2 * q), ((t : ℂ) * I) ^ k / k.factorial * (∫ x, x ^ k ∂ν : ℝ)‖ ≤
      t ^ (2 * q) / (2 * q).factorial * ∫ x, x ^ (2 * q) ∂ν := by
  have h1 : Integrable (fun x : ℝ => Complex.exp ((t * x : ℝ) * I)) ν := by
    refine Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have h2 : ∀ k ∈ range (2 * q), Integrable
      (fun x : ℝ => (((t * x : ℝ) : ℂ) * I) ^ k / k.factorial) ν := fun k _ => by
    refine (((hν k).ofReal (𝕜 := ℂ)).const_mul (((t : ℂ) * I) ^ k / k.factorial)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [RCLike.ofReal_pow]
    push_cast
    simp only [Complex.coe_algebraMap]
    ring
  have h3 : charFun ν t - ∑ k ∈ range (2 * q), ((t : ℂ) * I) ^ k / k.factorial *
      (∫ x, x ^ k ∂ν : ℝ) = ∫ x : ℝ, (Complex.exp ((t * x : ℝ) * I) -
        ∑ k ∈ range (2 * q), (((t * x : ℝ) : ℂ) * I) ^ k / k.factorial) ∂ν := by
    rw [integral_sub h1 (integrable_finsetSum _ h2), integral_finsetSum _ h2, charFun_apply_real]
    congr 1
    · simp
    · refine sum_congr rfl fun k _ => ?_
      rw [← integral_complex_ofReal, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      push_cast
      ring
  rw [h3, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hν (2 * q)).const_mul _) (Eventually.of_forall fun x => ?_)
  refine (norm_exp_mul_I_sub_sum_le (2 * q) (t * x)).trans_eq ?_
  rw [pow_mul, sq_abs, ← pow_mul, mul_pow]
  ring

/-- The moments of the standard normal law. -/
theorem integral_pow_gaussianReal (r : ℕ) : ∫ x, x ^ r ∂gaussianReal 0 1 = normalMoment r := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, normalMoment, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [gaussianPDFReal, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one]
  ring

/-- The normal distribution has moments of every order. -/
theorem integrable_pow_gaussianReal (r : ℕ) :
    Integrable (fun x : ℝ => x ^ r) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (r : NNReal)).integrable_norm_pow'
    refine h.mono (by fun_prop) (Eventually.of_forall fun x => ?_)
    simp

/-- The terms `t^{2q} m_{2q} / (2q)!` of the normal distribution are `(t² / 2)^q / q!`. -/
theorem normalMoment_two_mul (t : ℝ) (q : ℕ) :
    t ^ (2 * q) / (2 * q).factorial * normalMoment (2 * q) = (t ^ 2 / 2) ^ q / q.factorial := by
  induction q with
  | zero => simp [normalMoment_zero]
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 2 by ring, normalMoment_add_two, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ, pow_succ (t ^ 2 / 2), ← mul_div_mul_left _ _
        (show (q + 1 : ℝ) ≠ 0 by positivity)]
    have h : normalMoment (2 * q) = (t ^ 2 / 2) ^ q / q.factorial *
        ((2 * q).factorial / t ^ (2 * q)) ∨ t = 0 := by
      rcases eq_or_ne t 0 with ht | ht
      · exact Or.inr ht
      · left
        rw [← ih]
        have : t ^ (2 * q) ≠ 0 := pow_ne_zero _ ht
        field_simp
    rcases h with h | h
    · rcases eq_or_ne t 0 with ht | ht
      · subst ht; simp
      · rw [h]
        have : t ^ (2 * q) ≠ 0 := pow_ne_zero _ ht
        push_cast
        rw [pow_add]
        field_simp
        ring
    · subst h; simp

/-- The standard normal law. -/
noncomputable def normalLaw : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩

/-- The measure of the normal distribution. -/
theorem coe_normalLaw : (normalLaw : Measure ℝ) = gaussianReal 0 1 := rfl

/-- **The method of moments**: when all moments of the laws `ν_n` tend to the moments of the normal
distribution, the laws tend to the normal law. -/
theorem tendsto_gaussianReal_of_moments {ν : ℕ → ProbabilityMeasure ℝ}
    (hν : ∀ (n r : ℕ), Integrable (fun x : ℝ => x ^ r) (ν n : Measure ℝ))
    (h : ∀ r : ℕ, Tendsto (fun n => ∫ x, x ^ r ∂(ν n : Measure ℝ)) atTop (𝓝 (normalMoment r))) :
    Tendsto ν atTop (𝓝 normalLaw) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  rw [coe_normalLaw, Metric.tendsto_atTop]
  intro ε hε
  have h1 : Tendsto (fun q : ℕ => t ^ (2 * q) / (2 * q).factorial * normalMoment (2 * q)) atTop
      (𝓝 0) := by
    simp only [normalMoment_two_mul]
    exact FloorSemiring.tendsto_pow_div_factorial_atTop _
  obtain ⟨q, hq⟩ := (h1.eventually_lt_const (show 0 < ε / 4 by linarith)).exists
  have h2 : Tendsto (fun n => ∑ k ∈ range (2 * q), ((t : ℂ) * I) ^ k / k.factorial *
      (∫ x, x ^ k ∂(ν n : Measure ℝ) : ℝ)) atTop
      (𝓝 (∑ k ∈ range (2 * q), ((t : ℂ) * I) ^ k / k.factorial * (normalMoment k : ℝ))) :=
    tendsto_finsetSum _ fun k _ =>
      ((Complex.continuous_ofReal.tendsto _).comp (h k)).const_mul _
  have h3 := (h (2 * q)).const_mul (t ^ (2 * q) / (2 * q).factorial)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 h2 (ε / 4) (by linarith)).and (h3.eventually_lt_const hq))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h4, h5⟩ := hn₀ n hn
  have h6 := norm_charFun_sub_sum_le (ν n : Measure ℝ) (hν n) q t
  have h7 := norm_charFun_sub_sum_le (gaussianReal 0 1) integrable_pow_gaussianReal q t
  simp only [integral_pow_gaussianReal] at h7
  rw [dist_eq_norm] at h4 ⊢
  set P := ∑ k ∈ range (2 * q), ((t : ℂ) * I) ^ k / k.factorial *
    (∫ x, x ^ k ∂(ν n : Measure ℝ) : ℝ)
  set Q := ∑ k ∈ range (2 * q), ((t : ℂ) * I) ^ k / k.factorial * (normalMoment k : ℝ)
  calc ‖charFun (ν n : Measure ℝ) t - charFun (gaussianReal 0 1) t‖
      = ‖(charFun (ν n : Measure ℝ) t - P) + (P - Q) - (charFun (gaussianReal 0 1) t - Q)‖ := by
        congr 1; ring
    _ ≤ ‖charFun (ν n : Measure ℝ) t - P‖ + ‖P - Q‖ + ‖charFun (gaussianReal 0 1) t - Q‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < ε := by linarith

/-- The normal distribution function is that of the standard normal law. -/
theorem gaussianReal_Iio (x : ℝ) : (gaussianReal 0 1).real (Set.Iio x) = Phi x := by
  have h1 : (gaussianReal 0 1).real (Set.Iio x) = (gaussianReal 0 1).real (Set.Iic x) := by
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    exact measureReal_congr Iio_ae_eq_Iic
  rw [h1, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Iic fun x _ => gaussianPDFReal_nonneg _ _ _), Phi,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, one_div]

/-- The law of a real function on a finite set, all of whose elements have the same probability. -/
theorem exists_law_of_finset {α : Type*} (s : Finset α) (hs : s.Nonempty) (X : α → ℝ) :
    ∃ ν : ProbabilityMeasure ℝ, (∀ r : ℕ, Integrable (fun x : ℝ => x ^ r) (ν : Measure ℝ)) ∧
      (∀ r : ℕ, ∫ x, x ^ r ∂(ν : Measure ℝ) = (∑ a ∈ s, X a ^ r) / #s) ∧
      ∀ x : ℝ, (ν : Measure ℝ).real (Set.Iio x) = (∑ a ∈ s, if X a < x then 1 else 0) / #s := by
  have hc : (#s : ENNReal) ≠ 0 := by simpa using hs.ne_empty
  have hc' : (#s : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  set ν : Measure ℝ := (#s : ENNReal)⁻¹ • ∑ a ∈ s, Measure.dirac (X a) with hν
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp [hν, ENNReal.inv_mul_cancel hc hc']⟩
  have hint : ∀ f : ℝ → ℝ, ∀ a ∈ s, Integrable f (Measure.dirac (X a)) := fun f a _ =>
    integrable_dirac (by simp)
  refine ⟨⟨ν, hprob⟩, fun r => ?_, fun r => ?_, fun x => ?_⟩
  · exact (integrable_finsetSum_measure.2 (hint _)).smul_measure (ENNReal.inv_ne_top.2 hc)
  · rw [ProbabilityMeasure.coe_mk, hν, integral_smul_measure, integral_finsetSum_measure (hint _)]
    simp only [integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [inv_mul_eq_div]
  · rw [ProbabilityMeasure.coe_mk, hν, measureReal_def, smul_apply, sum_apply]
    simp only [Measure.dirac_apply' _ measurableSet_Iio, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [inv_mul_eq_div, ENNReal.toReal_sum fun a _ => by
      simp only [Set.indicator]; split_ifs <;> simp]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    simp only [Set.indicator, Set.mem_Iio, Pi.one_apply]
    split_ifs <;> simp

/-- When the moments of a function of the random graph tend to the moments of the normal
distribution, its distribution function tends to the normal distribution function. -/
theorem tendsto_prob_of_moments {N : ℕ → ℕ} (hN : ∀ᶠ n in atTop, N n ≤ n.choose 2)
    {X : ∀ n, SimpleGraph (Fin n) → ℝ}
    (h : ∀ r : ℕ, Tendsto (fun n => mean n (N n) fun G => X n G ^ r) atTop
      (𝓝 (normalMoment r))) (x : ℝ) :
    Tendsto (fun n => prob n (N n) fun G => X n G < x) atTop (𝓝 (Phi x)) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hN
  have h1 : ∀ n, ∃ ν : ProbabilityMeasure ℝ,
      (∀ r : ℕ, Integrable (fun x : ℝ => x ^ r) (ν : Measure ℝ)) ∧
      (n₀ ≤ n → (∀ r : ℕ, ∫ x, x ^ r ∂(ν : Measure ℝ) = mean n (N n) fun G => X n G ^ r) ∧
        (ν : Measure ℝ).real (Set.Iio x) = prob n (N n) fun G => X n G < x) := by
    intro n
    rcases le_or_gt n₀ n with hn | hn
    · obtain ⟨ν, h1, h2, h3⟩ := exists_law_of_finset (graphs n (N n))
        (card_pos.1 (card_graphs_pos (hn₀ n hn))) (X n)
      refine ⟨ν, h1, fun _ => ⟨h2, ?_⟩⟩
      rw [h3, prob_eq_mean, mean]
    · exact ⟨normalLaw, integrable_pow_gaussianReal,
        fun h => absurd h (not_le.2 hn)⟩
  choose ν hν1 hν2 using h1
  have h2 := tendsto_gaussianReal_of_moments hν1 fun r => (h r).congr' (by
    filter_upwards [eventually_ge_atTop n₀] with n hn using ((hν2 n hn).1 r).symm)
  have h3 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h2
    (E := Set.Iio x) (by
      have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
      rw [frontier_Iio, coe_normalLaw]
      exact measure_singleton x)
  have h4 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h3
  have h5 : (normalLaw : Measure ℝ).real (Set.Iio x) = Phi x := gaussianReal_Iio x
  rw [measureReal_def] at h5
  rw [h5] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact (hν2 n hn).2

/-- The normal distribution function is Lipschitz continuous. -/
theorem abs_Phi_sub_le (a b : ℝ) : |Phi b - Phi a| ≤ 1 / √(2 * Real.pi) * |b - a| := by
  have hint : Integrable fun u : ℝ => Real.exp (-u ^ 2 / 2) := by
    simpa using integrable_pow_mul_exp_neg_sq_div_two 0
  have h1 : Phi b - Phi a = 1 / √(2 * Real.pi) * ∫ u in a..b, Real.exp (-u ^ 2 / 2) := by
    rw [Phi, Phi, ← mul_sub, intervalIntegral.integral_Iic_sub_Iic hint.integrableOn
      hint.integrableOn]
  rw [h1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √(2 * Real.pi))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
    (f := fun u : ℝ => Real.exp (-u ^ 2 / 2)) fun u _ => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      linarith [sq_nonneg u]
  simpa using h2

/-- The normal distribution function is continuous. -/
theorem continuous_Phi : Continuous Phi := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Continuous fun b : ℝ => 1 / √(2 * Real.pi) * |b - a| := by fun_prop
  have h2 := h1.tendsto a
  rw [sub_self, abs_zero, mul_zero] at h2
  exact squeeze_zero (fun _ => dist_nonneg) (fun b => (Real.dist_eq _ _).trans_le
    (abs_Phi_sub_le a b)) h2

/-- When distribution functions tend to the normal distribution function, they do so along
convergent arguments. -/
theorem tendsto_prob_of_tendsto_arg {N : ℕ → ℕ} {X : ∀ n, SimpleGraph (Fin n) → ℝ}
    (h : ∀ x : ℝ, Tendsto (fun n => prob n (N n) fun G => X n G < x) atTop (𝓝 (Phi x)))
    {u : ℕ → ℝ} {x : ℝ} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => prob n (N n) fun G => X n G < u n) atTop (𝓝 (Phi x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 continuous_Phi.continuousAt (ε / 2)
    (by linarith)
  have h1 := hδ' (show dist (x - δ / 2) x < δ by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith)
  have h2 := hδ' (show dist (x + δ / 2) x < δ by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  rw [Real.dist_eq, abs_lt] at h1 h2
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (((Metric.tendsto_nhds.1 (h (x - δ / 2)) (ε / 2) (by linarith)).and
      (Metric.tendsto_nhds.1 (h (x + δ / 2)) (ε / 2) (by linarith))).and
        (Metric.tendsto_nhds.1 hu (δ / 2) (by linarith)))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨⟨h3, h4⟩, h5⟩ := hn₀ n hn
  rw [Real.dist_eq, abs_lt] at h3 h4 h5 ⊢
  have h6 : prob n (N n) (fun G => X n G < x - δ / 2) ≤ prob n (N n) fun G => X n G < u n :=
    prob_mono fun G _ hG => hG.trans (by linarith)
  have h7 : prob n (N n) (fun G => X n G < u n) ≤ prob n (N n) fun G => X n G < x + δ / 2 :=
    prob_mono fun G _ hG => hG.trans (by linarith)
  constructor <;> linarith

end Erdos1960
