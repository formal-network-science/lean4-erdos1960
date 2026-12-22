module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic

/-! # The normal approximation of the Poisson distribution

The Poisson distribution with mean value `a`, normalized, tends to the standard normal distribution
when `a` tends to infinity. The proof is by Lévy's continuity theorem: the characteristic function
of the normalized distribution is `exp (a (e^{it/√a} - 1 - it/√a))`, which tends to
`exp (-t² / 2)`. -/

@[expose] public section

open Filter Topology MeasureTheory

namespace ProbabilityTheory

open Complex in
/-- `a (e^{it/√a} - 1 - it/√a)` tends to `-t² / 2`. -/
private theorem tendsto_mul_exp_sub (t : ℝ) :
    Tendsto (fun a : ℝ => (a : ℂ) * (cexp (((√a)⁻¹ * t : ℝ) * I) - 1) -
      (a * ((√a)⁻¹ * t) : ℝ) * I) atTop (𝓝 (-(t : ℂ) ^ 2 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun a : ℝ => (√a)⁻¹ * |t|) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).mul_const |t|
  have h1 : Tendsto (fun a : ℝ => t ^ 2 * ((√a)⁻¹ * |t|)) atTop (𝓝 0) := by
    simpa using h0.const_mul (t ^ 2)
  refine squeeze_zero' (.of_forall fun a => norm_nonneg _) ?_ h1
  filter_upwards [eventually_gt_atTop 0, h0.eventually (gt_mem_nhds one_pos)] with a ha hat
  set θ : ℝ := (√a)⁻¹ * t with hθ
  have hs : √a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  have hθa : a * θ ^ 2 = t ^ 2 := by
    rw [hθ, mul_pow, inv_pow, Real.sq_sqrt ha.le]; field_simp
  have hθt : |θ| = (√a)⁻¹ * |t| := by
    rw [hθ, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg a))]
  have hn : ‖(θ : ℂ) * I‖ = |θ| := by simp
  have h2 := Complex.exp_bound (x := (θ : ℂ) * I) (by rw [hn, hθt]; exact hat.le)
    (n := 3) (by norm_num)
  rw [hn] at h2
  have h3 : (a : ℂ) * (cexp (θ * I) - 1) - (a * θ : ℝ) * I - -(t : ℂ) ^ 2 / 2 =
      a * (cexp (θ * I) - ∑ m ∈ Finset.range 3, (θ * I) ^ m / m.factorial) := by
    have : (t : ℂ) ^ 2 = a * (θ : ℂ) ^ 2 := by exact_mod_cast hθa.symm
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, mul_pow, I_sq, this]
    push_cast
    ring
  rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, ← hθt, ← hθa]
  calc a * _ ≤ a * (|θ| ^ 3 * ((Nat.succ 3 : ℝ) * (Nat.factorial 3 * (3 : ℕ) : ℝ)⁻¹)) := by gcongr
    _ ≤ a * (|θ| ^ 3 * 1) := by gcongr; norm_num [Nat.factorial]
    _ = a * θ ^ 2 * |θ| := by rw [← sq_abs θ]; ring

/-- The distribution of `(X - a) / √a`, where `X` has the Poisson distribution with mean value
`a`. -/
private noncomputable def normalizedPoisson (a : ℝ) : Measure ℝ :=
  ((((poissonMeasure a.toNNReal).map (Nat.cast : ℕ → ℝ)).map (· + -a)).map ((√a)⁻¹ * ·))

private instance (a : ℝ) : IsProbabilityMeasure (normalizedPoisson a) := by
  rw [normalizedPoisson, Measure.isProbabilityMeasure_map_iff (by fun_prop),
    Measure.isProbabilityMeasure_map_iff (by fun_prop),
    Measure.isProbabilityMeasure_map_iff (by fun_prop)]
  infer_instance

open Complex in
private theorem charFun_normalizedPoisson {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    charFun (normalizedPoisson a) t = cexp ((a : ℂ) * (cexp (((√a)⁻¹ * t : ℝ) * I) - 1) -
      (a * ((√a)⁻¹ * t) : ℝ) * I) := by
  rw [normalizedPoisson, charFun_map_mul, charFun_map_add_const, charFun_map_cast_poissonMeasure,
    ← Complex.exp_add]
  congr 1
  have : ((a.toNNReal : ℝ) : ℂ) = a := by rw [Real.coe_toNNReal a ha]
  rw [this, Real.inner_apply]
  push_cast
  ring

/-- The normalized Poisson distributions tend weakly to the standard normal distribution. -/
private theorem tendsto_normalizedPoisson {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {μ : ℕ → ProbabilityMeasure ℝ} (hμ : ∀ n, (μ n : Measure ℝ) = normalizedPoisson (a n))
    {μ₀ : ProbabilityMeasure ℝ} (hμ₀ : (μ₀ : Measure ℝ) = gaussianReal 0 1) :
    Tendsto μ atTop (𝓝 μ₀) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  have h1 := ((Complex.continuous_exp.tendsto _).comp (tendsto_mul_exp_sub t)).comp ha
  have h2 : charFun (gaussianReal 0 1) t = Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    rw [charFun_gaussianReal]; congr 1; simp [neg_div]
  simp only [hμ, hμ₀, h2]
  refine h1.congr' ?_
  filter_upwards [ha.eventually_ge_atTop 0] with n hn
  exact (charFun_normalizedPoisson hn t).symm

open Classical in
private theorem normalizedPoisson_real_Iio {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    (normalizedPoisson a).real (Set.Iio x) = ∑' k : ℕ, if ((k : ℝ) - a) / √a < x then
      a ^ k * Real.exp (-a) / k.factorial else 0 := by
  have h1 : normalizedPoisson a =
      (poissonMeasure a.toNNReal).map (fun k : ℕ => (√a)⁻¹ * ((k : ℝ) + -a)) := by
    rw [normalizedPoisson, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [h1, map_measureReal_apply (by fun_prop) measurableSet_Iio, ← integral_indicator_one
    .of_discrete, integral_poissonMeasure]
  refine tsum_congr fun k => ?_
  rw [Real.coe_toNNReal a ha, smul_eq_mul, Set.indicator_apply]
  have h2 : k ∈ (fun k : ℕ => (√a)⁻¹ * ((k : ℝ) + -a)) ⁻¹' Set.Iio x ↔ ((k : ℝ) - a) / √a < x := by
    rw [Set.mem_preimage, Set.mem_Iio, ← sub_eq_add_neg, mul_comm, ← div_eq_mul_inv]
  simp only [h2]
  split_ifs
  · simp [mul_comm]
  · simp

end ProbabilityTheory

open ProbabilityTheory

/-- The distribution function of the normalized Poisson law tends to the normal distribution
function. -/
theorem Real.tendsto_poisson_cdf_normal (x : ℝ) :
    Tendsto (fun a : ℝ => ∑' k : ℕ, if ((k : ℝ) - a) / √a < x then
      a ^ k * Real.exp (-a) / k.factorial else 0) atTop
      (𝓝 (1 / √(2 * Real.pi) * ∫ u in Set.Iic x, Real.exp (-u ^ 2 / 2))) := by
  have hatom : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hlim : (gaussianReal 0 1).real (Set.Iio x) =
      1 / √(2 * Real.pi) * ∫ u in Set.Iic x, Real.exp (-u ^ 2 / 2) := by
    rw [measureReal_def, measure_congr Iio_ae_eq_Iic, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun u => gaussianPDFReal_nonneg _ _ _),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp [gaussianPDFReal]
  rw [← hlim]
  refine tendsto_of_seq_tendsto fun a ha => ?_
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (tendsto_normalizedPoisson ha (μ := fun n => ⟨normalizedPoisson (a n), inferInstance⟩)
      (fun n => rfl) (μ₀ := ⟨gaussianReal 0 1, inferInstance⟩) rfl) (E := Set.Iio x) (by
      rw [ProbabilityMeasure.coe_mk, frontier_Iio]; exact measure_singleton x)
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) _)).comp h1
  refine h2.congr' ?_
  filter_upwards [ha.eventually_ge_atTop 0] with n hn
  exact normalizedPoisson_real_Iio hn x

/-- `e^{-n} ∑_{k < n} n^k / k!` tends to `1/2`. -/
theorem Real.tendsto_exp_neg_mul_sum_range :
    Tendsto (fun n : ℕ => Real.exp (-n) * ∑ k ∈ Finset.range n, (n : ℝ) ^ k / k.factorial) atTop
      (𝓝 (1 / 2)) := by
  have h1 := (Real.tendsto_poisson_cdf_normal 0).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 : 1 / √(2 * Real.pi) * ∫ u in Set.Iic (0 : ℝ), Real.exp (-u ^ 2 / 2) = 1 / 2 := by
    have h3 : ∫ u in Set.Iic (0 : ℝ), Real.exp (-u ^ 2 / 2) = √(2 * Real.pi) / 2 := by
      have h4 := integral_gaussian_Ioi (1 / 2)
      have h5 := integral_comp_neg_Iic (0 : ℝ) fun u => Real.exp (-(1 / 2) * u ^ 2)
      rw [neg_zero, h4] at h5
      rw [show 2 * Real.pi = Real.pi / (1 / 2) by ring, ← h5]
      refine integral_congr_ae (.of_forall fun u => ?_)
      simp only [neg_sq]
      congr 1; ring
    rw [h3]
    have : √(2 * Real.pi) ≠ 0 := by positivity
    field_simp
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < √n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  rw [Function.comp_apply, tsum_eq_sum (s := Finset.range n), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have : (k : ℝ) < n := Nat.cast_lt.2 (Finset.mem_range.1 hk)
    rw [ite_eq_left (div_neg_of_neg_of_pos (sub_neg.2 this) hn')]
    ring
  · intro k hk
    have : (n : ℝ) ≤ k := Nat.cast_le.2 (by simpa using hk)
    exact ite_eq_right (not_lt.2 (div_nonneg (sub_nonneg.2 this) hn'.le))
