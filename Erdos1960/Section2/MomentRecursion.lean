module

public import Erdos1960.Section2.Differences
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Section 2: a recursion for central moments, and the moments of the normal distribution

The central moments of the Poisson law, and those of the number of isolated trees, satisfy a
recursion in which the mean value `μ_j` is the only datum. When the finite differences of the mean
values decrease fast enough, the normalized central moments tend to the moments of the normal
distribution. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset MeasureTheory
open scoped fwdDiff

/-! ### The moments of the normal distribution -/

/-- The `r`-th moment of the normal distribution, the right-hand side of (2.30). -/
noncomputable def normalMoment (r : ℕ) : ℝ :=
  1 / √(2 * Real.pi) * ∫ x : ℝ, x ^ r * Real.exp (-x ^ 2 / 2)

/-- The integrals of (2.30) converge. -/
theorem integrable_pow_mul_exp_neg_sq_div_two (r : ℕ) :
    Integrable fun x : ℝ => x ^ r * Real.exp (-x ^ 2 / 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := r)
    (by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.rpow_natCast]
  congr 2
  ring

/-- The integral of the normal density is `1`. -/
theorem normalMoment_zero : normalMoment 0 = 1 := by
  have h := integral_gaussian (1 / 2)
  have h1 : ∫ x : ℝ, x ^ 0 * Real.exp (-x ^ 2 / 2) = √(2 * Real.pi) := by
    rw [show 2 * Real.pi = Real.pi / (1 / 2) by ring, ← h]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [pow_zero, one_mul]
    congr 1
    ring
  rw [normalMoment, h1, one_div, inv_mul_cancel₀]
  positivity

/-- The derivative of `e^{-x²/2}`. -/
theorem hasDerivAt_exp_neg_sq_div_two (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
  have h := (((hasDerivAt_pow 2 x).fun_neg).div_const 2).exp
  convert! h using 1
  push_cast
  ring

/-- The normal distribution has the mean value `0`. -/
theorem normalMoment_one : normalMoment 1 = 0 := by
  have h : ∫ x : ℝ, -x * Real.exp (-x ^ 2 / 2) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable hasDerivAt_exp_neg_sq_div_two ?_ ?_
    · simpa using (integrable_pow_mul_exp_neg_sq_div_two 1).neg
    · simpa using integrable_pow_mul_exp_neg_sq_div_two 0
  have h1 : ∫ x : ℝ, x ^ 1 * Real.exp (-x ^ 2 / 2) = 0 := by
    rw [← neg_eq_zero, ← integral_neg, ← h]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp)
  rw [normalMoment, h1, mul_zero]

/-- The recursion of the moments of the normal distribution, by partial integration. -/
theorem normalMoment_add_two (r : ℕ) : normalMoment (r + 2) = (r + 1) * normalMoment r := by
  have h : ∫ x : ℝ, ((r + 1 : ℝ) * (x ^ r * Real.exp (-x ^ 2 / 2)) -
      x ^ (r + 2) * Real.exp (-x ^ 2 / 2)) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable
      (f := fun x => x ^ (r + 1) * Real.exp (-x ^ 2 / 2)) (fun x => ?_) ?_ ?_
    · convert! (hasDerivAt_pow (r + 1) x).mul (hasDerivAt_exp_neg_sq_div_two x) using 1
      push_cast
      ring
    · exact ((integrable_pow_mul_exp_neg_sq_div_two r).const_mul _).sub
        (integrable_pow_mul_exp_neg_sq_div_two (r + 2))
    · exact integrable_pow_mul_exp_neg_sq_div_two (r + 1)
  rw [integral_sub ((integrable_pow_mul_exp_neg_sq_div_two r).const_mul _)
    (integrable_pow_mul_exp_neg_sq_div_two (r + 2)), integral_const_mul, sub_eq_zero] at h
  rw [normalMoment, normalMoment, ← h]
  ring

/-! ### The recursion -/

variable {ι : Type*} {l : Filter ι} {η v : ι → ℝ} {μ : ι → ℕ → ℝ} {c : ι → ℕ → ℕ → ℝ}

/-- The recursion of the central moments, in terms of the finite differences: `c_{r+1}` is
`μ Δc_r` and a combination of the moments of lower order. -/
theorem centralMoment_step {μ θ : ℝ} {c c' : ℕ → ℝ} (r : ℕ) :
    μ * (∑ i ∈ range (r + 1), (r.choose i : ℝ) * θ ^ (r - i) * c' i - c r) =
      μ * (c' r - c r) + ∑ i ∈ range r, (r.choose i : ℝ) * (μ * θ * θ ^ (r - 1 - i) * c' i) := by
  rw [sum_range_succ, Nat.choose_self, Nat.sub_self, mul_sub, mul_sub, mul_add, mul_sum]
  have : ∀ i ∈ range r, μ * ((r.choose i : ℝ) * θ ^ (r - i) * c' i) =
      (r.choose i : ℝ) * (μ * θ * θ ^ (r - 1 - i) * c' i) := fun i hi => by
    rw [mem_range] at hi
    rw [show r - i = r - 1 - i + 1 by omega, pow_succ]
    ring
  rw [sum_congr rfl this]
  push_cast
  ring

/-- The central moments of the order `r` are `O(v^{r/2})`, with small finite differences. -/
theorem diffOrder_centralMoment (hη0 : ∀ᶠ i in l, 0 < η i) (hv : Tendsto v l atTop)
    (hμ : DiffOrder l η (fun i => 1 / η i) μ)
    (hV : DiffOrder l η v fun i j => μ i j * (1 + μ i (j + 1) - μ i j))
    (h0 : ∀ j, ∀ᶠ i in l, c i 0 j = 1)
    (hc : ∀ r j, ∀ᶠ i in l, c i (r + 1) j = μ i j * (∑ a ∈ range (r + 1),
      (r.choose a : ℝ) * (1 + μ i (j + 1) - μ i j) ^ (r - a) * c i a (j + 1) - c i r j)) (r : ℕ) :
    DiffOrder l η (fun i => √(v i) ^ r) fun i => c i r := by
  have hθ : DiffOrder l η (fun _ => 1) fun i j => 1 + μ i (j + 1) - μ i j := by
    have h1 : DiffOrder l η (fun _ => 1) fun i => Δ_[1] (μ i) := by
      refine hμ.fwdDiff.mono (IsBigO.of_bound 1 ?_)
      filter_upwards [hη0] with i hi
      rw [one_div, inv_mul_cancel₀ hi.ne']; simp
    have h2 := (DiffOrder.const (η := η) (isBigO_refl (fun _ : ι => (1 : ℝ)) l)).add h1
    refine h2.congr fun j => Eventually.of_forall fun i => ?_
    simp only [fwdDiff]; ring
  have hv1 : ∀ᶠ i in l, 1 ≤ √(v i) := by
    filter_upwards [hv.eventually_ge_atTop 1] with i hi
    exact Real.one_le_sqrt.2 hi
  have hv0 : ∀ᶠ i in l, √(v i) ^ 2 = v i := by
    filter_upwards [hv.eventually_ge_atTop 1] with i hi
    exact Real.sq_sqrt (by linarith)
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases r with _ | r
    · have h1 := DiffOrder.const (η := η) (isBigO_refl (fun _ : ι => (1 : ℝ)) l)
      simp only [pow_zero]
      refine h1.congr fun j => ?_
      filter_upwards [h0 j] with i hi using hi.symm
    have h1 : DiffOrder l η (fun i => √(v i) ^ (r + 1)) fun i j =>
        μ i j * (c i r (j + 1) - c i r j) := by
      refine (hμ.mul (ih r (by omega)).fwdDiff).mono (IsBigO.of_bound 1 ?_)
      filter_upwards [hη0, hv1] with i hi hi1
      have h2 : 0 ≤ √(v i) ^ r := by positivity
      rw [show 1 / η i * (√(v i) ^ r * η i) = √(v i) ^ r by field_simp, one_mul, pow_succ,
        Real.norm_of_nonneg h2, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right h2 hi1
    have h2 : ∀ a ∈ range r, DiffOrder l η (fun i => √(v i) ^ (r + 1)) fun i j =>
        (r.choose a : ℝ) * (μ i j * (1 + μ i (j + 1) - μ i j) *
          (1 + μ i (j + 1) - μ i j) ^ (r - 1 - a) * c i a (j + 1)) := by
      intro a ha
      rw [mem_range] at ha
      refine DiffOrder.const_mul' (((hV.mul (hθ.pow _)).mul (ih a (by omega)).shift).mono
        (IsBigO.of_bound 1 ?_)) _
      filter_upwards [hv0, hv1] with i hi hi1
      rw [one_pow, mul_one, one_mul]
      nth_rewrite 1 [← hi]
      rw [← pow_add, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_right₀ hi1 (by omega)
    refine (h1.add (DiffOrder.sum (range r) h2)).congr fun j => ?_
    filter_upwards [hc r j] with i hi
    rw [hi]
    exact (centralMoment_step (c := fun a => c i a j) (c' := fun a => c i a (j + 1)) r).symm

/-- When the finite differences of the mean values decrease fast enough, and `μ_0 (1 + μ_1 - μ_0)`,
which is the variance, is asymptotically `v → ∞`, the normalized central moments tend to the moments
of the normal distribution. -/
theorem tendsto_centralMoment (hη0 : ∀ᶠ i in l, 0 < η i) (hη : Tendsto η l (𝓝 0))
    (hv : Tendsto v l atTop) (hμ : DiffOrder l η (fun i => 1 / η i) μ)
    (hV : DiffOrder l η v fun i j => μ i j * (1 + μ i (j + 1) - μ i j))
    (hV0 : Tendsto (fun i => μ i 0 * (1 + μ i 1 - μ i 0) / v i) l (𝓝 1))
    (h0 : ∀ j, ∀ᶠ i in l, c i 0 j = 1)
    (hc : ∀ r j, ∀ᶠ i in l, c i (r + 1) j = μ i j * (∑ a ∈ range (r + 1),
      (r.choose a : ℝ) * (1 + μ i (j + 1) - μ i j) ^ (r - a) * c i a (j + 1) - c i r j)) (r : ℕ) :
    Tendsto (fun i => c i r 0 / √(v i) ^ r) l (𝓝 (normalMoment r)) := by
  have hord := diffOrder_centralMoment hη0 hv hμ hV h0 hc
  have hs : Tendsto (fun i => √(v i)) l atTop := Real.tendsto_sqrt_atTop.comp hv
  have hs' : Tendsto (fun i => (√(v i))⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have hs0 : ∀ᶠ i in l, 0 < √(v i) := hs.eventually_gt_atTop 0
  have hv0 : ∀ᶠ i in l, √(v i) ^ 2 = v i := by
    filter_upwards [hv.eventually_ge_atTop 0] with i hi
    exact Real.sq_sqrt hi
  -- the first term of the recursion is of lower order
  have hfst : ∀ r, Tendsto (fun i => μ i 0 * (c i r 1 - c i r 0) / √(v i) ^ (r + 1)) l (𝓝 0) := by
    intro r
    have h1 : (fun i => μ i 0 * (c i r 1 - c i r 0)) =O[l] fun i => √(v i) ^ r := by
      refine ((hμ.isBigO 0).mul ((hord r).fwdDiff.isBigO 0)).congr' (Eventually.of_forall
        fun i => rfl) ?_
      filter_upwards [hη0] with i hi
      field_simp
    have h2 := h1.mul (isBigO_refl (fun i => (√(v i) ^ (r + 1))⁻¹) l)
    refine h2.trans_tendsto (hs'.congr' ?_)
    filter_upwards [hs0] with i hi
    rw [pow_succ]; field_simp
  -- the moments after one step have the same limits
  have hstep : ∀ r, Tendsto (fun i => c i r 0 / √(v i) ^ r) l (𝓝 (normalMoment r)) →
      Tendsto (fun i => c i r 1 / √(v i) ^ r) l (𝓝 (normalMoment r)) := by
    intro r h
    have h1 : Tendsto (fun i => (c i r 1 - c i r 0) / √(v i) ^ r) l (𝓝 0) := by
      have h2 := ((hord r).fwdDiff.isBigO 0).mul (isBigO_refl (fun i => (√(v i) ^ r)⁻¹) l)
      refine h2.trans_tendsto (hη.congr' ?_)
      filter_upwards [hs0] with i hi
      field_simp
    have h3 := h.add h1
    rw [add_zero] at h3
    exact h3.congr fun i => by ring
  have hθ : (fun i => 1 + μ i 1 - μ i 0) =O[l] fun _ => (1 : ℝ) := by
    have h1 : (fun i => Δ_[1] (μ i) 0) =O[l] fun _ => (1 : ℝ) := by
      refine (hμ.fwdDiff.isBigO 0).trans (IsBigO.of_bound 1 ?_)
      filter_upwards [hη0] with i hi
      rw [one_div, inv_mul_cancel₀ hi.ne']; simp
    refine ((isBigO_refl (fun _ => (1 : ℝ)) l).add h1).congr_left fun i => ?_
    simp only [fwdDiff]; ring
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases r with _ | _ | r
    · rw [normalMoment_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h0 0] with i hi
      rw [hi, pow_zero, div_one]
    · rw [normalMoment_one]
      refine (hfst 0).congr' ?_
      filter_upwards [hc 0 0] with i hi
      rw [hi, centralMoment_step]; simp
    · have h1 : ∀ a ∈ range r, Tendsto (fun i => ((r + 1).choose a : ℝ) *
          (μ i 0 * (1 + μ i 1 - μ i 0) * (1 + μ i 1 - μ i 0) ^ (r + 1 - 1 - a) * c i a 1) /
            √(v i) ^ (r + 2)) l (𝓝 0) := by
        intro a ha
        rw [mem_range] at ha
        have h2 : (fun i => c i a 1) =O[l] fun i => √(v i) ^ a := (hord a).isBigO 1
        have h3 := (((hV0.isBigO_one ℝ).mul (hθ.pow (r - a))).mul h2).const_mul_left
          ((r + 1).choose a : ℝ)
        have h4 := h3.mul (isBigO_refl (fun i => (√(v i) ^ r)⁻¹) l)
        have h5 : Tendsto (fun i => 1 * 1 ^ (r - a) * √(v i) ^ a * (√(v i) ^ r)⁻¹) l (𝓝 0) := by
          have h6 := hs'.pow (r - a)
          rw [zero_pow (by omega)] at h6
          refine h6.congr' ?_
          filter_upwards [hs0] with i hi
          rw [one_pow, one_mul, one_mul, inv_pow, inv_eq_one_div, div_eq_iff (by positivity),
            mul_assoc, mul_comm (_)⁻¹, ← mul_assoc, ← pow_add, show a + (r - a) = r by omega,
            mul_inv_cancel₀ (by positivity)]
        refine (h4.trans_tendsto h5).congr' ?_
        filter_upwards [hs0, hv0] with i hi hi2
        rw [show r + 1 - 1 - a = r - a by omega, pow_add _ r 2, hi2]
        have : v i ≠ 0 := by rw [← hi2]; positivity
        field_simp
      have h2 : Tendsto (fun i => ((r + 1).choose r : ℝ) *
          (μ i 0 * (1 + μ i 1 - μ i 0) * (1 + μ i 1 - μ i 0) ^ (r + 1 - 1 - r) * c i r 1) /
            √(v i) ^ (r + 2)) l (𝓝 ((r + 1) * normalMoment r)) := by
        have h3 := ((hV0.mul (hstep r (ih r (by omega)))).const_mul ((r + 1 : ℕ) : ℝ))
        rw [one_mul] at h3
        push_cast at h3
        refine h3.congr' ?_
        filter_upwards [hs0, hv0] with i hi hi2
        rw [Nat.choose_succ_self_right, show r + 1 - 1 - r = 0 by omega, pow_zero, mul_one,
          pow_add _ r 2, hi2]
        have : v i ≠ 0 := by rw [← hi2]; positivity
        push_cast
        field_simp
      have h3 := (hfst (r + 1)).add ((tendsto_finsetSum (range r) h1).add h2)
      rw [sum_const_zero, zero_add, zero_add, ← normalMoment_add_two] at h3
      refine h3.congr' ?_
      filter_upwards [hc (r + 1) 0] with i hi
      have h4 := centralMoment_step (μ := μ i 0) (θ := 1 + μ i 1 - μ i 0)
        (c := fun a => c i a 0) (c' := fun a => c i a 1) (r + 1)
      rw [hi, zero_add, h4, sum_range_succ, add_div, add_div, sum_div]

/-! ### The moments of the Poisson law -/

/-- The terms of the Poisson law with mean value `a`, times the powers of `k + b`, are summable. -/
theorem summable_poisson_mul_pow (a : ℝ) (r : ℕ) : ∀ b : ℝ,
    Summable fun k : ℕ => a ^ k * Real.exp (-a) / k.factorial * ((k : ℝ) + b) ^ r := by
  induction r with
  | zero =>
    intro b
    simp only [pow_zero, mul_one]
    refine ((Real.summable_pow_div_factorial a).mul_right (Real.exp (-a))).congr fun k => ?_
    ring
  | succ r ih =>
    intro b
    have h1 : Summable fun k : ℕ => a ^ k * Real.exp (-a) / k.factorial *
        ((k : ℝ) * ((k : ℝ) + b) ^ r) := by
      rw [← summable_nat_add_iff 1]
      refine ((ih (1 + b)).mul_left a).congr fun k => ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    refine (h1.add ((ih b).mul_left b)).congr fun k => ?_
    ring

/-- The `r`-th central moment of the Poisson law with mean value `a`. -/
noncomputable def poissonCentralMoment (a : ℝ) (r : ℕ) : ℝ :=
  ∑' k : ℕ, a ^ k * Real.exp (-a) / k.factorial * ((k : ℝ) - a) ^ r

/-- The central moment of the order `0` of the Poisson law is `1`. -/
theorem poissonCentralMoment_zero (a : ℝ) : poissonCentralMoment a 0 = 1 := by
  have h : HasSum (fun k : ℕ => a ^ k / k.factorial) (Real.exp a) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) a
    rwa [← Real.exp_eq_exp_ℝ] at this
  have h1 := h.mul_right (Real.exp (-a))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  rw [poissonCentralMoment, ← h1.tsum_eq]
  exact tsum_congr fun k => by ring

/-- The recursion of the central moments of the Poisson law:
`∑ k (k - a)^r w_k = a ∑ (k + 1 - a)^r w_k`. -/
theorem poissonCentralMoment_succ (a : ℝ) (r : ℕ) :
    poissonCentralMoment a (r + 1) =
      a * (∑ i ∈ range (r + 1), (r.choose i : ℝ) * poissonCentralMoment a i -
        poissonCentralMoment a r) := by
  have hs : ∀ i, Summable fun k : ℕ =>
      a ^ k * Real.exp (-a) / k.factorial * ((k : ℝ) - a) ^ i := fun i => by
    simpa only [sub_eq_add_neg] using summable_poisson_mul_pow a i (-a)
  have h1 : Summable fun k : ℕ => a ^ k * Real.exp (-a) / k.factorial *
      ((k : ℝ) * ((k : ℝ) - a) ^ r) :=
    ((hs (r + 1)).add ((hs r).mul_left a)).congr fun k => by ring
  have h2 : ∑' k : ℕ, a ^ k * Real.exp (-a) / k.factorial * ((k : ℝ) * ((k : ℝ) - a) ^ r) =
      a * ∑ i ∈ range (r + 1), (r.choose i : ℝ) * poissonCentralMoment a i := by
    rw [h1.tsum_eq_zero_add]
    have h3 : ∀ k : ℕ, a ^ (k + 1) * Real.exp (-a) / (k + 1).factorial *
        (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - a) ^ r) =
        a * ∑ i ∈ range (r + 1), (r.choose i : ℝ) *
          (a ^ k * Real.exp (-a) / k.factorial * ((k : ℝ) - a) ^ i) := fun k => by
      have h4 : (((k + 1 : ℕ) : ℝ) - a) ^ r =
          ∑ i ∈ range (r + 1), ((k : ℝ) - a) ^ i * (r.choose i : ℝ) := by
        rw [show ((k + 1 : ℕ) : ℝ) - a = ((k : ℝ) - a) + 1 by push_cast; ring, add_pow]
        exact sum_congr rfl fun i _ => by rw [one_pow, mul_one]
      rw [h4, Nat.factorial_succ, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      push_cast
      field_simp
      ring
    simp only [h3, tsum_mul_left]
    rw [Summable.tsum_finsetSum fun i _ => (hs i).mul_left _]
    simp only [tsum_mul_left, poissonCentralMoment]
    simp
  rw [mul_sub, ← h2]
  simp only [poissonCentralMoment]
  rw [← tsum_mul_left, ← h1.tsum_sub ((hs r).mul_left a)]
  exact tsum_congr fun k => by ring

/-- The normalized central moments of the Poisson law tend to the moments of the normal
distribution. -/
theorem tendsto_poissonCentralMoment (r : ℕ) :
    Tendsto (fun a : ℝ => poissonCentralMoment a r / √a ^ r) atTop (𝓝 (normalMoment r)) := by
  have hpos : ∀ᶠ a : ℝ in atTop, 0 < a := eventually_gt_atTop 0
  refine tendsto_centralMoment (η := fun a => a⁻¹) (v := id) (μ := fun a _ => a)
    (c := fun a r _ => poissonCentralMoment a r) ?_ tendsto_inv_atTop_zero tendsto_id ?_ ?_ ?_ ?_
    ?_ r
  · filter_upwards [hpos] with a ha using inv_pos.2 ha
  · refine DiffOrder.const ?_
    simp only [one_div, inv_inv]
    exact isBigO_refl _ _
  · refine (DiffOrder.const (isBigO_refl (fun a : ℝ => a) atTop)).congr fun j => ?_
    exact Eventually.of_forall fun a => by ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with a ha
    simp only [id]
    field_simp
    ring
  · exact fun j => Eventually.of_forall fun a => poissonCentralMoment_zero a
  · refine fun r j => Eventually.of_forall fun a => ?_
    rw [poissonCentralMoment_succ]
    simp

end Erdos1960
