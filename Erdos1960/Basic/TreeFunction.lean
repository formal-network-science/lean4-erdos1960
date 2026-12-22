module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Polynomial

/-! # The tree function

The inverse of `x ↦ x e^{-x}` on `[0, 1]` is the sum of the series `∑ k^{k-1} y^k / k!`, which
converges for `0 ≤ y ≤ 1/e`. The proof is by the general substitution
`Real.hasSum_mul_mul_exp_neg_pow` of `x e^{-x}` in a power series. -/

@[expose] public section

/-- The derivative of `x e^{-x}` is `(1 - x) e^{-x}`. -/
private theorem Real.hasDerivAt_mul_exp_neg (x : ℝ) :
    HasDerivAt (fun x : ℝ => x * Real.exp (-x)) ((1 - x) * Real.exp (-x)) x := by
  convert (hasDerivAt_id' x).mul (hasDerivAt_neg x).exp using 1
  ring

/-- The function `x ↦ x e^{-x}` increases on `[0, 1]`. -/
theorem Real.strictMonoOn_mul_exp_neg :
    StrictMonoOn (fun x : ℝ => x * Real.exp (-x)) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(Real.hasDerivAt_mul_exp_neg x).deriv]
  exact mul_pos (sub_pos.2 hx.2) (Real.exp_pos _)

/-- The function `x ↦ x e^{-x}` maps `[0, 1]` onto `[0, 1/e]`. -/
theorem Real.bijOn_mul_exp_neg :
    Set.BijOn (fun x : ℝ => x * Real.exp (-x)) (Set.Icc 0 1) (Set.Icc 0 (Real.exp (-1))) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun x hx => ⟨mul_nonneg hx.1 (Real.exp_pos _).le, ?_⟩,
    Real.strictMonoOn_mul_exp_neg.injOn, ?_⟩
  · simpa using Real.strictMonoOn_mul_exp_neg.monotoneOn hx h1 hx.2
  · have := intermediate_value_Icc (zero_le_one' ℝ)
      (f := fun x : ℝ => x * Real.exp (-x)) (by fun_prop)
    simpa [Set.SurjOn] using this

/-- The function `x ↦ x e^{-x}` decreases on `[1, ∞)`. -/
theorem Real.strictAntiOn_mul_exp_neg :
    StrictAntiOn (fun x : ℝ => x * Real.exp (-x)) (Set.Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) (by fun_prop) fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(Real.hasDerivAt_mul_exp_neg x).deriv]
  exact mul_neg_of_neg_of_pos (sub_neg.2 hx) (Real.exp_pos _)

namespace Real

open Filter Topology Finset

section Substitution

variable {a : ℕ → ℝ} {P : Polynomial ℝ}

/-- For small `x` the double series may be summed by the powers of `x`. -/
private theorem hasSum_mul_exp_neg_pow_of_small (ha0 : ∀ k, 0 ≤ a k) (ha : ∀ k, a k ≤ exp k)
    (hP : ∀ n, ∑ k ∈ range (n + 1), a k * ((-(k : ℝ)) ^ (n - k) / (n - k).factorial) = P.coeff n)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : exp 1 * x * exp x < 1) :
    HasSum (fun k : ℕ => a k * (x * exp (-x)) ^ k) (P.eval x) := by
  set u : ℕ × ℕ → ℝ := fun q => a q.1 * x ^ q.1 * ((-(q.1 * x)) ^ q.2 / q.2.factorial) with hu
  have hexp : ∀ t : ℝ, HasSum (fun m : ℕ => t ^ m / m.factorial) (exp t) := fun t => by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t
  have hfib : ∀ k, HasSum (fun m => u (k, m)) (a k * (x * exp (-x)) ^ k) := fun k => by
    have := (hexp (-(k * x))).mul_left (a k * x ^ k)
    rwa [show a k * x ^ k * exp (-(k * x)) = a k * (x * exp (-x)) ^ k by
      rw [show -((k : ℝ) * x) = k * -x by ring, exp_natCast_mul, mul_assoc, ← mul_pow]] at this
  have hsum : Summable u := by
    rw [← summable_norm_iff, summable_prod_of_nonneg fun _ => norm_nonneg _]
    have hnorm : ∀ k, HasSum (fun m => ‖u (k, m)‖) (a k * x ^ k * exp (k * x)) := fun k => by
      refine ((hexp (k * x)).mul_left (a k * x ^ k)).congr_fun fun m => ?_
      have h1 : 0 ≤ a k * x ^ k := mul_nonneg (ha0 k) (pow_nonneg hx k)
      have h2 : (0 : ℝ) ≤ k * x := by positivity
      simp only [hu]
      rw [norm_mul, norm_div, norm_pow, norm_neg, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2,
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
    refine ⟨fun k => (hnorm k).summable, ?_⟩
    simp_rw [fun k => (hnorm k).tsum_eq]
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
      (summable_geometric_of_lt_one (by positivity) hx1)
    · exact mul_nonneg (mul_nonneg (ha0 k) (pow_nonneg hx k)) (exp_pos _).le
    · rw [mul_pow, mul_pow, ← exp_natCast_mul, ← exp_natCast_mul, mul_one]
      gcongr
      exact ha k
  have h1 : HasSum (fun k : ℕ => a k * (x * exp (-x)) ^ k) (∑' q, u q) :=
    hsum.hasSum.prod_fiberwise hfib
  have h2 : HasSum (fun n : ℕ => P.coeff n * x ^ n) (∑' q, u q) := by
    have h3 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 hsum.hasSum
    refine (h3.sigma fun n => hasSum_fintype _).congr_fun fun n => ?_
    rw [← hP, Finset.sum_mul]
    simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [Finset.univ_eq_attach, Finset.sum_attach (antidiagonal n) (fun q => u q),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk : k ≤ n := by simp only [mem_range] at hk; omega
    simp only [hu]
    rw [show -((k : ℝ) * x) = -(k : ℝ) * x by ring, mul_pow]
    have hxn : x ^ n = x ^ k * x ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hxn]
    ring
  have h4 : HasSum (fun n : ℕ => P.coeff n * x ^ n) (P.eval x) := by
    rw [Polynomial.eval_eq_sum_range]
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn), zero_mul]
  rwa [h2.unique h4] at h1

/-- **Substitution of `x e^{-x}` in a power series.** Let `0 ≤ a k ≤ e^k`, and let the formal
expansion of `∑ a k (x e^{-x})^k` in powers of `x` be a polynomial `P`. Then
`∑ a k (x e^{-x})^k = P x` for `0 ≤ x ≤ 1`. For small `x` the double series converges absolutely.
Both sides are analytic on `(0, 1)`, where `x e^{-x} < 1/e`. At `x = 1` the terms are not negative,
and both sides are limits of their values for `x < 1`. -/
theorem hasSum_mul_mul_exp_neg_pow (ha0 : ∀ k, 0 ≤ a k) (ha : ∀ k, a k ≤ exp k)
    (hP : ∀ n, ∑ k ∈ range (n + 1), a k * ((-(k : ℝ)) ^ (n - k) / (n - k).factorial) = P.coeff n)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum (fun k : ℕ => a k * (x * exp (-x)) ^ k) (P.eval x) := by
  have hsmall : ∀ᶠ x : ℝ in 𝓝 0, exp 1 * x * exp x < 1 := by
    have : Tendsto (fun x : ℝ => exp 1 * x * exp x) (𝓝 0) (𝓝 (exp 1 * 0 * exp 0)) :=
      Continuous.tendsto (by fun_prop) 0
    exact this.eventually (gt_mem_nhds (by simp))
  have hmem : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < x * exp (-x) ∧ x * exp (-x) < exp (-1) := fun x hx =>
    ⟨mul_pos hx.1 (exp_pos _), by
      simpa using Real.strictMonoOn_mul_exp_neg ⟨hx.1.le, hx.2.le⟩ ⟨zero_le_one, le_rfl⟩ hx.2⟩
  -- the power series
  set p := FormalMultilinearSeries.ofScalars ℝ a with hp
  have hrad : ENNReal.ofReal (exp (-1)) ≤ p.radius := by
    refine p.le_radius_of_bound 1 fun n => ?_
    rw [hp, FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (ha0 n),
      Real.coe_toNNReal _ (exp_pos _).le, ← exp_natCast_mul, mul_neg_one, exp_neg,
      ← div_eq_mul_inv, div_le_one (exp_pos _)]
    exact ha n
  have hball := p.hasFPowerSeriesOnBall ((ENNReal.ofReal_pos.2 (exp_pos _)).trans_le hrad)
  have hsumOn : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasSum (fun k => a k * (x * exp (-x)) ^ k)
      (p.sum (x * exp (-x))) ∧ x * exp (-x) ∈ Metric.eball (0 : ℝ) p.radius := by
    intro x hx
    have h1 : x * exp (-x) ∈ Metric.eball (0 : ℝ) p.radius := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        Real.norm_of_nonneg (hmem x hx).1.le]
      exact ((ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).2 (hmem x hx).2).trans_le hrad
    refine ⟨?_, h1⟩
    have := hball.hasSum h1
    rw [zero_add] at this
    simpa [hp, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using this
  -- the identity on the open interval
  have hopen : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasSum (fun k => a k * (x * exp (-x)) ^ k) (P.eval x) := by
    have h1 : AnalyticOnNhd ℝ (fun x => p.sum (x * exp (-x))) (Set.Ioo 0 1) := fun x hx =>
      AnalyticAt.comp (g := p.sum) (f := fun x => x * exp (-x))
        (hball.analyticOnNhd _ (hsumOn x hx).2) (by fun_prop)
    have h2 : AnalyticOnNhd ℝ (fun x => P.eval x) (Set.Ioo 0 1) := fun x _ =>
      by
      simpa using (analyticAt_id (𝕜 := ℝ) (z := x)).aeval_polynomial P
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hsmall
    set z := min (ε / 2) (1 / 2) with hz
    have hz0 : 0 < z := by positivity
    have hzε : z < ε := (min_le_left _ _).trans_lt (by linarith)
    have hz1 : z < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have h3 : (fun x => p.sum (x * exp (-x))) =ᶠ[𝓝 z] fun x => P.eval x := by
      filter_upwards [Ioo_mem_nhds hz0 (lt_min hzε hz1)] with y hy
      have hy1 : y < 1 := hy.2.trans_le (min_le_right _ _)
      refine (hsumOn y ⟨hy.1, hy1⟩).1.unique
        (hasSum_mul_exp_neg_pow_of_small ha0 ha hP hy.1.le (hεs ?_))
      rw [Real.dist_0_eq_abs, abs_of_pos hy.1]
      exact hy.2.trans_le (min_le_left _ _)
    have h4 := h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_Ioo ⟨hz0, hz1⟩ h3
    intro x hx
    have h5 : p.sum (x * exp (-x)) = P.eval x := h4 hx
    rw [← h5]
    exact (hsumOn x hx).1
  rcases hx.eq_or_lt with rfl | hx0
  · exact hasSum_mul_exp_neg_pow_of_small ha0 ha hP le_rfl (by simp)
  rcases hx1.lt_or_eq with hx1 | rfl
  · exact hopen x ⟨hx0, hx1⟩
  -- the end point
  have hev : ∀ᶠ y in 𝓝[<] (1 : ℝ), y ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have hPlim : Tendsto (fun y => P.eval y) (𝓝[<] 1) (𝓝 (P.eval 1)) :=
    (P.continuous.tendsto 1).mono_left nhdsWithin_le_nhds
  have hterm : ∀ k, 0 ≤ a k * (1 * exp (-1)) ^ k := fun k => mul_nonneg (ha0 k) (by positivity)
  have hpart : ∀ s : Finset ℕ, ∑ k ∈ s, a k * (1 * exp (-1)) ^ k ≤ P.eval 1 := by
    intro s
    have h1 : Tendsto (fun y : ℝ => ∑ k ∈ s, a k * (y * exp (-y)) ^ k) (𝓝[<] 1)
        (𝓝 (∑ k ∈ s, a k * (1 * exp (-1)) ^ k)) :=
      (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto h1 hPlim ?_
    filter_upwards [hev] with y hy
    exact sum_le_hasSum s (fun k _ => mul_nonneg (ha0 k) (pow_nonneg (hmem y hy).1.le k))
      (hopen y hy)
  have hsummable := summable_of_sum_le hterm hpart
  refine (hsummable.hasSum_iff).2 (le_antisymm (hsummable.tsum_le_of_sum_le hpart) ?_)
  refine le_of_tendsto hPlim ?_
  filter_upwards [hev] with y hy
  refine hasSum_le (fun k => ?_) (hopen y hy) hsummable.hasSum
  have := hmem y hy
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this.1.le this.2.le k) (ha0 k)

end Substitution

/-- The alternating sum `∑ (-1)^{n-k} C(n, k) k^j` vanishes for `j < n`: it is the `n`-th difference
of a polynomial of degree `j`. -/
theorem sum_neg_one_pow_mul_choose_mul_pow {j n : ℕ} (h : j < n) :
    ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (n - k) * n.choose k * (k : ℝ) ^ j = 0 := by
  have h1 := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) h) 0
  rw [fwdDiff_iter_eq_sum_shift] at h1
  simpa using h1

/-- The coefficients of the expansion of `∑ k^{k-s} (x e^{-x})^k / k!` in powers of `x`. -/
theorem pow_div_factorial_mul_neg_pow {s k n : ℕ} (hkn : k ≤ n) (hsn : s ≤ n)
    (hs : s ≤ k ∨ k = 1) :
    (k : ℝ) ^ (k - s) / k.factorial * ((-(k : ℝ)) ^ (n - k) / (n - k).factorial) =
      (n.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ (n - k) * n.choose k * (k : ℝ) ^ (n - s)) := by
  have h1 : (k : ℝ) ^ (n - s) = (k : ℝ) ^ (k - s) * (k : ℝ) ^ (n - k) := by
    rcases hs with hs | rfl
    · rw [← pow_add]; congr 1; omega
    · simp
  rw [Nat.cast_choose ℝ hkn, h1, neg_pow]
  have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- `k^k / k! ≤ e^k`. -/
private theorem pow_self_div_factorial_le (k : ℕ) : (k : ℝ) ^ k / k.factorial ≤ exp k :=
  pow_div_factorial_le_exp _ (Nat.cast_nonneg k) k

/-- The series of the tree function: `∑ k^{k-1} (x e^{-x})^k / k! = x` for `0 ≤ x ≤ 1`. The
coefficient of `x^n` in the expansion of the sum is `∑ (-1)^{n-k} C(n, k) k^{n-1} / n!`, the
difference of order `n` of a polynomial of degree `n - 1`. -/
theorem hasSum_treeFunction {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ k / (k + 1).factorial *
      (x * Real.exp (-x)) ^ (k + 1)) x := by
  let a : ℕ → ℝ := fun k => if k = 0 then 0 else (k : ℝ) ^ (k - 1) / k.factorial
  have h := hasSum_mul_mul_exp_neg_pow (a := a) (P := Polynomial.X) ?_ ?_ ?_ hx hx1
  · rw [Polynomial.eval_X, ← hasSum_nat_add_iff' 1] at h
    simpa [a] using h
  · intro k
    by_cases hk : k = 0
    · simp [a, hk]
    · simp only [a, hk, ite_false]; positivity
  · intro k
    by_cases hk : k = 0
    · simp [a, hk]
    · refine le_trans ?_ (pow_self_div_factorial_le k)
      simp only [a, hk, ite_false]
      gcongr
      · exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
      · omega
  · intro n
    rw [Polynomial.coeff_X]
    rcases n with - | - | m
    · simp [a]
    · simp [a, Finset.sum_range_succ]
    · have h0 := sum_neg_one_pow_mul_choose_mul_pow (show m + 2 - 1 < m + 2 by omega)
      rw [ite_eq_right (by omega), ← mul_zero (((m + 2).factorial : ℝ)⁻¹), ← h0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases hk0 : k = 0
      · simp [a, hk0]
      · simp only [a, hk0, ite_false]
        exact pow_div_factorial_mul_neg_pow (by simp only [mem_range] at hk; omega) (by omega)
          (.inl (by omega))

end Real
