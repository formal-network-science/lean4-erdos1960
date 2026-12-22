module

public import Erdos1960.Section7.Critical
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Section 7: the binomial moments of the number of large isolated trees for `N ~ n/2`

The `r`-th binomial moment of the number of isolated trees of order at least `μ n^{2/3}` is a sum
over the orders `κ_1, …, κ_r`. With `κ_i = y_i n^{2/3}` it is the integral of a step function on
the space of the `(y_1, …, y_r)`, which converges to the density of `criticalMoment`, and which is
at most a multiple of `∏ y_i^{-5/2}`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset Asymptotics MeasureTheory

variable {r : ℕ}

/-! ### A sum over the orders as an integral -/

/-- The points `y` with `κ_i = ⌈y_i m⌉`. -/
noncomputable def orderBox (m : ℝ) (κ : Fin r → ℕ) : Set (Fin r → ℝ) :=
  Set.univ.pi fun i => Set.Ioc ((κ i - 1) / m) (κ i / m)

theorem mem_orderBox_iff {m : ℝ} (hm : 0 < m) {κ : Fin r → ℕ} (hκ : ∀ i, 1 ≤ κ i)
    {y : Fin r → ℝ} : y ∈ orderBox m κ ↔ (fun i => ⌈y i * m⌉₊) = κ := by
  rw [orderBox, Set.mem_univ_pi, funext_iff]
  refine forall_congr' fun i => ?_
  have hi := hκ i
  rw [Nat.ceil_eq_iff (by omega), Set.mem_Ioc, div_lt_iff₀ hm, le_div_iff₀ hm,
    Nat.cast_sub hi, Nat.cast_one]

theorem measurableSet_orderBox (m : ℝ) (κ : Fin r → ℕ) : MeasurableSet (orderBox m κ) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem volume_orderBox {m : ℝ} (hm : 0 < m) (κ : Fin r → ℕ) :
    volume.real (orderBox m κ) = (1 / m) ^ r := by
  rw [Measure.real, orderBox, Real.volume_pi_Ioc_toReal]
  · have : ∀ i, (κ i : ℝ) / m - (κ i - 1) / m = 1 / m := fun i => by ring
    simp [this]
  · intro i
    simp only
    gcongr
    linarith

theorem volume_orderBox_ne_top (m : ℝ) (κ : Fin r → ℕ) : volume (orderBox m κ) ≠ ⊤ := by
  rw [orderBox, Real.volume_pi_Ioc]
  exact ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top

/-- The step function that takes the value `m^r F(κ)` for `κ_i = ⌈y_i m⌉`. -/
noncomputable def stepFun (S : Finset (Fin r → ℕ)) (F : (Fin r → ℕ) → ℝ) (m : ℝ)
    (y : Fin r → ℝ) : ℝ :=
  ∑ κ ∈ S, (orderBox m κ).indicator (fun _ => m ^ r * F κ) y

open Classical in
theorem stepFun_eq {S : Finset (Fin r → ℕ)} (hS : ∀ κ ∈ S, ∀ i, 1 ≤ κ i) (F : (Fin r → ℕ) → ℝ)
    {m : ℝ} (hm : 0 < m) (y : Fin r → ℝ) : stepFun S F m y =
      if (fun i => ⌈y i * m⌉₊) ∈ S then m ^ r * F (fun i => ⌈y i * m⌉₊) else 0 := by
  have h : ∀ κ ∈ S, (orderBox m κ).indicator (fun _ => m ^ r * F κ) y =
      if (fun i => ⌈y i * m⌉₊) = κ then m ^ r * F κ else 0 := fun κ hκ => by
    rw [Set.indicator_apply]
    exact if_congr (mem_orderBox_iff hm (hS κ hκ)) rfl rfl
  rw [stepFun, sum_congr rfl h, sum_ite_eq]

theorem aestronglyMeasurable_stepFun (S : Finset (Fin r → ℕ)) (F : (Fin r → ℕ) → ℝ) (m : ℝ) :
    AEStronglyMeasurable (stepFun S F m) :=
  (Finset.measurable_fun_sum S fun κ _ =>
    measurable_const.indicator (measurableSet_orderBox m κ)).aestronglyMeasurable

/-- The sum of `F` is the integral of the step function. -/
theorem integral_stepFun (S : Finset (Fin r → ℕ)) (F : (Fin r → ℕ) → ℝ) {m : ℝ} (hm : 0 < m) :
    ∫ y, stepFun S F m y = ∑ κ ∈ S, F κ := by
  unfold stepFun
  rw [integral_finsetSum]
  · refine sum_congr rfl fun κ _ => ?_
    rw [integral_indicator_const _ (measurableSet_orderBox m κ), volume_orderBox hm, smul_eq_mul,
      ← mul_assoc, ← mul_pow, one_div_mul_cancel hm.ne', one_pow, one_mul]
  · exact fun κ _ => (integrable_indicator_iff (measurableSet_orderBox m κ)).2
      (integrableOn_const (volume_orderBox_ne_top m κ))

/-! ### The majorant -/

/-- `∏ y_i^{-5/2}` on `y_i ≥ μ/2` is integrable. -/
theorem integrable_majorant (r : ℕ) {μ : ℝ} (hμ : 0 < μ) (C : ℝ) :
    Integrable fun y : Fin r → ℝ => ∏ i, (Set.Ioi (μ / 2)).indicator
      (fun x : ℝ => C * x ^ (-(5 / 2) : ℝ)) (y i) := by
  refine Integrable.fintype_prod (f := fun _ : Fin r => (Set.Ioi (μ / 2)).indicator
      (fun x : ℝ => C * x ^ (-(5 / 2) : ℝ))) fun i => ?_
  rw [integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul C

/-- The step function of the mean numbers of the tuples of isolated trees of orders at least
`μ n^{2/3}` is at most a multiple of `∏ y_i^{-5/2}`. -/
theorem abs_stepFun_tupleMean_le {μ : ℝ} (hμ : 0 < μ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ N : ℕ, N ≤ n.choose 2 → ∀ y : Fin r → ℝ,
      |stepFun (Fintype.piFinset fun _ : Fin r => Icc (max ⌈μ * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ 1) n)
        (tupleMean n N) ((n : ℝ) ^ (2 / 3 : ℝ)) y| ≤
        ∏ i, (Set.Ioi (μ / 2)).indicator (fun x : ℝ => C * x ^ (-(5 / 2) : ℝ)) (y i) := by
  classical
  obtain ⟨C, hC, h1⟩ := tupleMean_le
  have hm : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨C, hC, ?_⟩
  filter_upwards [hm.eventually_ge_atTop (2 / μ), eventually_ge_atTop 1] with n hn hn1 N hN y
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨m, hmdef⟩ : ∃ m, m = (n : ℝ) ^ (2 / 3 : ℝ) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hmdef]; positivity
  have hmn : m ^ (3 / 2 : ℝ) = n := by rw [hmdef, ← Real.rpow_mul hn0.le]; norm_num
  rw [← hmdef] at hn ⊢
  have hprod : 0 ≤ ∏ i, (Set.Ioi (μ / 2)).indicator (fun x : ℝ => C * x ^ (-(5 / 2) : ℝ)) (y i) :=
    prod_nonneg fun i _ => Set.indicator_nonneg (fun x hx => by
      have : (0 : ℝ) < x := lt_trans (by positivity) hx
      positivity) _
  have hS : ∀ κ ∈ Fintype.piFinset fun _ : Fin r => Icc (max ⌈μ * m⌉₊ 1) n, ∀ i, 1 ≤ κ i :=
    fun κ hκ i => (le_max_right _ _).trans (mem_Icc.1 (Fintype.mem_piFinset.1 hκ i)).1
  rw [stepFun_eq hS _ hm0]
  split_ifs with hκ
  · rw [abs_of_nonneg (mul_nonneg (by positivity) (tupleMean_nonneg _))]
    have hyi : ∀ i, μ / 2 < y i := fun i => by
      have h2 := (mem_Icc.1 (Fintype.mem_piFinset.1 hκ i)).1
      have h3 : 1 ≤ ⌈y i * m⌉₊ := (le_max_right _ _).trans h2
      have h4 : 0 < y i * m := Nat.ceil_pos.1 h3
      have h5 : μ * m ≤ ⌈y i * m⌉₊ := Nat.ceil_le.1 ((le_max_left _ _).trans h2)
      have h6 := Nat.ceil_lt_add_one h4.le
      rw [div_le_iff₀ hμ] at hn
      by_contra h7
      nlinarith
    calc m ^ r * tupleMean n N (fun i => ⌈y i * m⌉₊)
        ≤ m ^ r * ∏ i, C * (n / (⌈y i * m⌉₊ : ℝ) ^ (5 / 2 : ℝ)) := by
          gcongr
          exact h1 r n N _ (fun i => hS _ hκ i) hN
      _ = ∏ i, m * (C * (n / (⌈y i * m⌉₊ : ℝ) ^ (5 / 2 : ℝ))) := by
          rw [prod_mul_distrib (f := fun _ => m), prod_const, card_univ, Fintype.card_fin]
      _ ≤ _ := by
          refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
          have hy0 : 0 < y i := lt_trans (by positivity) (hyi i)
          rw [Set.indicator_of_mem (hyi i)]
          have h2 : (y i * m) ^ (5 / 2 : ℝ) ≤ (⌈y i * m⌉₊ : ℝ) ^ (5 / 2 : ℝ) := by
            gcongr; exact Nat.le_ceil _
          have h3 : (y i * m) ^ (5 / 2 : ℝ) = y i ^ (5 / 2 : ℝ) * (m * n) := by
            rw [Real.mul_rpow hy0.le hm0.le, show m ^ (5 / 2 : ℝ) = m * n by
              rw [← hmn, show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hm0,
                Real.rpow_one]]
          calc m * (C * (n / (⌈y i * m⌉₊ : ℝ) ^ (5 / 2 : ℝ)))
              ≤ m * (C * (n / (y i * m) ^ (5 / 2 : ℝ))) := by gcongr
            _ = C * y i ^ (-(5 / 2) : ℝ) := by
              rw [h3, Real.rpow_neg hy0.le]; field_simp
  · rw [abs_zero]; exact hprod

/-! ### The pointwise limit -/

/-- For `N = n/2 + o(n^{2/3})` and orders `κ_i` with `κ_i / n^{2/3}` tending to `y_i`, the mean
number of the tuples of trees of these orders, times `n^{2r/3}`, tends to
`∏ (y_i^{-5/2} / √(2π)) exp(-(y_1 + … + y_r)³ / 6)`. -/
theorem tendsto_mul_tupleMean (hr : 1 ≤ r) {N : ℕ → ℕ}
    (hN : (fun n => (N n : ℝ) - n / 2) =o[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ))
    {κ : ℕ → Fin r → ℕ} {y : Fin r → ℝ} (hy : ∀ i, 0 < y i)
    (hκ : ∀ i, Tendsto (fun n => (κ n i : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 (y i))) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ (2 / 3 : ℝ)) ^ r * tupleMean n (N n) (κ n)) atTop
      (𝓝 ((∏ i, y i ^ (-(5 / 2) : ℝ) / √(2 * Real.pi)) * Real.exp (-(∑ i, y i) ^ 3 / 6))) := by
  obtain ⟨C, hC, h₁⟩ := tupleMean_eq (a := 1 / 4) (by norm_num) (by norm_num) 1 r hr
  have hn0 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n := by
    filter_upwards [eventually_gt_atTop 0] with n hn using by exact_mod_cast hn
  have hm : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hq1 : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    simp_rw [one_div ((_ : ℝ) ^ (_ : ℝ))]
    exact tendsto_inv_atTop_zero.comp hq
  -- `ε n^{1/3}` tends to `0`, for `ε = 2N/n - 1`
  have hεq : Tendsto (fun n : ℕ => |2 * ((N n : ℝ) / n) - 1| * (n : ℝ) ^ (1 / 3 : ℝ)) atTop
      (𝓝 0) := by
    have h2 := (hN.tendsto_div_nhds_zero).abs.const_mul 2
    rw [abs_zero, mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hn0] with n hn
    obtain ⟨q, hq0, e1, e2, e3⟩ := exists_cube_root hn
    have e4 : 2 * ((N n : ℝ) / n) - 1 = 2 * ((N n - n / 2) / n) := by field_simp
    rw [e4, e1, e2, abs_mul, abs_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ q ^ 2),
      abs_of_pos hn, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    generalize |(N n : ℝ) - n / 2| = z
    rw [e3]
    field_simp
  have hε : Tendsto (fun n : ℕ => |2 * ((N n : ℝ) / n) - 1|) atTop (𝓝 0) := by
    have h2 := hεq.mul hq1
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hn0] with n hn
    have : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
    generalize (n : ℝ) ^ (1 / 3 : ℝ) = q at this ⊢
    field_simp
  have hc2 : Tendsto (fun n : ℕ => 2 * ((N n : ℝ) / n)) atTop (𝓝 1) := by
    have h2 := ((tendsto_zero_iff_abs_tendsto_zero _).2 hε).add_const 1
    simpa using h2
  -- the number `v` of all the points, over `n^{2/3}`
  set s : ℝ := ∑ i, y i with hs
  have hv : Tendsto (fun n : ℕ => (∑ i, (κ n i : ℝ)) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 s) := by
    simp_rw [sum_div]
    exact tendsto_finsetSum _ fun i _ => hκ i
  have hκ' : ∀ i, Tendsto (fun n => κ n i) atTop atTop := fun i => by
    have h2 := (hκ i).pos_mul_atTop (hy i) hm
    have h3 : Tendsto (fun n => (κ n i : ℝ)) atTop atTop := by
      refine h2.congr' ?_
      filter_upwards [hn0] with n hn
      rw [div_mul_cancel₀ _ (by positivity)]
    exact tendsto_natCast_atTop_iff.1 h3
  -- the factors
  have hP : Tendsto (fun n : ℕ => ∏ i, (n : ℝ) ^ (2 / 3 : ℝ) * (n / (2 * ((N n : ℝ) / n)) *
      treeWeight (κ n i))) atTop (𝓝 (∏ i, y i ^ (-(5 / 2) : ℝ) / √(2 * Real.pi))) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have h2 := ((tendsto_treeWeight_mul.comp (hκ' i)).div hc2 one_ne_zero).mul
      ((hκ i).rpow_const (p := (-(5 / 2) : ℝ)) (Or.inl (hy i).ne'))
    have e : 1 / √(2 * Real.pi) / 1 * y i ^ (-(5 / 2) : ℝ) =
        y i ^ (-(5 / 2) : ℝ) / √(2 * Real.pi) := by ring
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [hn0, (hκ' i).eventually_ge_atTop 1] with n hn hκn
    have hk0 : (0 : ℝ) < κ n i := by exact_mod_cast hκn
    have hm0 : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have e2 : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (5 / 2 : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) * n := by
      rw [← Real.rpow_mul hn.le]
      nth_rewrite 3 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn]; norm_num
    simp only [Function.comp_apply, Pi.div_apply]
    rw [Real.rpow_neg (by positivity), Real.div_rpow hk0.le hm0.le, e2]
    have : (κ n i : ℝ) ^ (5 / 2 : ℝ) ≠ 0 := by positivity
    generalize 2 * ((N n : ℝ) / n) = c
    field_simp
  -- the exponent
  set b : ℕ → ℝ := fun n =>
    (|2 * ((N n : ℝ) / n) - 1| * (n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 *
        ((∑ i, (κ n i : ℝ)) / (n : ℝ) ^ (2 / 3 : ℝ)) +
      2 * (|2 * ((N n : ℝ) / n) - 1| * (n : ℝ) ^ (1 / 3 : ℝ)) *
        ((∑ i, (κ n i : ℝ)) / (n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 +
      3 * |2 * ((N n : ℝ) / n) - 1| * ((∑ i, (κ n i : ℝ)) / (n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 +
      C * ((∑ i, (κ n i : ℝ)) / (n : ℝ) ^ (2 / 3 : ℝ) * (1 / (n : ℝ) ^ (1 / 3 : ℝ)) +
        ((∑ i, (κ n i : ℝ)) / (n : ℝ) ^ (2 / 3 : ℝ)) ^ 4 * (1 / (n : ℝ) ^ (1 / 3 : ℝ))) with hb
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have h2 := (((hεq.pow 2).mul hv).add ((hεq.const_mul 2).mul (hv.pow 2))).add
      ((hε.const_mul 3).mul (hv.pow 3))
    have h3 := h2.add (((hv.mul hq1).add ((hv.pow 4).mul hq1)).const_mul C)
    have e : (0 : ℝ) ^ 2 * s + 2 * 0 * s ^ 2 + 3 * 0 * s ^ 3 + C * (s * 0 + s ^ 4 * 0) = 0 := by
      ring
    rwa [e] at h3
  have hL : Tendsto (fun n : ℕ => -((∑ i, (κ n i : ℝ)) / (n : ℝ) ^ (2 / 3 : ℝ)) ^ 3 / 6) atTop
      (𝓝 (-s ^ 3 / 6)) := ((hv.pow 3).neg).div_const 6
  refine tendsto_mul_exp_of_exists ?_ hb0 hL hP
  have hsmall : Tendsto (fun n : ℕ => (∑ i, (κ n i : ℝ)) / (n : ℝ) ^ (2 / 3 : ℝ) *
      (1 / (n : ℝ) ^ (1 / 3 : ℝ))) atTop (𝓝 0) := by simpa using hv.mul hq1
  filter_upwards [hn0, eventually_ge_atTop 32, eventually_all.2 fun i =>
    (hκ' i).eventually_ge_atTop 1, hε.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 18)),
    hsmall.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with n hn hn32 hκn hεn hvn
  have hn32' : (32 : ℝ) ≤ n := by exact_mod_cast hn32
  have hc := abs_le.1 hεn
  have hNn : (N n : ℝ) ≤ n := by
    have : (N n : ℝ) / n ≤ 1 := by linarith [hc.2]
    rwa [div_le_one hn] at this
  have haN : 1 / 4 * (n : ℝ) ≤ N n := by
    have : 1 / 4 ≤ (N n / n : ℝ) := by linarith [hc.1]
    rwa [le_div_iff₀ hn] at this
  have h32 : 32 * N n ≤ n ^ 2 := by
    have : N n ≤ n := by exact_mod_cast hNn
    nlinarith
  obtain ⟨q, hq0, e1, e2, e3⟩ := exists_cube_root hn
  have hv0 : 0 ≤ ∑ i, (κ n i : ℝ) := sum_nonneg fun i _ => (κ n i).cast_nonneg
  have h2v : 2 * (∑ i, (κ n i : ℝ)) ≤ 1 / 4 * n := by
    rw [e1, e2, div_mul_div_comm, mul_one, ← pow_succ, ← e3, div_le_iff₀ hn] at hvn
    linarith
  obtain ⟨t, ht, e⟩ := h₁ n (N n) (κ n) hκn haN (by linarith) h32 h2v
  have h2 := abs_exponent_add_le (c := N n / n) (n := n) hεn hn hv0
  refine ⟨-(alpha (N n / n) * ∑ i, (κ n i : ℝ)) +
    (3 / 2 - 1 / (2 * (N n / n)) - N n / n) * ((∑ i, (κ n i : ℝ)) ^ 2 / n) +
    (5 / 6 - 1 / (6 * (N n / n : ℝ) ^ 2) - 2 * (N n / n) / 3) *
      ((∑ i, (κ n i : ℝ)) ^ 3 / (n : ℝ) ^ 2) + t, ?_, ?_⟩
  · have h3 := (abs_add_le _ _).trans (add_le_add h2 ht)
    rw [hb]
    simp only
    rw [← sq_abs (2 * ((N n : ℝ) / n) - 1)] at h3
    rw [e1, e2]
    generalize ∑ i, (κ n i : ℝ) = v at *
    generalize |2 * ((N n : ℝ) / n) - 1| = ε at *
    generalize alpha (N n / n) = al at *
    generalize 3 / 2 - 1 / (2 * (N n / n)) - (N n : ℝ) / n = A at *
    generalize 5 / 6 - 1 / (6 * (N n / n : ℝ) ^ 2) - 2 * (N n / n) / 3 = B at *
    have g1 : v ^ 3 / (6 * (n : ℝ) ^ 2) = (v / q ^ 2) ^ 3 / 6 := by rw [e3]; field_simp
    have g2 : ε ^ 2 * v = (ε * q) ^ 2 * (v / q ^ 2) := by field_simp
    have g3 : 2 * ε * (v ^ 2 / n) = 2 * (ε * q) * (v / q ^ 2) ^ 2 := by rw [e3]; field_simp
    have g4 : v ^ 3 / (n : ℝ) ^ 2 = (v / q ^ 2) ^ 3 := by rw [e3]; field_simp
    have g5 : v / (n : ℝ) = v / q ^ 2 * (1 / q) := by rw [e3]; field_simp
    have g6 : v ^ 4 / (n : ℝ) ^ 3 = (v / q ^ 2) ^ 4 * (1 / q) := by rw [e3]; field_simp
    rw [g1, g2, g3, g4, g5, g6] at h3
    rw [g4]
    refine le_trans (le_of_eq ?_) h3
    congr 1
    ring
  · rw [e, prod_mul_distrib (f := fun _ => (n : ℝ) ^ (2 / 3 : ℝ)), prod_const, card_univ,
      Fintype.card_fin, mul_assoc]

/-! ### The binomial moments -/

/-- The binomial moments of the number of isolated trees of order at least `μ n^{2/3}` tend to
`criticalMoment r μ`. -/
theorem tendsto_mean_choose_treeCountFrom_aux {μ : ℝ} (hμ : 0 < μ) {N : ℕ → ℕ}
    (hN : (fun n => (N n : ℝ) - n / 2) =o[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) (r : ℕ) :
    Tendsto (fun n => mean n (N n) fun G =>
      ((treeCountFrom ⌈μ * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ G).choose r : ℝ)) atTop
      (𝓝 (criticalMoment r μ)) := by
  classical
  have hm : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := eventually_window 1 (η := 1) one_pos
  have hNc : ∀ᶠ n in atTop, N n ≤ n.choose 2 := by
    filter_upwards [eventually_ge_atTop n₀, hN.bound one_pos] with n hn h1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h1
    exact (hn₀ n (N n) hn h1).2.2.2.1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- the moment of order `0` is `1`
    have h1 : criticalMoment 0 μ = 1 := by
      have h2 : (Set.univ.pi fun _ : Fin 0 => Set.Ici μ) = Set.univ :=
        Set.eq_univ_of_forall fun y i _ => i.elim0
      rw [criticalMoment, h2, setIntegral_univ]
      simp only [univ_eq_empty, prod_empty, sum_empty, integral_const, smul_eq_mul]
      rw [Measure.real, volume_pi, Measure.pi_univ]
      simp
    rw [h1]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hNc] with n hn
    simp only [Nat.choose_zero_right, Nat.cast_one]
    rw [mean_const hn]
  -- the moment as an integral
  set S : ∀ n : ℕ, Finset (Fin r → ℕ) := fun n => Fintype.piFinset fun _ : Fin r =>
    Icc (max ⌈μ * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ 1) n with hS
  have hS1 : ∀ n, ∀ κ ∈ S n, ∀ i, 1 ≤ κ i := fun n κ hκ i =>
    (le_max_right _ _).trans (mem_Icc.1 (Fintype.mem_piFinset.1 hκ i)).1
  have hmom : ∀ᶠ n : ℕ in atTop, 1 / (r.factorial : ℝ) *
      ∫ y, stepFun (S n) (tupleMean n (N n)) ((n : ℝ) ^ (2 / 3 : ℝ)) y =
      mean n (N n) fun G => ((treeCountFrom ⌈μ * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ G).choose r : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [integral_stepFun _ _ (by positivity)]
    have h1 := mean_descFactorial_treeCountFrom (n := n) (N := N n)
      ⌈μ * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ r
    have h2 : ∑ κ ∈ S n, tupleMean n (N n) κ = mean n (N n) fun G =>
        ((treeCountFrom ⌈μ * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ G).descFactorial r : ℝ) := by
      rw [h1]; rfl
    rw [h2, ← mean_const_mul]
    refine mean_congr fun G _ => ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp
  refine Tendsto.congr' hmom ?_
  rw [criticalMoment]
  refine Tendsto.const_mul _ ?_
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ici)]
  -- dominated convergence
  obtain ⟨C, hC, hdom⟩ := abs_stepFun_tupleMean_le (r := r) hμ
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun n => aestronglyMeasurable_stepFun _ _ _) ?_
    (integrable_majorant r hμ C) ?_
  · filter_upwards [hdom, hNc] with n h1 h2
    exact Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact h1 (N n) h2 y
  · -- the points with a coordinate `μ` do not matter
    have hae : ∀ᵐ y : Fin r → ℝ, ∀ i, y i ≠ μ :=
      ae_all_iff.2 fun i =>
        Measure.ae_eval_ne (μ := fun _ : Fin r => (volume : Measure ℝ)) i μ
    filter_upwards [hae] with y hy
    by_cases hyμ : ∃ i, y i < μ
    · obtain ⟨i, hi⟩ := hyμ
      rw [Set.indicator_of_notMem fun h => not_le.2 hi (Set.mem_univ_pi.1 h i)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hm.eventually_ge_atTop (1 / (μ - y i)), eventually_gt_atTop 0] with n h1 hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hm0 : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
      rw [stepFun_eq (hS1 n) _ hm0, ite_eq_right]
      intro hmem
      have h2 := (mem_Icc.1 (Fintype.mem_piFinset.1 hmem i)).1
      have h3 : 1 ≤ ⌈y i * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ := (le_max_right _ _).trans h2
      have h4 : μ * (n : ℝ) ^ (2 / 3 : ℝ) ≤ ⌈y i * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ :=
        Nat.ceil_le.1 ((le_max_left _ _).trans h2)
      have h5 := Nat.ceil_lt_add_one (Nat.ceil_pos.1 h3).le
      rw [div_le_iff₀ (by linarith)] at h1
      linarith
    · push Not at hyμ
      have hy1 : ∀ i, μ < y i := fun i => lt_of_le_of_ne (hyμ i) (hy i).symm
      have hy0 : ∀ i, 0 < y i := fun i => hμ.trans (hy1 i)
      rw [Set.indicator_of_mem (Set.mem_univ_pi.2 fun i => hyμ i)]
      have hκ : ∀ i, Tendsto (fun n : ℕ => (⌈y i * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℝ) /
          (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 (y i)) := fun i =>
        (tendsto_nat_ceil_mul_div_atTop (hy0 i).le).comp hm
      refine (tendsto_mul_tupleMean hr hN
        (κ := fun n i => ⌈y i * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊) hy0 hκ).congr' ?_
      filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun i =>
        hq.eventually_ge_atTop (y i)] with n hn h1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hm0 : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
      rw [stepFun_eq (hS1 n) _ hm0, ite_eq_left]
      refine Fintype.mem_piFinset.2 fun i => mem_Icc.2 ⟨max_le (Nat.ceil_mono ?_) ?_, ?_⟩
      · exact mul_le_mul_of_nonneg_right (hyμ i) hm0.le
      · exact Nat.ceil_pos.2 (mul_pos (hy0 i) hm0)
      · obtain ⟨q, hq0, e1, e2, e3⟩ := exists_cube_root hn0
        have h2 := h1 i
        rw [Nat.ceil_le, e2]
        rw [e1] at h2
        calc y i * q ^ 2 ≤ q * q ^ 2 := by gcongr
          _ = (n : ℝ) := by rw [e3]; ring

end Erdos1960
