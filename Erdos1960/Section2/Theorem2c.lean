module

public import Erdos1960.Introduction.Thresholds
public import Erdos1960.Section2.Lemma1
public import Erdos1960.Model.Evolution
public import Erdos1960.Section2.Connected
public import Erdos1960.Section2.Moments

/-! # Section 2: Theorem 2c, and the connectedness of the random graph

At the second threshold of the trees of order `k`, their number is again asymptotically Poisson. For
`k = 1` this gives the limit distribution (6) of the paper [7] for the connectedness of the random
graph. -/

@[expose] public section

namespace Erdos1960

open Filter Topology

variable {k : ℕ}

/-! ### The mean number of isolated trees under the condition (2.31) -/

/-- The condition (2.31) as an asymptotic formula for `N / (n log n)`, and the orders of magnitude
that it gives. -/
private theorem condition2_31_orders (hk : 1 ≤ k) {y : ℝ} {N : ℕ → ℕ} (hN : Condition2_31 k y N) :
    Tendsto (fun n : ℕ => (N n / n : ℝ) / Real.log n) atTop (𝓝 (1 / (2 * k))) ∧
      Tendsto N atTop atTop ∧ Tendsto (fun n => (N n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) ∧
        Tendsto (fun n => (N n : ℝ) ^ 2 / (n : ℝ) ^ 3) atTop (𝓝 0) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hcast
  have hLL : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hLinv : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) := hL.inv_tendsto_atTop
  have hLn : ∀ j : ℕ, Tendsto (fun n : ℕ => Real.log n ^ j / n) atTop (𝓝 0) := fun j =>
    (Real.isLittleO_pow_log_id_atTop (n := j)).tendsto_div_nhds_zero.comp hcast
  have h1 : Tendsto (fun n : ℕ => (N n / n : ℝ) / Real.log n) atTop (𝓝 (1 / (2 * k))) := by
    have h := (((hLL.const_mul ((k - 1 : ℝ) / (2 * k))).add (hN.mul hLinv)).const_add
      (1 / (2 * k) : ℝ))
    simp only [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn0
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn0
    field_simp
    ring
  have h2 : Tendsto (fun n => (N n : ℝ) / n) atTop atTop := by
    refine (h1.pos_mul_atTop (by positivity) hL).congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    field_simp
  refine ⟨h1, ?_, ?_, ?_⟩
  · refine (tendsto_natCast_atTop_iff (R := ℝ)).1 (tendsto_atTop_mono' _ ?_ h2)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hn)
  · have := h1.mul (hLn 1)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn0
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn0
    field_simp
  · have := (h1.pow 2).mul (hLn 2)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn0
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn0
    field_simp

/-- Under the condition (2.31), `M_{n,N}` tends to `e^{-2ky} / (k · k!)`. -/
private theorem tendsto_treeMean_2c (hk : 1 ≤ k) {y : ℝ} {N : ℕ → ℕ} (hN : Condition2_31 k y N) :
    Tendsto (fun n => treeMean k n (N n)) atTop
      (𝓝 (Real.exp (-2 * k * y) / (k * k.factorial))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨h1, -, -, -⟩ := condition2_31_orders hk hN
  have h2 := (((h1.const_mul 2).pow (k - 1)).mul ((Real.continuous_exp.tendsto _).comp
    (hN.const_mul (-2 * k : ℝ)))).const_mul ((k : ℝ) ^ (k - 2) / k.factorial)
  have e : (k : ℝ) ^ (k - 2) / k.factorial * ((2 * (1 / (2 * k))) ^ (k - 1) *
      Real.exp (-2 * k * y)) = Real.exp (-2 * k * y) / (k * k.factorial) := by
    have h3 : (k : ℝ) ^ (k - 2) * (2 * (1 / (2 * k)) : ℝ) ^ (k - 1) = 1 / k := by
      rw [show (2 * (1 / (2 * k)) : ℝ) = 1 / k by field_simp]
      rcases hk.eq_or_lt with rfl | hk2
      · simp
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk2
        rw [show 1 + 1 + j - 2 = j by omega, show 1 + 1 + j - 1 = j + 1 by omega, div_pow, one_pow,
          pow_succ]
        field_simp
    calc _ = ((k : ℝ) ^ (k - 2) * (2 * (1 / (2 * k)) : ℝ) ^ (k - 1)) *
          Real.exp (-2 * k * y) / k.factorial := by ring
      _ = _ := by rw [h3]; field_simp
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn0
  have h4 : Real.exp (-(k * (2 * N n / n))) = 1 / (n * Real.log n ^ (k - 1)) *
      Real.exp (-2 * k * ((N n - 1 / (2 * k) * n * Real.log n -
        (k - 1 : ℝ) / (2 * k) * n * Real.log (Real.log n)) / n)) := by
    have h5 : (n : ℝ) * Real.log n ^ (k - 1) =
        Real.exp (Real.log n + ((k - 1 : ℕ) : ℝ) * Real.log (Real.log n)) := by
      rw [Real.exp_add, Real.exp_log hn0, Real.exp_natCast_mul, Real.exp_log hn]
    rw [h5, one_div, ← Real.exp_neg, ← Real.exp_add, Nat.cast_sub hk]
    congr 1
    push_cast
    field_simp
    ring
  simp only [Function.comp]
  rw [treeMean, m, h4, ← mul_div_assoc 2, div_pow, show 2 * ((N n : ℝ) / n) = 2 * N n / n by ring]
  field_simp

/-- **Theorem 2c** (`thm:2c:mean`), the first step of its proof: the mean value of `τ_k` tends to
`λ`. -/
theorem tendsto_mean_treeCount_2c (hk : 1 ≤ k) {y : ℝ} {N : ℕ → ℕ} (hN : Condition2_31 k y N) :
    Tendsto (fun n => mean n (N n) fun G => (treeCount k G : ℝ)) atTop
      (𝓝 (Real.exp (-2 * k * y) / (k * k.factorial))) := by
  obtain ⟨-, h1, h2, h3⟩ := condition2_31_orders hk hN
  simpa using tendsto_mean_choose_treeCount hk (admissible_of_tendsto_div_sq h2) h1 h3
    (tendsto_treeMean_2c hk hN) 1

/-- **Theorem 2c** (`thm:2c:moments`), the second step of its proof: the binomial moments of `τ_k`
tend to `λ^r / r!`. -/
theorem tendsto_mean_choose_treeCount_2c (hk : 1 ≤ k) {y : ℝ} {N : ℕ → ℕ}
    (hN : Condition2_31 k y N) {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n => mean n (N n) fun G => ((treeCount k G).choose r : ℝ)) atTop
      (𝓝 ((Real.exp (-2 * k * y) / (k * k.factorial)) ^ r / r.factorial)) := by
  obtain ⟨-, h1, h2, h3⟩ := condition2_31_orders hk hN
  have hadm := admissible_of_tendsto_div_sq h2
  rcases hr.eq_or_lt with rfl | _
  · simpa using tendsto_mean_treeCount_2c hk hN
  · exact tendsto_mean_choose_treeCount hk hadm h1 h3 (tendsto_treeMean_2c hk hN) r

/-- **Theorem 2c** (`thm:2c`). Under the condition (2.31), the distribution of the number `τ_k` of
isolated trees of order `k` in `Γ_{n,N(n)}` tends to the Poisson distribution with mean value
`λ = e^{-2ky} / (k · k!)`. -/
theorem theorem2c (hk : 1 ≤ k) {y : ℝ} {N : ℕ → ℕ} (hN : Condition2_31 k y N) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => treeCount k G = j) atTop
      (𝓝 ((Real.exp (-2 * k * y) / (k * k.factorial)) ^ j *
        Real.exp (-(Real.exp (-2 * k * y) / (k * k.factorial))) / j.factorial)) := by
  have hadm := admissible_of_tendsto_div_sq (condition2_31_orders hk hN).2.2.1
  exact tendsto_prob_poisson_of_uniform hadm (fun _ => treeCount k) (by positivity)
    (tendstoUniformlyOn_mean_choose_treeCount hk hadm (tendsto_treeMean_2c hk hN) fun _ hr =>
      tendsto_mean_choose_treeCount_2c hk hN hr) j

/-! ### The connectedness of the random graph -/

/-- **(6)** (`eq:6`), the theorem of [7]. If `N(n) = (1/2) n log n + yn + o(n)`, the probability
that the random graph is connected tends to `e^{-e^{-2y}}`. -/
theorem equation6 {y : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto (fun n : ℕ => (N n - 1 / 2 * n * Real.log n) / n) atTop (𝓝 y)) :
    Tendsto (fun n => prob n (N n) SimpleGraph.Connected) atTop
      (𝓝 (Real.exp (-Real.exp (-2 * y)))) := by
  have h31 : Condition2_31 1 y N := by
    refine hN.congr fun n => ?_
    simp
  have hadm := admissible_of_tendsto_div_sq (condition2_31_orders le_rfl h31).2.2.1
  -- the probability that there is no isolated point
  have h1 := theorem2c le_rfl h31 0
  have e : (Real.exp (-2 * (1 : ℕ) * y) / ((1 : ℕ) * (1 : ℕ).factorial)) ^ 0 *
      Real.exp (-(Real.exp (-2 * (1 : ℕ) * y) / ((1 : ℕ) * (1 : ℕ).factorial))) /
        (0 : ℕ).factorial = Real.exp (-Real.exp (-2 * y)) := by simp
  rw [e] at h1
  have h2 : Tendsto (fun n => prob n (N n) (fun G => treeCount 1 G = 0) -
      prob n (N n) SimpleGraph.Connected) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_prob_exists_component hadm hN)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      rw [sub_nonneg]
      exact prob_mono fun G _ h => treeCount_one_of_connected hn h
    · filter_upwards [eventually_ge_atTop 2] with n hn
      rw [sub_le_iff_le_add']
      refine (prob_mono fun G _ h => ?_).trans (prob_or_le _ _)
      by_cases hc : G.Connected
      · exact Or.inl hc
      · exact Or.inr (exists_component_of_not_connected hn h hc)
  simpa using h1.sub h2

/-- For every real number `y` there are numbers of edges `N(n) = (1/2) n log n + yn + o(n)`. -/
private theorem exists_edges (y : ℝ) : ∃ N : ℕ → ℕ,
    Tendsto (fun n : ℕ => (N n - 1 / 2 * n * Real.log n) / n) atTop (𝓝 y) := by
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨fun n => ⌊1 / 2 * n * Real.log n + y * n⌋₊, ?_⟩
  have h1 : Tendsto (fun n : ℕ => y - (n : ℝ)⁻¹) atTop (𝓝 y) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn0, sub_mul, inv_mul_cancel₀ hn0.ne']
    linarith [Nat.sub_one_lt_floor (1 / 2 * n * Real.log n + y * n)]
  · filter_upwards [eventually_gt_atTop 0, hL.eventually_ge_atTop (-2 * y)] with n hn hn'
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn0]
    have := Nat.floor_le (a := 1 / 2 * n * Real.log n + y * n) (by nlinarith)
    linarith

/-- **Introduction** (`eq:6:sharp`), the theorem of [7]. The pair `(1/2) n log n`, `n` is a pair of
sharp threshold functions of the property that the graph is connected, and the sharp-threshold
distribution function is `e^{-e^{-2y}}`. -/
theorem isRegularSharpThreshold_connected :
    IsRegularSharpThreshold (fun n (G : SimpleGraph (Fin n)) => G.Connected)
      (fun n => 1 / 2 * n * Real.log n) (fun n => n) fun y => Real.exp (-Real.exp (-2 * y)) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hcast
  have hconn : ∀ n (G H : SimpleGraph (Fin n)), G ≤ H → G.Connected → H.Connected :=
    fun n G H h hG => hG.mono h
  have hzero : Tendsto (fun y : ℝ => Real.exp (-Real.exp (-2 * y))) atBot (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg (by norm_num)))
  have hone : Tendsto (fun y : ℝ => Real.exp (-Real.exp (-2 * y))) atTop (𝓝 1) := by
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).neg
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp h
  have hadm : ∀ {y : ℝ} {N : ℕ → ℕ}, Tendsto (fun n : ℕ =>
      (N n - 1 / 2 * n * Real.log n) / n) atTop (𝓝 y) → Admissible N := fun {y N} hN => by
    have h31 : Condition2_31 1 y N := by
      refine hN.congr fun n => ?_
      simp
    exact admissible_of_tendsto_div_sq (condition2_31_orders le_rfl h31).2.2.1
  refine
    { monotone₁ := fun a b hab => ?_
      monotone₂ := Nat.mono_cast
      tendsto₁ := ?_
      tendsto₂ := hcast
      ratio := ?_
      zero := fun N hN hlim => ?_
      one := fun N hN hlim => ?_
      monotone := fun a b hab => ?_
      tendsto_zero := hzero
      tendsto_one := hone
      limit := fun y _ N _ hN => equation6 hN }
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · have : 0 ≤ Real.log b := Real.log_natCast_nonneg b
      simp only [Nat.cast_zero, mul_zero, zero_mul]
      positivity
    · have h1 : (0 : ℝ) < a := by exact_mod_cast ha
      have h2 : (a : ℝ) ≤ b := by exact_mod_cast hab
      have h3 : 0 ≤ Real.log a := Real.log_natCast_nonneg a
      have h4 : Real.log a ≤ Real.log b := Real.log_le_log h1 h2
      simp only
      gcongr
  · exact (hcast.const_mul_atTop one_half_pos).atTop_mul_atTop₀ hL
  · refine ((hL.inv_tendsto_atTop).const_mul 2).congr' ?_ |>.trans (by simp)
    filter_upwards [hL.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn0
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn0
    simp only [Pi.inv_apply]
    field_simp
  · -- far below the threshold there are fewer edges than for every `y`
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (prob_nonneg _),
      fun a ha => ?_⟩
    obtain ⟨y, hy⟩ := (hzero.eventually_lt_const ha).exists
    obtain ⟨N', hN'⟩ := exists_edges y
    filter_upwards [(equation6 hN').eventually_lt_const hy, hadm hN',
      hlim.eventually_le_atBot (y - 1), hN'.eventually_const_le (sub_one_lt y),
      eventually_gt_atTop 0] with n h1 h2 h3 h4 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h5 : N n ≤ N' n := by
      have h6 := (div_le_div_iff_of_pos_right hn0).1 (h3.trans h4)
      have : (N n : ℝ) ≤ N' n := by linarith
      exact_mod_cast this
    exact (prob_mono_edges h5 h2 (hconn n)).trans_lt h1
  · -- far above the threshold there are more edges than for every `y`
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n =>
      (prob_le_one _).trans_lt ha⟩
    obtain ⟨y, hy⟩ := (hone.eventually_const_lt ha).exists
    obtain ⟨N', hN'⟩ := exists_edges y
    filter_upwards [(equation6 hN').eventually_const_lt hy, hN,
      hlim.eventually_ge_atTop (y + 1), hN'.eventually_le_const (lt_add_one y),
      eventually_gt_atTop 0] with n h1 h2 h3 h4 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h5 : N' n ≤ N n := by
      have h6 := (div_le_div_iff_of_pos_right hn0).1 (h4.trans h3)
      have : (N' n : ℝ) ≤ N n := by linarith
      exact_mod_cast this
    exact h1.trans_le (prob_mono_edges h5 h2 (hconn n))
  · have : Real.exp (-2 * b) ≤ Real.exp (-2 * a) := Real.exp_le_exp.2 (by linarith)
    exact Real.exp_le_exp.2 (by linarith)

end Erdos1960
