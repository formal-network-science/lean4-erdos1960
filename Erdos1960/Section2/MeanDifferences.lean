module

public import Erdos1960.Section2.MeanApproximation
public import Erdos1960.Section2.MomentRecursion

/-! # Section 2: the finite differences of the mean number of isolated trees

The bounds in the disc of `Erdos1960.treeDisc` give the finite differences of the mean number of
isolated trees of order `k`, when trees of order `k` are taken away one after the other. With the
recursion of the central moments they give the limits of the normalized central moments. The
derivative of (2.22) in the direction `(-k, -(k-1))` is `s_k(2N / n)² - 1`: this gives the factor
`s_k²` of the variance. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset Metric
open scoped fwdDiff

variable {k : ℕ} {N : ℕ → ℕ} {l : Filter ℕ}

/-! ### Bounds for the function `n m_k(2N / n)` -/

/-- `t^a e^{-kt} ≤ a!`, for `k ≥ 1` and `t ≥ 0`. -/
theorem pow_mul_exp_neg_le (a : ℕ) {k t : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ t) :
    t ^ a * Real.exp (-(k * t)) ≤ a.factorial := by
  have h1 := Real.pow_div_factorial_le_exp t ht a
  have h2 : Real.exp t ≤ Real.exp (k * t) := Real.exp_le_exp.2 (by nlinarith)
  rw [div_le_iff₀ (by positivity)] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h3 : (0 : ℝ) < a.factorial := by positivity
  nlinarith

/-- `M_{n,N}` is not negative. -/
theorem treeMean_nonneg (k n N : ℕ) : 0 ≤ treeMean k n N := by
  unfold treeMean m; positivity

/-- `M_{n,N}` times the relative error of the approximation is bounded. -/
theorem exists_treeMean_mul_treeError_le (hk : 1 ≤ k) (N : ℕ → ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 0 < n → treeMean k n (N n) * treeError k N n ≤ C := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set κ : ℝ := (k : ℝ) ^ (k - 2) / k.factorial with hκ
  have hκ0 : 0 ≤ κ := by positivity
  refine ⟨κ * (2 * (k - 1 : ℕ) * (k - 1 - 1).factorial + (k - 1).factorial +
    (k - 1 + 1).factorial + (k - 1 + 2).factorial), by positivity, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := 2 * N n / n with ht
  have ht0 : 0 ≤ t := by positivity
  have hNt : (N n : ℝ) = t * n / 2 := by rw [ht]; field_simp
  have h1 : treeMean k n (N n) = n * (κ * (t ^ (k - 1) * Real.exp (-(k * t)))) := by
    rw [treeMean, m, ← ht, hκ]; ring
  have ha := pow_mul_exp_neg_le (k - 1) hk' ht0
  have hb := pow_mul_exp_neg_le (k - 1 + 1) hk' ht0
  have hc := pow_mul_exp_neg_le (k - 1 + 2) hk' ht0
  have hd := pow_mul_exp_neg_le (k - 1 - 1) hk' ht0
  set E := Real.exp (-(k * t)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h2 : treeMean k n (N n) * (((k - 1 : ℕ) : ℝ) / N n) ≤
      κ * (2 * (k - 1 : ℕ) * (k - 1 - 1).factorial) := by
    rcases Nat.eq_zero_or_pos (k - 1) with h | h
    · rw [h]; simp
    rcases eq_or_lt_of_le ht0 with h0 | h0
    · have : (N n : ℝ) = 0 := by rw [hNt, ← h0]; ring
      rw [this, div_zero, mul_zero]; positivity
    · have h3 : t ^ (k - 1) = t ^ (k - 1 - 1) * t := by
        rw [← pow_succ, Nat.sub_add_cancel h]
      rw [h1, hNt, h3]
      calc (n : ℝ) * (κ * (t ^ (k - 1 - 1) * t * E)) * (((k - 1 : ℕ) : ℝ) / (t * n / 2))
          = κ * (2 * (k - 1 : ℕ) * (t ^ (k - 1 - 1) * E)) := by field_simp
        _ ≤ _ := by gcongr
  have h4 : treeMean k n (N n) * pointError N n = κ * (t ^ (k - 1) * E +
      t ^ (k - 1 + 1) * E / 2 + t ^ (k - 1 + 2) * E / 4) := by
    rw [h1, pointError, hNt]
    field_simp
    ring
  have h5 : 0 ≤ t ^ (k - 1 + 1) * E := by positivity
  have h6 : 0 ≤ t ^ (k - 1 + 2) * E := by positivity
  have h7 : κ * (t ^ (k - 1) * E + t ^ (k - 1 + 1) * E / 2 + t ^ (k - 1 + 2) * E / 4) ≤
      κ * ((k - 1).factorial + (k - 1 + 1).factorial + (k - 1 + 2).factorial) :=
    mul_le_mul_of_nonneg_left (by linarith) hκ0
  rw [treeError, mul_add, h4]
  linarith

/-- `M_{n,N}` times the relative error of (2.18) is bounded. -/
theorem TreeRegime.isBigO_treeMean_mul_treeError (H : TreeRegime k N l) :
    (fun n => treeMean k n (N n) * treeError k N n) =O[l] fun _ => (1 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := exists_treeMean_mul_treeError_le H.pos N
  refine IsBigO.of_bound C ?_
  filter_upwards [H.eventually_pos] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (treeMean_nonneg _ _ _) (treeError_nonneg _ _ _)),
    norm_one, mul_one]
  exact hC n (by exact_mod_cast hn)

/-- The scale `η` is at most the relative error. -/
theorem treeScale_le_treeError (k : ℕ) (N : ℕ → ℕ) (n : ℕ) : treeScale k N n ≤ treeError k N n := by
  have h : 0 ≤ (N n : ℝ) ^ 2 / (n : ℝ) ^ 3 := by positivity
  unfold treeScale treeError pointError
  linarith

/-- The scale `η` is not negative. -/
theorem treeScale_nonneg (k : ℕ) (N : ℕ → ℕ) (n : ℕ) : 0 ≤ treeScale k N n := by
  unfold treeScale; positivity

/-- `M_{n,N}` is `O(1/η)`. -/
theorem TreeRegime.isBigO_treeMean_mul_treeScale (H : TreeRegime k N l) :
    (fun n => treeMean k n (N n) * treeScale k N n) =O[l] fun _ => (1 : ℝ) := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)).trans
    H.isBigO_treeMean_mul_treeError
  have h1 := treeMean_nonneg k n (N n)
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg h1 (treeScale_nonneg _ _ _)),
    Real.norm_of_nonneg (mul_nonneg h1 (treeError_nonneg _ _ _))]
  exact mul_le_mul_of_nonneg_left (treeScale_le_treeError k N n) h1

/-- In the disc, the function (2.22) is bounded by a multiple of its value at the centre. -/
theorem TreeRegime.isBigO_treeMeanExt (H : TreeRegime k N l) :
    (fun p : ℕ × ℂ => treeMeanExt k p.1 (N p.1) p.2) =O[treeDisc k N l]
      fun p => treeMean k p.1 (N p.1) := by
  have h1 : (fun p : ℕ × ℂ => 2 * edgesExt k (N p.1) p.2 / pointsExt k p.1 p.2)
      =O[treeDisc k N l] fun p => 2 * (N p.1 : ℝ) / p.1 := by
    refine ((H.isBigO_edges.mul H.isBigO_inv_points).const_mul_left 2).trans_le ?_ |>.congr_left ?_
    · intro p
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_one_div]
      gcongr
      linarith [(Nat.cast_nonneg (N p.1) : (0 : ℝ) ≤ N p.1)]
    · intro p; ring
  have h2 : (fun p : ℕ × ℂ => Complex.exp (-(k * (2 * edgesExt k (N p.1) p.2 /
      pointsExt k p.1 p.2)))) =O[treeDisc k N l]
        fun p => Real.exp (-(k * (2 * N p.1 / p.1))) := by
    refine IsBigO.of_bound (Real.exp (k * (k + 1))) ?_
    filter_upwards [H.eventually_disc, H.eventually_points] with p h3 h4
    obtain ⟨hn, hz1, hz2, hz3⟩ := h3
    set P := pointsExt k p.1 p.2 with hP
    set Q := edgesExt k (N p.1) p.2 with hQ
    have hP0 : P ≠ 0 := by rw [← norm_pos_iff]; linarith [h4.1]
    have hn0 : (p.1 : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have h5 : 2 * (N p.1 : ℂ) / p.1 - 2 * Q / P =
        2 * p.2 * ((k - 1 : ℕ) * p.1 - k * N p.1) / (p.1 * P) := by
      rw [div_sub_div _ _ hn0 hP0, hP, hQ, pointsExt, edgesExt]
      ring
    have hk1 : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    have h6 : ‖2 * (N p.1 : ℂ) / p.1 - 2 * Q / P‖ ≤ k + 1 := by
      have h7 : ‖((k - 1 : ℕ) : ℂ) * p.1 - k * N p.1‖ ≤ k * p.1 + k * N p.1 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
          Complex.norm_natCast]
        gcongr
      rw [h5, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast,
        div_le_iff₀ (mul_pos hn (norm_pos_iff.2 hP0))]
      have h8 : (p.1 : ℝ) * (p.1 * (7 / 8)) ≤ p.1 * ‖P‖ := by gcongr; exact h4.1
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h10 := sq_nonneg (p.1 : ℝ)
      have h11 := mul_nonneg hk0 (sq_nonneg (p.1 : ℝ))
      calc 2 * ‖p.2‖ * ‖((k - 1 : ℕ) : ℂ) * p.1 - k * N p.1‖
          ≤ 2 * ‖p.2‖ * (k * p.1 + k * N p.1) := by gcongr
        _ = 2 * (k * ‖p.2‖) * p.1 + 2 * k * (‖p.2‖ * N p.1) := by ring
        _ ≤ 2 * (p.1 / 8) * p.1 + 2 * k * ((p.1 : ℝ) ^ 2 / 8) := by gcongr
        _ ≤ (k + 1) * (p.1 * (p.1 * (7 / 8))) := by nlinarith [h10, h11]
        _ ≤ (k + 1) * (p.1 * ‖P‖) := by gcongr
    have h9 : -(k * (2 * Q / P)) = ((-(k * (2 * N p.1 / p.1)) : ℝ) : ℂ) +
        k * (2 * (N p.1 : ℂ) / p.1 - 2 * Q / P) := by push_cast; ring
    rw [h9, Complex.exp_add, norm_mul, mul_comm, ← Complex.ofReal_exp, Complex.norm_real]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, Complex.norm_natCast]
    gcongr
  have h3 := H.isBigO_points.mul ((((h1.pow (k - 1)).const_mul_left ((k : ℂ) ^ (k - 2))).mul
    h2).const_mul_left ((k.factorial : ℂ)⁻¹))
  refine (h3.congr_left fun p => ?_).trans (IsBigO.of_bound (k.factorial / (k : ℝ) ^ (k - 2))
    (Eventually.of_forall fun p => ?_))
  · unfold treeMeanExt; ring
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (treeMean_nonneg _ _ _),
      treeMean, m]
    have hk0 : (k : ℝ) ^ (k - 2) ≠ 0 := by
      have : (0 : ℝ) < k := by exact_mod_cast H.pos
      positivity
    have hk1 : ((k.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    apply le_of_eq
    field_simp

/-! ### The functions are analytic -/

/-- The function of (2.22) is analytic in the disc. -/
theorem TreeRegime.differentiableOn_treeMeanExt (H : TreeRegime k N l) : ∀ᶠ n in l,
    DifferentiableOn ℂ (treeMeanExt k n (N n)) (ball 0 (1 / (8 * k) / treeScale k N n)) := by
  have h := H.points_ne_zero
  rw [treeDisc, eventually_discFilter] at h
  filter_upwards [h] with n h z hz
  have h1 := h z hz
  unfold treeMeanExt
  unfold pointsExt edgesExt at *
  refine DifferentiableAt.differentiableWithinAt ?_
  fun_prop (disch := assumption)

/-- The extension of the mean number of isolated trees is analytic in the disc. -/
theorem TreeRegime.differentiableOn_meanExt (H : TreeRegime k N l) (J : ℕ) : ∀ᶠ n in l,
    DifferentiableOn ℂ (meanExt k n (N n) J) (ball 0 (1 / (8 * k) / treeScale k N n)) := by
  have h : ∀ᶠ p in treeDisc k N l, ∀ i ∈ range (k - 1),
      pointsExt k p.1 p.2 * (pointsExt k p.1 p.2 - 1) / 2 -
        (edgesExt k (N p.1) p.2 - (k - 1 : ℕ) + i) ≠ 0 := by
    refine (eventually_all_finset _).2 fun i _ => ?_
    have h1 := H.tendsto_pairDisc (u := fun p => edgesExt k (N p.1) p.2 - (k - 1 : ℕ) + i) (by
      filter_upwards [H.eventually_edges, H.tendsto_fst.eventually
        (H.eventually_edges_lt (k - 1 + i))] with p h2 h3
      push_cast at h3
      have : (0 : ℝ) ≤ N p.1 := Nat.cast_nonneg _
      refine (norm_add_le _ _).trans_lt ?_
      have h4 := norm_sub_le (edgesExt k (N p.1) p.2) ((k - 1 : ℕ) : ℂ)
      rw [Complex.norm_natCast] at h4 ⊢
      linarith [h2.2])
    filter_upwards [h1.eventually H.eventually_slitPlane] with p h2 using h2.1
  rw [treeDisc, eventually_discFilter] at h
  filter_upwards [h, H.differentiableOn_logSum J] with n h hd z hz
  have h1 := h z hz
  unfold meanExt
  refine DifferentiableWithinAt.mul (DifferentiableWithinAt.div ?_ ?_ ?_) (hd z hz).cexp
  · unfold pointsExt edgesExt
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  · unfold pointsExt edgesExt
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  · exact prod_ne_zero_iff.2 h1

/-! ### The finite differences -/

/-- The mean numbers (2.22) when `j` trees are taken away. -/
noncomputable def treeMeanSeq (k n N j : ℕ) : ℝ := treeMean k (n - k * j) (N - (k - 1) * j)

/-- The differences of the values at the integers of a function that is analytic and bounded by `A`
in the disc are of the order `A η^m`. -/
theorem TreeRegime.diffOrder_of_disc (H : TreeRegime k N l) {A : ℕ → ℝ} {g : ℕ → ℕ → ℝ}
    (h : ∀ J : ℕ, ∃ G : ℕ → ℂ → ℂ,
      (∀ᶠ n in l, DifferentiableOn ℂ (G n) (ball 0 (1 / (8 * k) / treeScale k N n))) ∧
      ((fun p => G p.1 p.2) =O[treeDisc k N l] fun p => A p.1) ∧
      ∀ j ≤ J, ∀ᶠ n in l, G n j = (g n j : ℂ)) : DiffOrder l (treeScale k N) A g :=
  diffOrder_of_analytic (by have := H.pos; positivity) H.eventually_treeScale_pos
    H.tendsto_treeScale h

/-- At the integers, the function of (2.22) has the values of the sequence. -/
theorem TreeRegime.treeMeanExt_eq (H : TreeRegime k N l) (j : ℕ) :
    ∀ᶠ n in l, treeMeanExt k n (N n) j = (treeMeanSeq k n (N n) j : ℂ) := by
  filter_upwards [H.eventually_le_choose j] with n hn
  rw [treeMeanExt_natCast hn.1 hn.2.1, treeMeanSeq]

/-- The differences of the values of (2.22), when trees are taken away. -/
theorem TreeRegime.diffOrder_treeMeanSeq (H : TreeRegime k N l) :
    DiffOrder l (treeScale k N) (fun n => treeMean k n (N n)) fun n => treeMeanSeq k n (N n) :=
  H.diffOrder_of_disc fun _ => ⟨fun n => treeMeanExt k n (N n), H.differentiableOn_treeMeanExt,
    H.isBigO_treeMeanExt, fun j _ => H.treeMeanExt_eq j⟩

/-- The exact mean values differ from (2.22) by a bounded function with small finite
differences. -/
theorem TreeRegime.diffOrder_treeMu_sub (H : TreeRegime k N l) :
    DiffOrder l (treeScale k N) (fun _ => 1)
      fun n j => treeMu k n (N n) j - treeMeanSeq k n (N n) j := by
  refine H.diffOrder_of_disc fun J =>
    ⟨fun n z => meanExt k n (N n) J z - treeMeanExt k n (N n) z, ?_, ?_, fun j hj => ?_⟩
  · filter_upwards [H.differentiableOn_treeMeanExt, H.differentiableOn_meanExt J] with n h1 h2
    exact h2.sub h1
  · obtain ⟨R, hR, h1⟩ := H.exists_meanExt_eq J
    have h2 := (H.isBigO_treeMeanExt.mul hR).trans
      (H.isBigO_treeMean_mul_treeError.comp_tendsto H.tendsto_fst)
    refine h2.congr' ?_ EventuallyEq.rfl
    filter_upwards [h1] with p hp
    rw [hp]; ring
  · filter_upwards [H.treeMeanExt_eq j, H.meanExt_natCast hj] with n h1 h2
    rw [h1, h2]; push_cast; rfl

/-- The differences of the mean numbers of isolated trees, when trees are taken away. -/
theorem TreeRegime.diffOrder_treeMu (H : TreeRegime k N l)
    (hM : Tendsto (fun n => treeMean k n (N n)) l atTop) :
    DiffOrder l (treeScale k N) (fun n => treeMean k n (N n)) fun n => treeMu k n (N n) := by
  refine ((H.diffOrder_treeMu_sub.mono ?_).add H.diffOrder_treeMeanSeq).congr fun j =>
    Eventually.of_forall fun n => by ring
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hM.eventually_ge_atTop 1] with n hn
  rw [norm_one, one_mul]
  exact hn.trans (le_abs_self _)

/-! ### The derivative of (2.22) and the variance -/

/-- The derivative of `n m_k(2N / n)` in the direction `(-k, -(k-1))` is `s_k(2N / n)² - 1`. -/
theorem hasDerivAt_treeMeanExt (hk : 1 ≤ k) {n N : ℕ} (hn : 0 < n) (hN : 0 < N) :
    HasDerivAt (treeMeanExt k n N) ((varianceRatio k (2 * N / n) - 1 : ℝ) : ℂ) 0 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : HasDerivAt (pointsExt k n) (-(k : ℂ)) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_mul (k : ℂ)).const_sub (n : ℂ)
    rw [mul_one] at this
    exact this
  have h2 : HasDerivAt (edgesExt k N) (-((k - 1 : ℕ) : ℂ)) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_mul ((k - 1 : ℕ) : ℂ)).const_sub (N : ℂ)
    rw [mul_one] at this
    exact this
  have hP0 : pointsExt k n 0 = n := by simp [pointsExt]
  have hQ0 : edgesExt k N 0 = N := by simp [edgesExt]
  have h3 := (h2.const_mul 2).div h1 (by rw [hP0]; exact hn0)
  have h4 := h3.fun_pow (k - 1)
  have h5 := ((h3.const_mul (k : ℂ)).fun_neg).cexp
  have h6 := h1.mul (((h4.const_mul ((k : ℂ) ^ (k - 2))).mul h5).div_const (k.factorial : ℂ))
  refine h6.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.div_apply, hP0, hQ0, varianceRatio, m]
  push_cast
  have hfac : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  generalize Complex.exp (-(k * (2 * N / n))) = E
  generalize ((k.factorial : ℕ) : ℂ) = f at hfac ⊢
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
  rcases e with _ | e
  · simp
    field_simp
    ring
  · rw [show 1 + (e + 1) - 1 = e + 1 by omega, show 1 + (e + 1) - 2 = e by omega,
      show e + 1 - 1 = e by omega]
    push_cast
    generalize (1 + ((e : ℂ) + 1)) ^ e = κ
    have hs : (2 * (N : ℂ) / n) ^ (e + 1) = (2 * (N : ℂ) / n) ^ e * (2 * N / n) := pow_succ _ _
    rw [hs]
    generalize (2 * (N : ℂ) / n) ^ e = T
    field_simp
    ring

/-- The first difference of (2.22) is its derivative `s_k(2N / n)² - 1`, up to `O(η)`. -/
theorem TreeRegime.isBigO_treeMeanSeq_step (H : TreeRegime k N l) (hN : ∀ᶠ n in l, 0 < N n) :
    (fun n => treeMeanSeq k n (N n) 1 - treeMeanSeq k n (N n) 0 -
      (varianceRatio k (2 * N n / n) - 1)) =O[l] treeScale k N := by
  obtain ⟨C, hC0, hC⟩ := H.isBigO_treeMeanExt.exists_nonneg
  have hb := hC.bound
  rw [treeDisc, eventually_discFilter] at hb
  have hk : (0 : ℝ) < k := by exact_mod_cast H.pos
  have h1 : (fun n => treeMeanSeq k n (N n) 1 - treeMeanSeq k n (N n) 0 -
      (varianceRatio k (2 * N n / n) - 1)) =O[l]
        fun n => treeMean k n (N n) * treeScale k N n * treeScale k N n := by
    refine IsBigO.of_bound (C * (32 * k) ^ 2) ?_
    have hsmall : ∀ᶠ n in l, treeScale k N n * (16 * k) < 1 := by
      have := H.tendsto_treeScale.mul_const (16 * (k : ℝ))
      rw [zero_mul] at this
      exact this.eventually_lt_const one_pos
    filter_upwards [hb, H.differentiableOn_treeMeanExt, H.eventually_treeScale_pos, hsmall,
      H.eventually_pos, hN, H.treeMeanExt_eq 0, H.treeMeanExt_eq 1]
      with n h1 h2 h3 h4 hn hN' h5 h6
    have hδ : 0 < 1 / (32 * k * treeScale k N n) := by positivity
    have h7 := norm_sub_sub_deriv_le hδ (by
      rw [show 1 / (8 * k) / treeScale k N n = 4 * (1 / (32 * k * treeScale k N n)) by
        field_simp; ring]
      have : 1 / 2 < 1 / (32 * k * treeScale k N n) := by
        rw [div_lt_div_iff₀ two_pos (by positivity)]; linarith
      linarith) h2 h1
    rw [(hasDerivAt_treeMeanExt H.pos (by exact_mod_cast hn) hN').deriv] at h7
    rw [Nat.cast_zero] at h5
    rw [Nat.cast_one] at h6
    rw [h5, h6] at h7
    have h8 : ((treeMeanSeq k n (N n) 1 : ℂ) - treeMeanSeq k n (N n) 0 -
        ((varianceRatio k (2 * N n / n) - 1 : ℝ) : ℂ)) = ((treeMeanSeq k n (N n) 1 -
          treeMeanSeq k n (N n) 0 - (varianceRatio k (2 * N n / n) - 1) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h8, Complex.norm_real] at h7
    refine h7.trans_eq ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg h3.le]
    field_simp
  refine h1.trans ((H.isBigO_treeMean_mul_treeScale.mul (isBigO_refl _ _)).congr_right fun n => ?_)
  rw [one_mul]

/-- `1 + μ_1 - μ_0 = s_k(2N / n)² + O(η)`. -/
theorem TreeRegime.isBigO_ratio_sub (H : TreeRegime k N l) (hN : ∀ᶠ n in l, 0 < N n) :
    (fun n => 1 + treeMu k n (N n) 1 - treeMu k n (N n) 0 - varianceRatio k (2 * N n / n))
      =O[l] treeScale k N := by
  have h1 := H.diffOrder_treeMu_sub.fwdDiff.isBigO 0
  refine ((h1.congr_right fun n => one_mul _).add (H.isBigO_treeMeanSeq_step hN)).congr_left
    fun n => ?_
  simp only [fwdDiff, zero_add]
  ring

/-- **(2.29)** for the exact mean value: the normalized central moments of the number of isolated
trees of order `k` tend to the moments of the normal distribution, when the variance
`v = s_k(2N / n)² M_{n,N}` tends to infinity and the differences of the mean values are small
against `s_k²`. -/
theorem TreeRegime.tendsto_treeCentralMoment (H : TreeRegime k N l) (hN : ∀ᶠ n in l, 0 < N n)
    (hM : Tendsto (fun n => treeMean k n (N n)) l atTop)
    (hv : Tendsto (fun n => varianceRatio k (2 * N n / n) * treeMean k n (N n)) l atTop)
    (hη : treeScale k N =o[l] fun n => varianceRatio k (2 * N n / n))
    (hd : DiffOrder l (treeScale k N) (fun n => varianceRatio k (2 * N n / n))
      fun n j => 1 + treeMeanSeq k n (N n) (j + 1) - treeMeanSeq k n (N n) j) (r : ℕ) :
    Tendsto (fun n => treeCentralMoment k n (N n) r 0 /
      √(varianceRatio k (2 * N n / n) * treeMean k n (N n)) ^ r) l (𝓝 (normalMoment r)) := by
  have hμ := H.diffOrder_treeMu hM
  have hθ : DiffOrder l (treeScale k N) (fun n => varianceRatio k (2 * N n / n))
      fun n j => 1 + treeMu k n (N n) (j + 1) - treeMu k n (N n) j := by
    refine (hd.add ((H.diffOrder_treeMu_sub.fwdDiff.mono ?_))).congr fun j =>
      Eventually.of_forall fun n => ?_
    · simp only [one_mul]
      exact hη.isBigO
    · simp only [fwdDiff]; ring
  have hr0 : ∀ᶠ n in l, varianceRatio k (2 * N n / n) ≠ 0 := by
    filter_upwards [hv.eventually_gt_atTop 0] with n hn h
    rw [h, zero_mul] at hn
    exact lt_irrefl _ hn
  refine tendsto_centralMoment (η := treeScale k N) (μ := fun n => treeMu k n (N n))
    (c := fun n r j => treeCentralMoment k n (N n) r j) H.eventually_treeScale_pos
    H.tendsto_treeScale hv
    (hμ.mono ?_) ((hθ.mul hμ).congr fun j => Eventually.of_forall fun n => mul_comm _ _) ?_ ?_ ?_ r
  · -- the mean value is `O(1 / η)`
    refine ((H.isBigO_treeMean_mul_treeScale.mul
      (isBigO_refl (fun n => 1 / treeScale k N n) l))).congr'
      ?_ (Eventually.of_forall fun n => one_mul _)
    filter_upwards [H.eventually_treeScale_pos] with n hn
    field_simp
  · -- the variance
    have h1 : Tendsto (fun n => (1 + treeMu k n (N n) 1 - treeMu k n (N n) 0) /
        varianceRatio k (2 * N n / n)) l (𝓝 1) := by
      have h2 := ((H.isBigO_ratio_sub hN).trans_isLittleO hη).tendsto_div_nhds_zero.add_const 1
      rw [zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [hr0] with n hn
      field_simp
      ring
    have h3 : Tendsto (fun n => treeMu k n (N n) 0 / treeMean k n (N n)) l (𝓝 1) := by
      have h4 : (fun n => treeMu k n (N n) 0 - treeMeanSeq k n (N n) 0) =O[l] fun _ => (1 : ℝ) :=
        H.diffOrder_treeMu_sub.isBigO 0
      have h5 : (fun _ : ℕ => (1 : ℝ)) =o[l] fun n => treeMean k n (N n) :=
        isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hM))
      have h2 := (h4.trans_isLittleO h5).tendsto_div_nhds_zero.add_const 1
      rw [zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [hM.eventually_gt_atTop 0] with n hn
      simp only [treeMeanSeq, mul_zero, Nat.sub_zero]
      field_simp
      ring
    have h6 := h3.mul h1
    rw [one_mul] at h6
    refine h6.congr fun n => ?_
    rw [div_mul_div_comm, mul_comm (treeMean _ _ _)]
  · intro j
    filter_upwards [H.eventually_le_choose j] with n hn
    exact treeCentralMoment_zero ((Nat.sub_le _ _).trans hn.2.2)
  · intro r j
    filter_upwards [H.eventually_le_choose j, H.eventually_le_choose (j + 1)] with n hn hn'
    exact treeCentralMoment_succ H.pos r ((Nat.sub_le _ _).trans hn.2.2) hn'.2.1

end Erdos1960
