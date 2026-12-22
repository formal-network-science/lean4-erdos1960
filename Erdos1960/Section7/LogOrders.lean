module

public import Erdos1960.Section7.Tail

/-! # Section 7: isolated trees whose orders are of the order of `log n`

For `N(n) ~ cn` with `c ≠ 1/2` the mean number of tuples of isolated trees of orders `O(log n)` is
asymptotically the product of the terms `(n / 2c_n) (k^{k-2} e^{-k} / k!) e^{-α_n k}`, uniformly in
the orders, where `c_n = N(n)/n` and `α_n = α(c_n)`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset Asymptotics

variable {c : ℝ} {N : ℕ → ℕ}

/-- The bounds of `N(n)` that hold for large `n` when `N(n) ~ cn`, `c ≠ 1/2`. -/
theorem exists_ratio_bounds (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) : ∃ a b : ℝ, 0 < a ∧ a ≤ 1 ∧
      (b < 1 / 2 ∨ 1 / 2 < a) ∧ ∀ᶠ n : ℕ in atTop, a * n ≤ N n ∧ (N n : ℝ) ≤ b * n ∧
        N n ≤ n.choose 2 ∧ 32 * N n ≤ n ^ 2 := by
  obtain ⟨a, b, ha, ha1, hab, hac, hcb⟩ : ∃ a b : ℝ, 0 < a ∧ a ≤ 1 ∧ (b < 1 / 2 ∨ 1 / 2 < a) ∧
      a < c ∧ c < b := by
    rcases lt_or_gt_of_ne hc' with h | h
    · exact ⟨c / 2, (c + 1 / 2) / 2, by positivity, by linarith, Or.inl (by linarith), by linarith,
        by linarith⟩
    · refine ⟨min 1 ((c + 1 / 2) / 2), c + 1, by positivity, min_le_left _ _,
        Or.inr (lt_min (by norm_num) (by linarith)), (min_le_right _ _).trans_lt (by linarith),
        by linarith⟩
  refine ⟨a, b, ha, ha1, hab, ?_⟩
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hN.eventually (lt_mem_nhds hac), hN.eventually (gt_mem_nhds hcb),
    hn.eventually_ge_atTop (32 * b), hn.eventually_ge_atTop (4 * b), hn.eventually_ge_atTop 2]
    with n h1 h2 h3 h4 h5
  have hn0 : (0 : ℝ) < n := by linarith
  have h6 : a * n ≤ N n := ((lt_div_iff₀ hn0).1 h1).le
  have h7 : (N n : ℝ) ≤ b * n := ((div_lt_iff₀ hn0).1 h2).le
  refine ⟨h6, h7, ?_, ?_⟩
  · have : (N n : ℝ) ≤ (n.choose 2 : ℕ) := by
      rw [Nat.cast_choose_two]
      nlinarith
    exact_mod_cast this
  · have : 32 * (N n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    exact_mod_cast this

theorem tendsto_alpha_ratio (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => alpha (N n / n)) atTop (𝓝 (alpha c)) :=
  (continuousAt_alpha hc).tendsto.comp hN

theorem tendsto_log_nat_atTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_log_pow_div (r : ℕ) :
    Tendsto (fun n : ℕ => Real.log n ^ r / n) atTop (𝓝 0) := by
  have := (Real.isLittleO_pow_log_id_atTop (n := r)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  exact this

/-- `(1/a_n) (log n - (5/2) log log n) + l_n ~ (1/a) log n` when `a_n → a` and `l_n = o(log n)`. -/
theorem tendsto_treeSize_add_div {a : ℝ} (ha : a ≠ 0) {A l : ℕ → ℝ} (hA : Tendsto A atTop (𝓝 a))
    (hl : l =o[atTop] fun n : ℕ => Real.log n) :
    Tendsto (fun n : ℕ => (treeSize (A n) n + l n) / Real.log n) atTop (𝓝 (1 / a)) := by
  have h1 : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_nat_atTop)
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).div hA ha).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_mul (5 / 2)))
  have h3 := h2.add hl.tendsto_div_nhds_zero
  have h4 : 1 / a * (1 - 5 / 2 * 0) + 0 = 1 / a := by ring
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply, treeSize]
  field_simp

theorem exp_neg_mul_treeSize {a : ℝ} (ha : a ≠ 0) {n : ℕ} (hn : 0 < Real.log n) :
    n * Real.exp (-(a * treeSize a n)) = Real.log n ^ (5 / 2 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hn
    · exact_mod_cast h
  have h1 : -(a * treeSize a n) = -Real.log n + Real.log (Real.log n) * (5 / 2) := by
    rw [treeSize]; field_simp; ring
  rw [h1, Real.exp_add, Real.exp_neg, Real.exp_log hn0, Real.exp_mul, Real.exp_log hn]
  field_simp

/-- `(n / 2c) (k^{k-2} e^{-k} / k!) e^{-αk}` for `c = N / n`, `α = α(c)`. -/
noncomputable def treeTerm (n N k : ℕ) : ℝ :=
  n / (2 * (N / n)) * treeWeight k * Real.exp (-(alpha (N / n) * k))

theorem treeTerm_nonneg (n N k : ℕ) : 0 ≤ treeTerm n N k := by
  have := treeWeight_nonneg k
  unfold treeTerm; positivity

/-- For orders `O(log n)` the mean number of tuples of trees is the product of the terms
`treeTerm`, up to a factor that tends to `1` uniformly. -/
theorem tupleMean_eq_prod_treeTerm (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (K : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ κ : Fin r → ℕ, (∀ i, 1 ≤ κ i) →
      (∀ i, (κ i : ℝ) ≤ K * Real.log n) → ∃ θ : ℝ, |θ| ≤ C * (Real.log n ^ 2 / n) ∧
        tupleMean n (N n) κ = (∏ i, treeTerm n (N n) (κ i)) * Real.exp θ := by
  obtain ⟨a, b, ha, ha1, hab, hev⟩ := exists_ratio_bounds hc hc' hN
  obtain ⟨C, hC, h⟩ := tupleMean_eq ha ha1 b r hr
  set B : ℝ := (3 / 2 + 1 / (2 * a) + b) + (5 / 6 + 1 / (6 * a ^ 2) + 2 * b / 3) + 2 * C with hB
  set K' : ℝ := r * |K| with hK'
  refine ⟨|B| * K' ^ 2 + 1, by positivity, ?_⟩
  have h0 := (tendsto_log_pow_div 1).const_mul (2 * (K' + 1) / a)
  rw [mul_zero] at h0
  filter_upwards [hev, h0.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1] with
    n ⟨haN, hNb, hNc, h32⟩ h1 hn κ hκ hκK
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  obtain ⟨v, hv⟩ : ∃ v, v = ∑ i, (κ i : ℝ) := ⟨_, rfl⟩
  have hv1 : 1 ≤ v := by
    have h2 : (κ ⟨0, hr⟩ : ℝ) ≤ v := by
      rw [hv]; exact single_le_sum (f := fun i => (κ i : ℝ)) (fun i _ => Nat.cast_nonneg _)
        (mem_univ _)
    exact le_trans (by exact_mod_cast hκ _) h2
  have hvK : v ≤ K' * Real.log n := by
    rw [hv, hK']
    calc ∑ i, (κ i : ℝ) ≤ ∑ _i : Fin r, |K| * Real.log n := sum_le_sum fun i _ =>
          (hκK i).trans (by gcongr; exact le_abs_self K)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hva : 2 * v ≤ a * n := by
    rw [pow_one, mul_div_assoc', div_mul_eq_mul_div, div_div, div_lt_one (by positivity)] at h1
    nlinarith
  have hvn : v ≤ n := by nlinarith
  obtain ⟨θ, hθ, hθ'⟩ := h n (N n) κ hκ haN hNb h32 (by rw [← hv]; exact hva)
  rw [← hv] at hθ hθ'
  set y : ℝ := (N n : ℝ) / n with hy
  have hya : a ≤ y := by rwa [hy, le_div_iff₀ hn0]
  have hyb : y ≤ b := by rwa [hy, div_le_iff₀ hn0]
  have hy0 : 0 < y := ha.trans_le hya
  have hq0 : 0 ≤ v ^ 2 / n := by positivity
  have e1 : v ^ 3 / (n : ℝ) ^ 2 ≤ v ^ 2 / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]
    calc v ^ 3 * n = v ^ 2 * n * v := by ring
      _ ≤ v ^ 2 * n * n := by gcongr
      _ = _ := by ring
  have e2 : v ^ 4 / (n : ℝ) ^ 3 ≤ v ^ 2 / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]
    calc v ^ 4 * n = v ^ 2 * n * (v * v) := by ring
      _ ≤ v ^ 2 * n * (n * n) := by gcongr
      _ = _ := by ring
  have e3 : v / n ≤ v ^ 2 / n := by
    gcongr
    nlinarith
  have f1 : |3 / 2 - 1 / (2 * y) - y| ≤ 3 / 2 + 1 / (2 * a) + b := by
    have g1 : 1 / (2 * y) ≤ 1 / (2 * a) := by gcongr
    have g2 : 0 < 1 / (2 * y) := by positivity
    rw [abs_le]; constructor <;> linarith
  have f2 : |5 / 6 - 1 / (6 * y ^ 2) - 2 * y / 3| ≤ 5 / 6 + 1 / (6 * a ^ 2) + 2 * b / 3 := by
    have g1 : 1 / (6 * y ^ 2) ≤ 1 / (6 * a ^ 2) := by gcongr
    have g2 : 0 < 1 / (6 * y ^ 2) := by positivity
    rw [abs_le]; constructor <;> linarith
  refine ⟨(3 / 2 - 1 / (2 * y) - y) * (v ^ 2 / n) +
    (5 / 6 - 1 / (6 * y ^ 2) - 2 * y / 3) * (v ^ 3 / (n : ℝ) ^ 2) + θ, ?_, ?_⟩
  · have g1 : |(3 / 2 - 1 / (2 * y) - y) * (v ^ 2 / n)| ≤
        (3 / 2 + 1 / (2 * a) + b) * (v ^ 2 / n) := by
      rw [abs_mul, abs_of_nonneg hq0]; gcongr
    have g2 : |(5 / 6 - 1 / (6 * y ^ 2) - 2 * y / 3) * (v ^ 3 / (n : ℝ) ^ 2)| ≤
        (5 / 6 + 1 / (6 * a ^ 2) + 2 * b / 3) * (v ^ 2 / n) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ v ^ 3 / (n : ℝ) ^ 2)]
      gcongr
      exact (abs_nonneg _).trans f2
    have g3 : |θ| ≤ 2 * C * (v ^ 2 / n) := by
      refine hθ.trans ?_
      calc C * (v / n + v ^ 4 / (n : ℝ) ^ 3) ≤ C * (v ^ 2 / n + v ^ 2 / n) := by gcongr
        _ = _ := by ring
    refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add g1 g2) g3).trans ?_)
    rw [← add_mul, ← add_mul, ← hB]
    calc B * (v ^ 2 / n) ≤ |B| * ((K' * Real.log n) ^ 2 / n) := by
          gcongr
          exact le_abs_self B
      _ = |B| * K' ^ 2 * (Real.log n ^ 2 / n) := by ring
      _ ≤ _ := by
          gcongr
          linarith
  · rw [hθ']
    have g1 : ∏ i, treeTerm n (N n) (κ i) = (∏ i, n / (2 * y) * treeWeight (κ i)) *
        Real.exp (-(alpha y * v)) := by
      simp only [treeTerm, ← hy]
      rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib, ← mul_sum, ← hv]
    rw [g1, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
    congr 2
    ring

section

variable {h : ℕ → ℕ} {l : ℕ → ℝ}

/-- The orders `h = (1/α_n) (log n - (5/2) log log n) + l_n` with `l_n = o(log n)` are of the order
of `log n`. -/
theorem tendsto_order_div (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =o[atTop] fun n : ℕ => Real.log n) :
    Tendsto (fun n : ℕ => (h n : ℝ) / Real.log n) atTop (𝓝 (1 / alpha c)) := by
  refine (tendsto_treeSize_add_div (alpha_pos hc hc').ne' (tendsto_alpha_ratio hc hN) hl).congr' ?_
  filter_upwards [hh] with n hn
  rw [hn]

theorem tendsto_order_atTop (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =o[atTop] fun n : ℕ => Real.log n) : Tendsto h atTop atTop := by
  have h1 := (tendsto_order_div hc hc' hN hh hl).pos_mul_atTop
    (one_div_pos.2 (alpha_pos hc hc')) tendsto_log_nat_atTop
  refine tendsto_natCast_atTop_iff.1 (h1.congr' ?_)
  filter_upwards [tendsto_log_nat_atTop.eventually_gt_atTop 0] with n hn
  field_simp

theorem eventually_order_le (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =o[atTop] fun n : ℕ => Real.log n) :
    ∀ᶠ n in atTop, (h n : ℝ) ≤ (1 / alpha c + 1) * Real.log n := by
  filter_upwards [(tendsto_order_div hc hc' hN hh hl).eventually (gt_mem_nhds (lt_add_one _)),
    tendsto_log_nat_atTop.eventually_gt_atTop 0] with n h1 h2
  exact ((div_lt_iff₀ h2).1 h1).le

/-- The term `treeTerm` for the orders `h = (1/α_n) (log n - (5/2) log log n) + l_n`. -/
theorem tendsto_treeTerm_mul_exp (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =o[atTop] fun n : ℕ => Real.log n) :
    Tendsto (fun n => treeTerm n (N n) (h n) * Real.exp (alpha (N n / n) * l n)) atTop
      (𝓝 (alpha c ^ (5 / 2 : ℝ) / (2 * c * √(2 * Real.pi)))) := by
  have hα := alpha_pos hc hc'
  have h1 := (tendsto_order_div hc hc' hN hh hl).inv₀ (by positivity)
  have h2 := (h1.rpow_const (p := (5 / 2 : ℝ)) (Or.inr (by norm_num))).mul
    ((tendsto_treeWeight_mul.comp (tendsto_order_atTop hc hc' hN hh hl)).mul
      ((hN.const_mul 2).inv₀ (by positivity)))
  have h3 : (1 / alpha c)⁻¹ ^ (5 / 2 : ℝ) * (1 / √(2 * Real.pi) * (2 * c)⁻¹) =
      alpha c ^ (5 / 2 : ℝ) / (2 * c * √(2 * Real.pi)) := by
    rw [one_div, inv_inv]; field_simp
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [hh, tendsto_log_nat_atTop.eventually_gt_atTop 0,
    (tendsto_order_atTop hc hc' hN hh hl).eventually_gt_atTop 0,
    (tendsto_alpha_ratio hc hN).eventually (lt_mem_nhds hα)] with n h4 h5 h6 h7
  have h6' : (0 : ℝ) < h n := by exact_mod_cast h6
  have h8 : n * Real.exp (-(alpha (N n / n) * h n)) * Real.exp (alpha (N n / n) * l n) =
      Real.log n ^ (5 / 2 : ℝ) := by
    rw [← exp_neg_mul_treeSize h7.ne' h5, mul_assoc, ← Real.exp_add]
    congr 2
    rw [h4]; ring
  simp only [Function.comp_apply]
  calc ((h n : ℝ) / Real.log n)⁻¹ ^ (5 / 2 : ℝ) *
        (treeWeight (h n) * (h n : ℝ) ^ (5 / 2 : ℝ) * (2 * ((N n : ℝ) / n))⁻¹)
      = Real.log n ^ (5 / 2 : ℝ) * treeWeight (h n) * (2 * ((N n : ℝ) / n))⁻¹ := by
        rw [inv_div, Real.div_rpow h5.le h6'.le]
        have : (h n : ℝ) ^ (5 / 2 : ℝ) ≠ 0 := by positivity
        field_simp
    _ = _ := by rw [← h8, treeTerm]; ring

/-- (7.7), as a limit. -/
theorem tendsto_mean_treeCount_mul_exp (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c))
    (hh : ∀ᶠ n in atTop, (h n : ℝ) = treeSize (alpha (N n / n)) n + l n)
    (hl : l =o[atTop] fun n : ℕ => Real.log n) :
    Tendsto (fun n => mean n (N n) (fun G => (treeCount (h n) G : ℝ)) *
      Real.exp (alpha (N n / n) * l n)) atTop
        (𝓝 (alpha c ^ (5 / 2 : ℝ) / (2 * c * √(2 * Real.pi)))) := by
  obtain ⟨C, hC, h1⟩ := tupleMean_eq_prod_treeTerm hc hc' hN (1 / alpha c + 1) le_rfl
  have h2 := tendsto_mul_exp_of_exists (p := fun n => treeTerm n (N n) (h n) *
    Real.exp (alpha (N n / n) * l n)) (u := fun n => mean n (N n) (fun G =>
      (treeCount (h n) G : ℝ)) * Real.exp (alpha (N n / n) * l n)) (L := fun _ => 0)
      (b := fun n : ℕ => C * (Real.log n ^ 2 / n)) ?_ ?_ tendsto_const_nhds
        (tendsto_treeTerm_mul_exp hc hc' hN hh hl)
  · simpa using h2
  · filter_upwards [h1, eventually_order_le hc hc' hN hh hl,
      (tendsto_order_atTop hc hc' hN hh hl).eventually_ge_atTop 1] with n h3 h4 h5
    obtain ⟨θ, h6, h7⟩ := h3 (fun _ => h n) (fun _ => h5) fun _ => h4
    refine ⟨θ, by simpa using h6, ?_⟩
    rw [mean_treeCount_eq_tupleMean h5, h7, univ_unique, prod_singleton]
    ring
  · simpa using (tendsto_log_pow_div 2).const_mul C

end

/-- The number `(1/α) (log n - (5/2) log log n)` with `α = α(c)` and with `α = α(N(n)/n)`. -/
theorem treeSize_sub_isBigO (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (fun n => treeSize (alpha c) n - treeSize (alpha (N n / n)) n) =O[atTop]
      fun n : ℕ => ((N n : ℝ) / n - c) * Real.log n := by
  have hα := alpha_pos hc hc'
  have h1 : (fun n => alpha (N n / n) - alpha c) =O[atTop] fun n : ℕ => (N n : ℝ) / n - c :=
    (hasDerivAt_alpha hc).isBigO_sub.comp_tendsto hN
  have h2 : Tendsto (fun n => 1 / (alpha c * alpha (N n / n))) atTop
      (𝓝 (1 / (alpha c * alpha c))) :=
    tendsto_const_nhds.div ((tendsto_alpha_ratio hc hN).const_mul _) (by positivity)
  have h3 : (fun n : ℕ => Real.log n - 5 / 2 * Real.log (Real.log n)) =O[atTop]
      fun n : ℕ => Real.log n :=
    (isBigO_refl _ _).sub (((Real.isLittleO_log_id_atTop.comp_tendsto
      tendsto_log_nat_atTop).isBigO).const_mul_left _)
  have h4 := ((h2.isBigO_one ℝ).mul h1).mul h3
  refine (h4.congr' ?_ (Eventually.of_forall fun n => ?_))
  · filter_upwards [(tendsto_alpha_ratio hc hN).eventually (lt_mem_nhds hα)] with n h5
    simp only [treeSize]
    field_simp
  · simp

end Erdos1960
