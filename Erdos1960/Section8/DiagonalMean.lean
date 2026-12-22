module

public import Erdos1960.Model.Asymptotic
public import Erdos1960.Section3.Limits
public import Erdos1960.Section8.DiagonalCount
public import Erdos1960.Section8.FirstMoment
public import Erdos1960.Section8.RiemannSum
public import Mathlib.Analysis.SpecialFunctions.Choose

/-! # Section 8: the terms of (8.3)

For `N = (n + λ√n)/2 + o(√n)` and `k ~ y√n`, the term of the order `k` in (8.3), multiplied by
`√n`, tends to `y^{2d-1} e^{λy - 2y²} / (2^{d+1} d!)`. The factor `e^{-2y²}` is the product of
`e^{-y²/2}`, from the choice of the points, of `e^{-y²}`, from the edges of the cycle, and of
`e^{-y²/2}`, from the condition that no other diagonal of the cycle belongs to the graph. -/

@[expose] public section

namespace Erdos1960.Diagonal

open Filter Topology Finset MeasureTheory
open Real (logFalling)

variable {n N d k : ℕ}

/-- The term of the order `k` in (8.3). -/
noncomputable def chordTerm (n N d k : ℕ) : ℝ :=
  1 / 2 * (n.choose k : ℝ) * (k - 1).factorial *
    (k * (k - 3) / 2).choose d * if k + d ≤ N then
      ((n.choose 2 - k.choose 2).choose (N - k - d) : ℝ) / (n.choose 2).choose N else 0

theorem two_mul_diagonals (hk : 3 ≤ k) :
    k * (k - 3) / 2 + k = k.choose 2 ∧ 2 * (k * (k - 3) / 2) = k * (k - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have h : 2 ∣ (m + 3) * m := by
    rcases Nat.even_or_odd m with h | h
    · exact Dvd.dvd.mul_left h.two_dvd _
    · exact Dvd.dvd.mul_right (h.add_odd (by decide)).two_dvd _
  rw [Nat.choose_two_right, show m + 3 - 1 = m + 2 by omega, show m + 3 - 3 = m by omega]
  have h4 : (m + 3) * (m + 2) = (m + 3) * m + 2 * (m + 3) := by ring
  omega

theorem choose_mul_factorial (hk : 1 ≤ k) :
    (n.choose k : ℝ) * (k - 1).factorial = (n.descFactorial k : ℝ) / k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.add_sub_cancel, Nat.factorial_succ]
  have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at this ⊢
  field_simp

theorem choose_sub_mul_descFactorial (M N t : ℕ) :
    (M - t).choose N * M.descFactorial t = M.choose N * (M - N).descFactorial t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    rcases Nat.lt_or_ge t M with ht | ht
    · have h1 := Nat.choose_mul_succ_eq (M - (t + 1)) N
      rw [show M - (t + 1) + 1 = M - t by omega] at h1
      calc (M - (t + 1)).choose N * ((M - t) * M.descFactorial t)
          = (M - (t + 1)).choose N * (M - t) * M.descFactorial t := by ring
        _ = (M - t - N) * ((M - t).choose N * M.descFactorial t) := by rw [h1]; ring
        _ = _ := by rw [ih, show M - t - N = M - N - t by omega]; ring
    · rw [show M - t = 0 by omega, show M - N - t = 0 by omega]; simp

/-- The last quotient of (8.3) as a product: the probability that `Γ_{n,N}` contains `s` given
edges, and the probability that it then avoids `t` other given pairs. -/
theorem choose_div_choose_eq {s t : ℕ} (hs : s ≤ N) (h : N ≤ n.choose 2)
    (ht : t ≤ n.choose 2 - s) :
    ((n.choose 2 - (s + t)).choose (N - s) : ℝ) / (n.choose 2).choose N =
      edgeProb n N s * (((n.choose 2 - N).descFactorial t : ℝ) /
        (n.choose 2 - s).descFactorial t) := by
  have h1 := choose_sub_mul_descFactorial (n.choose 2 - s) (N - s) t
  rw [show n.choose 2 - s - t = n.choose 2 - (s + t) by omega,
    show n.choose 2 - s - (N - s) = n.choose 2 - N by omega] at h1
  have h2 : ((n.choose 2 - s).descFactorial t : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 ht).ne'
  have h3 : ((n.choose 2).choose N : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  have h1' : ((n.choose 2 - (s + t)).choose (N - s) : ℝ) * (n.choose 2 - s).descFactorial t =
      (n.choose 2 - s).choose (N - s) * (n.choose 2 - N).descFactorial t := by exact_mod_cast h1
  rw [edgeProb, ite_eq_left hs, div_mul_div_comm, div_eq_div_iff h3 (mul_ne_zero h3 h2)]
  linear_combination ((n.choose 2).choose N : ℝ) * h1'

/-- The factors of the term of the order `k`, each of which has a limit for `k ~ y√n`. -/
theorem chordTerm_eq (hk : 3 ≤ k) (hkn : k ≤ n) (hkN : k + d ≤ N) (h : N ≤ n.choose 2)
    (hd : k + d ≤ k.choose 2) (ht : k.choose 2 - (k + d) ≤ n.choose 2 - N) :
    chordTerm n N d k = 1 / (2 * k) * Real.exp (logFalling n k) *
      (n * ((N : ℝ) / n.choose 2)) ^ k *
      ((k * (k - 3) / 2).choose d * ((N : ℝ) / n.choose 2) ^ d) *
      Real.exp (logFalling N (k + d) - logFalling (n.choose 2 : ℕ) (k + d)) *
      ((((n.choose 2 - N : ℕ) : ℝ) / (n.choose 2 - (k + d) : ℕ)) ^ (k.choose 2 - (k + d)) *
        Real.exp (logFalling (n.choose 2 - N : ℕ) (k.choose 2 - (k + d)) -
          logFalling (n.choose 2 - (k + d) : ℕ) (k.choose 2 - (k + d)))) := by
  set t := k.choose 2 - (k + d) with ht'
  have h1 : k.choose 2 = k + d + t := by omega
  have h2 := choose_div_choose_eq (s := k + d) (t := t) hkN h (by omega)
  rw [chordTerm, ite_eq_left hkN, h1, Nat.sub_sub, h2, edgeProb_eq hkN h, mul_assoc (1 / 2 : ℝ),
    choose_mul_factorial (by omega), Real.cast_descFactorial_eq_exp hkn,
    Real.cast_descFactorial_eq_exp (show t ≤ n.choose 2 - N from ht),
    Real.cast_descFactorial_eq_exp (show t ≤ n.choose 2 - (k + d) by omega), mul_pow, pow_add,
    Real.exp_sub (logFalling (n.choose 2 - N : ℕ) t), div_pow]
  ring

/-- `logFalling a b → -β² / 2α` when `b ~ βσ` and `a ~ ασ²` for some `σ` that tends to
infinity. -/
theorem tendsto_logFalling {σ a : ℕ → ℝ} {b : ℕ → ℕ} {α β : ℝ} (hα : 0 < α)
    (hσ : Tendsto σ atTop atTop) (hb : Tendsto (fun n => b n / σ n) atTop (𝓝 β))
    (ha : Tendsto (fun n => a n / σ n ^ 2) atTop (𝓝 α)) :
    Tendsto (fun n => logFalling (a n) (b n)) atTop (𝓝 (-(β ^ 2 / (2 * α)))) := by
  have hσ' : Tendsto (fun n => (σ n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hσ
  have h1 : Tendsto (fun n => (b n / σ n) * (σ n)⁻¹ / (a n / σ n ^ 2)) atTop (𝓝 0) := by
    have := (hb.mul hσ').div ha hα.ne'
    rwa [mul_zero, zero_div] at this
  have h2 : Tendsto (fun n => (b n / σ n) ^ 3 * (σ n)⁻¹ / (a n / σ n ^ 2) ^ 2) atTop (𝓝 0) := by
    have := ((hb.pow 3).mul hσ').div (ha.pow 2) (pow_pos hα 2).ne'
    rwa [mul_zero, zero_div] at this
  have h3 : Tendsto (fun n => (b n / σ n) ^ 2 / (2 * (a n / σ n ^ 2))) atTop
      (𝓝 (β ^ 2 / (2 * α))) :=
    (hb.pow 2).div (ha.const_mul 2) (by positivity)
  have h4 : Tendsto (fun n => logFalling (a n) (b n) + (b n / σ n) ^ 2 / (2 * (a n / σ n ^ 2)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using h1.add h2)
    filter_upwards [hσ.eventually_gt_atTop 0, ha.eventually_const_lt hα,
      h1.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn hn' hn''
    have ha0 : 0 < a n := by
      have := mul_pos hn' (pow_pos hn 2)
      rwa [div_mul_cancel₀ _ (pow_pos hn 2).ne'] at this
    have e1 : (b n / σ n) * (σ n)⁻¹ / (a n / σ n ^ 2) = b n / a n := by field_simp
    have e2 : (b n / σ n) ^ 3 * (σ n)⁻¹ / (a n / σ n ^ 2) ^ 2 = (b n : ℝ) ^ 3 / a n ^ 2 := by
      field_simp
    have e3 : (b n / σ n) ^ 2 / (2 * (a n / σ n ^ 2)) = (b n : ℝ) ^ 2 / (2 * a n) := by
      field_simp
    rw [e1] at hn''
    rw [e1, e2, e3, Real.norm_eq_abs]
    refine Real.abs_logFalling_add_le ha0 ?_
    rw [div_lt_iff₀ ha0] at hn''
    linarith
  have h5 := h4.sub h3
  simp only [zero_sub] at h5
  exact h5.congr fun n => by ring

/-! ### The limit of a term -/

section limit

variable {N k : ℕ → ℕ} {l y : ℝ}

theorem tendsto_div_of_window (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2))) :
    Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have hr : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := (hN.mul hr).add_const (1 / 2 : ℝ)
  rw [mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have h2 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  field_simp
  rw [h1]
  field_simp
  ring

/-- `n N / binom(n, 2) = 1 + (λ + o(1)) / √n`. -/
theorem tendsto_sqrt_mul_sub (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2))) :
    Tendsto (fun n : ℕ => √(n : ℝ) * (n * ((N n : ℝ) / n.choose 2) - 1)) atTop (𝓝 l) := by
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hr' : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / (n - 1)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))) (by norm_num)
    rw [sub_zero, div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn0 : (1 : ℝ) < n := by exact_mod_cast hn
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    simp only [Function.comp, Pi.div_apply]
    field_simp
  have h2 := ((hN.const_mul 2).add hr').mul h1
  rw [add_zero, mul_one, mul_div_cancel₀ _ (two_ne_zero)] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn0 : (1 : ℝ) < n := by exact_mod_cast hn
  have h3 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h4 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have h5 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by linarith)
  rw [Nat.cast_choose_two]
  field_simp
  rw [h5]
  ring

/-- The limit of the term of the order `k ~ y√n` in (8.3), multiplied by `√n`. -/
theorem tendsto_sqrt_mul_chordTerm (d : ℕ) (hy : 0 < y)
    (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2)))
    (hk : Tendsto (fun n => (k n : ℝ) / √n) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => √(n : ℝ) * chordTerm n (N n) d (k n)) atTop
      (𝓝 (1 / (2 * y) * Real.exp (-(y ^ 2 / 2)) * Real.exp (y * l) *
        (1 / d.factorial * (y ^ 2 / 2) ^ d) * Real.exp (-(y ^ 2)) *
        Real.exp (-(y ^ 2 / 2)))) := by
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hr' : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn' : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hn
  have hrr : ∀ {n : ℕ}, 0 < n → 0 < √(n : ℝ) ∧ √(n : ℝ) ^ 2 = n := fun {n} h => by
    have h : (0 : ℝ) < n := by exact_mod_cast h
    exact ⟨Real.sqrt_pos.2 h, Real.sq_sqrt h.le⟩
  have hNn := tendsto_div_of_window hN
  have hMn : Tendsto (fun n : ℕ => (n.choose 2 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
    have := (hn'.const_sub 1).div_const 2
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n h
    have h : (0 : ℝ) < n := by exact_mod_cast h
    rw [Nat.cast_choose_two]
    field_simp
  have hk1 : Tendsto (fun n => (k n : ℝ)) atTop atTop := by
    refine (hk.pos_mul_atTop hy hr).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n h
    have := (hrr h).1
    field_simp
  have hk2 : Tendsto k atTop atTop := tendsto_natCast_atTop_iff.1 hk1
  have hkn : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 0) := by
    have := hk.mul hr'
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n h
    obtain ⟨h1, h2⟩ := hrr h
    nth_rw 3 [← h2]
    field_simp
  have hs : Tendsto (fun n : ℕ => ((k n + d : ℕ) : ℝ) / √n) atTop (𝓝 y) := by
    have := hk.add (hr'.const_mul (d : ℝ))
    rw [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    push_cast
    ring
  have hsn : Tendsto (fun n : ℕ => ((k n + d : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    have := hkn.add (hn'.const_mul (d : ℝ))
    rw [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    push_cast
    ring
  have hq : Tendsto (fun n => ((k n * (k n - 3) / 2 : ℕ) : ℝ) / n) atTop (𝓝 (y ^ 2 / 2)) := by
    have := ((hk.pow 2).div_const 2).sub (hkn.const_mul (3 / 2))
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hk2.eventually_ge_atTop 3] with n h h3
    obtain ⟨h1, h2⟩ := hrr h
    have h4 : (2 : ℝ) * ((k n * (k n - 3) / 2 : ℕ) : ℝ) = k n * (k n - 3) := by
      have := (two_mul_diagonals h3).2
      have h5 : ((k n - 3 : ℕ) : ℝ) = k n - 3 := by push_cast [Nat.cast_sub h3]; ring
      rw [← h5]
      exact_mod_cast this
    have h6 : ((k n * (k n - 3) / 2 : ℕ) : ℝ) = k n * (k n - 3) / 2 := by linarith
    have h : (0 : ℝ) < n := by exact_mod_cast h
    rw [h6, div_pow, h2]
    field_simp
  have hdq : ∀ᶠ n in atTop, d ≤ k n * (k n - 3) / 2 := by
    filter_upwards [hk2.eventually_ge_atTop (d + 4)] with n h
    have h1 := Nat.mul_le_mul h (show d + 1 ≤ k n - 3 by omega)
    have h2 : 2 * d ≤ (d + 4) * (d + 1) := by nlinarith
    omega
  have ht : Tendsto (fun n => (((k n).choose 2 - (k n + d) : ℕ) : ℝ) / n) atTop
      (𝓝 (y ^ 2 / 2)) := by
    have := hq.sub (hn'.const_mul (d : ℝ))
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hdq, hk2.eventually_ge_atTop 3] with n h h3
    rw [← (two_mul_diagonals h3).1, show k n * (k n - 3) / 2 + k n - (k n + d) =
      k n * (k n - 3) / 2 - d by omega, Nat.cast_sub h]
    ring
  have hadm : Admissible N := admissible_of_tendsto_div hNn
  have hsN : ∀ᶠ n in atTop, k n + d ≤ N n := by
    filter_upwards [hsn.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
      hNn.eventually_const_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2), eventually_gt_atTop 0]
      with n h1 h2 h
    have h : (0 : ℝ) < n := by exact_mod_cast h
    have := h1.trans h2
    rw [div_lt_div_iff_of_pos_right h] at this
    exact_mod_cast this.le
  have htM : ∀ᶠ n in atTop, (k n).choose 2 - (k n + d) ≤ n.choose 2 - N n := by
    filter_upwards [ht.eventually_lt_const (lt_add_one _),
      hNn.eventually_lt_const (by norm_num : (1 / 2 : ℝ) < 1), eventually_gt_atTop 0,
      hn.eventually_ge_atTop (2 * (y ^ 2 / 2 + 1 + 1) + 1), hadm] with n h1 h2 h h3 h4
    have h : (0 : ℝ) < n := by exact_mod_cast h
    rw [div_lt_iff₀ h] at h1 h2
    have h5 : (((k n).choose 2 - (k n + d) : ℕ) : ℝ) ≤ ((n.choose 2 - N n : ℕ) : ℝ) := by
      rw [Nat.cast_sub h4, Nat.cast_choose_two]
      nlinarith
    exact_mod_cast h5
  -- the factors
  have F1 : Tendsto (fun n : ℕ => √(n : ℝ) * (1 / (2 * k n))) atTop (𝓝 (1 / (2 * y))) := by
    have := (hk.const_mul 2).inv₀ (by positivity)
    rw [← one_div] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hk2.eventually_ge_atTop 1] with n h h1
    have := (hrr h).1
    have : (0 : ℝ) < k n := by exact_mod_cast h1
    field_simp
  have F2 : Tendsto (fun n : ℕ => Real.exp (logFalling n (k n))) atTop
      (𝓝 (Real.exp (-(y ^ 2 / 2)))) := by
    have := tendsto_logFalling (σ := fun n : ℕ => √(n : ℝ)) (a := fun n : ℕ => (n : ℝ))
      one_pos hr hk ((tendsto_const_nhds (x := (1 : ℝ))).congr' ?_)
    · rw [mul_one] at this
      exact (Real.continuous_exp.tendsto _).comp this
    · filter_upwards [eventually_gt_atTop 0] with n h
      obtain ⟨h1, h2⟩ := hrr h
      rw [h2, div_self]
      exact_mod_cast h.ne'
  have hδ := tendsto_sqrt_mul_sub hN
  have hδ' : Tendsto (fun n : ℕ => (n : ℝ) * ((N n : ℝ) / n.choose 2) - 1) atTop (𝓝 0) := by
    have := hr'.mul hδ
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n h
    rw [inv_mul_cancel_left₀ (hrr h).1.ne']
  have F3 : Tendsto (fun n : ℕ => ((n : ℝ) * ((N n : ℝ) / n.choose 2)) ^ k n) atTop
      (𝓝 (Real.exp (y * l))) := by
    refine (tendsto_one_add_pow_exp (k := k) hδ' ((hk.mul hδ).congr' ?_)).congr fun n => by
      rw [add_sub_cancel]
    filter_upwards [eventually_gt_atTop 0] with n h
    have := (hrr h).1
    field_simp
  have F4 : Tendsto (fun n => ((k n * (k n - 3) / 2).choose d : ℝ) *
      ((N n : ℝ) / n.choose 2) ^ d) atTop (𝓝 (1 / d.factorial * (y ^ 2 / 2) ^ d)) := by
    have h1 : Tendsto (fun n => k n * (k n - 3) / 2) atTop atTop := by
      rw [← tendsto_natCast_atTop_iff (R := ℝ)]
      refine ((hq.pos_mul_atTop (by positivity) hn)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n h
      have h : (0 : ℝ) < n := by exact_mod_cast h
      field_simp
    have h2 : Tendsto (fun q : ℕ => (q.choose d : ℝ) / (q : ℝ) ^ d) atTop
        (𝓝 (1 / d.factorial)) := by
      have h3 := (Asymptotics.isEquivalent_iff_tendsto_one ?_).1 (isEquivalent_choose d)
      · have h4 := h3.mul_const (1 / d.factorial : ℝ)
        rw [one_mul] at h4
        refine h4.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with q hq0
        have : (0 : ℝ) < q := by exact_mod_cast hq0
        have : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
        simp only [Pi.div_apply]
        field_simp
      · filter_upwards [eventually_gt_atTop 0] with q hq0
        have : (0 : ℝ) < q := by exact_mod_cast hq0
        have : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
        positivity
    have h3 := (h2.comp h1).mul ((hq.mul (hδ'.add_const 1)).pow d)
    rw [zero_add, mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0, h1.eventually_gt_atTop 0] with n h h0
    have h : (0 : ℝ) < n := by exact_mod_cast h
    have h0 : (0 : ℝ) < ((k n * (k n - 3) / 2 : ℕ) : ℝ) := by exact_mod_cast h0
    simp only [Function.comp, sub_add_cancel]
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity), mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have F5 : Tendsto (fun n => Real.exp (logFalling (N n) (k n + d) -
      logFalling (n.choose 2 : ℕ) (k n + d))) atTop (𝓝 (Real.exp (-(y ^ 2)))) := by
    have h1 := tendsto_logFalling (σ := fun n : ℕ => √(n : ℝ)) (a := fun n : ℕ => (N n : ℝ))
      (by norm_num) hr hs (hNn.congr' ?_)
    · have h2 := tendsto_logFalling (σ := fun n : ℕ => (n : ℝ))
        (a := fun n : ℕ => ((n.choose 2 : ℕ) : ℝ)) (by norm_num) hn hsn hMn
      have h3 := (Real.continuous_exp.tendsto _).comp (h1.sub h2)
      rw [show -(y ^ 2 / (2 * (1 / 2 : ℝ))) - -(0 ^ 2 / (2 * (1 / 2 : ℝ))) = -y ^ 2 by ring] at h3
      rw [show -(y ^ 2) = -y ^ 2 by ring]
      exact h3
    · filter_upwards [eventually_gt_atTop 0] with n h
      rw [(hrr h).2]
  have hMN : Tendsto (fun n => ((n.choose 2 - N n : ℕ) : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 2)) := by
    have := hMn.sub (hNn.mul hn')
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hadm] with n h h1
    have h : (0 : ℝ) < n := by exact_mod_cast h
    rw [Nat.cast_sub h1]
    field_simp
  have hMs : Tendsto (fun n => ((n.choose 2 - (k n + d) : ℕ) : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (1 / 2)) := by
    have := hMn.sub (hsn.mul hn')
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hadm, hsN] with n h h1 h2
    have h : (0 : ℝ) < n := by exact_mod_cast h
    rw [Nat.cast_sub (h2.trans h1)]
    field_simp
  have F6 : Tendsto (fun n => (((n.choose 2 - N n : ℕ) : ℝ) / (n.choose 2 - (k n + d) : ℕ)) ^
      ((k n).choose 2 - (k n + d)) *
        Real.exp (logFalling (n.choose 2 - N n : ℕ) ((k n).choose 2 - (k n + d)) -
          logFalling (n.choose 2 - (k n + d) : ℕ) ((k n).choose 2 - (k n + d)))) atTop
      (𝓝 (Real.exp (-(y ^ 2 / 2)))) := by
    have h1 := (tendsto_logFalling (σ := fun n : ℕ => (n : ℝ))
      (a := fun n : ℕ => ((n.choose 2 - N n : ℕ) : ℝ)) (by norm_num) hn ht hMN).sub
      (tendsto_logFalling (σ := fun n : ℕ => (n : ℝ))
      (a := fun n : ℕ => ((n.choose 2 - (k n + d) : ℕ) : ℝ)) (by norm_num) hn ht hMs)
    rw [sub_self] at h1
    have h2 := (Real.continuous_exp.tendsto _).comp h1
    rw [Real.exp_zero] at h2
    have h3 : Tendsto (fun n : ℕ => ((N n : ℝ) / n - ((k n + d : ℕ) : ℝ) / n) /
        (((n.choose 2 - (k n + d) : ℕ) : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 1) := by
      have := (hNn.sub hsn).div hMs (by norm_num)
      rwa [sub_zero, div_self (by norm_num)] at this
    have h4 : ∀ᶠ n : ℕ in atTop, 0 < ((n.choose 2 - (k n + d) : ℕ) : ℝ) := by
      filter_upwards [hMs.eventually_const_lt (by norm_num : (0 : ℝ) < 1 / 2),
        eventually_gt_atTop 0] with n h h0
      have h0 : (0 : ℝ) < n := by exact_mod_cast h0
      exact (div_pos_iff_of_pos_right (by positivity)).1 h
    have h5 := tendsto_one_add_pow_exp (L := -(y ^ 2 / 2))
      (δ := fun n : ℕ => ((n.choose 2 - N n : ℕ) : ℝ) / (n.choose 2 - (k n + d) : ℕ) - 1)
      (k := fun n => (k n).choose 2 - (k n + d)) ?_ ?_
    · have := h5.mul h2
      rw [mul_one] at this
      refine this.congr fun n => ?_
      simp only [Function.comp, add_sub_cancel]
    · have := (hn'.mul h3).neg
      rw [zero_mul, neg_zero] at this
      refine this.congr' ?_
      filter_upwards [h4, eventually_gt_atTop 0, hadm, hsN] with n h h0 h1 h2
      have h0 : (0 : ℝ) < n := by exact_mod_cast h0
      rw [div_sub_one h.ne', Nat.cast_sub h1, Nat.cast_sub (h2.trans h1)]
      rw [Nat.cast_sub (h2.trans h1)] at h
      field_simp
      ring
    · have := (ht.mul h3).neg
      rw [mul_one] at this
      refine this.congr' ?_
      filter_upwards [h4, eventually_gt_atTop 0, hadm, hsN] with n h h0 h1 h2
      have h0 : (0 : ℝ) < n := by exact_mod_cast h0
      rw [div_sub_one h.ne', Nat.cast_sub h1, Nat.cast_sub (h2.trans h1)]
      rw [Nat.cast_sub (h2.trans h1)] at h
      field_simp
      ring
  refine ((((F1.mul F2).mul F3).mul F4).mul F5 |>.mul F6).congr' ?_
  filter_upwards [hk2.eventually_ge_atTop 3, hkn.eventually_lt_const one_pos, hsN, hadm, hdq, htM,
    eventually_gt_atTop 0] with n h1 h2 h3 h4 h5 h6 h7
  have h7 : (0 : ℝ) < n := by exact_mod_cast h7
  rw [div_lt_one h7] at h2
  have h8 := (two_mul_diagonals h1).1
  rw [chordTerm_eq h1 (by exact_mod_cast h2.le) h3 h4 (by omega) h6]
  ring

end limit

/-! ### A bound for every order -/

theorem chordTerm_nonneg (n N d k : ℕ) : 0 ≤ chordTerm n N d k := by
  unfold chordTerm
  split_ifs <;> positivity

/-- The term of the order `k` is at most what remains of it without the condition that no other
diagonal belongs to the graph. -/
theorem chordTerm_le {n N d k : ℕ} (hk : 3 ≤ k) (h : N ≤ n.choose 2) :
    chordTerm n N d k ≤ 1 / 2 * ((n.descFactorial k : ℝ) / k) * ((k : ℝ) ^ 2) ^ d *
      ((N : ℝ) / n.choose 2) ^ (k + d) := by
  rcases Nat.lt_or_ge (k * (k - 3) / 2) d with hd | hd
  · rw [chordTerm, Nat.choose_eq_zero_of_lt hd]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    positivity
  have h1 : ((k * (k - 3) / 2).choose d : ℝ) ≤ ((k : ℝ) ^ 2) ^ d := by
    have h2 : (k * (k - 3) / 2).choose d ≤ (k ^ 2) ^ d :=
      (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ((Nat.div_le_self _ _).trans (by
        rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))) _)
    exact_mod_cast h2
  have h2 : (if k + d ≤ N then ((n.choose 2 - k.choose 2).choose (N - k - d) : ℝ) /
      (n.choose 2).choose N else 0) ≤ ((N : ℝ) / n.choose 2) ^ (k + d) := by
    split_ifs with hN
    · refine le_trans ?_ (choose_sub_div_choose_le h hN)
      have h3 := (two_mul_diagonals hk).1
      rw [Nat.sub_sub]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.choose_le_choose _ (by omega)) (Nat.cast_nonneg _)
    · positivity
  rw [chordTerm, mul_assoc (1 / 2 : ℝ), choose_mul_factorial (by omega)]
  gcongr

theorem descFactorial_le_exp {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k * Real.exp (1 / 2 - (k : ℝ) ^ 2 / (2 * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.cast_descFactorial_eq_exp hk]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 : logFalling n k ≤ ∑ i ∈ range k, -(i / n : ℝ) := sum_le_sum fun i hi => by
    have hi : (i : ℝ) < n := by exact_mod_cast (mem_range.1 hi).trans_le hk
    have := Real.log_le_sub_one_of_pos (sub_pos.2 ((div_lt_one hn0).2 hi))
    linarith
  have h2 : ∑ i ∈ range k, -(i / n : ℝ) = -((k : ℝ) * (k - 1) / 2 / n) := by
    rw [sum_neg_distrib, ← sum_div]
    congr 2
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih (by omega) (by
        refine sum_le_sum fun i hi => ?_
        have hi : (i : ℝ) < n := by exact_mod_cast (mem_range.1 hi).trans_le (by omega)
        have := Real.log_le_sub_one_of_pos (sub_pos.2 ((div_lt_one hn0).2 hi))
        linarith)]
      push_cast; ring
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : (k : ℝ) / n ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hk)
  have h4 : (k : ℝ) * (k - 1) / 2 / n = (k : ℝ) ^ 2 / (2 * n) - k / n / 2 := by
    field_simp
  linarith

/-- The terms of (8.3), multiplied by `√n`, have a bound that decreases exponentially with
`k / √n`. -/
theorem exists_sqrt_mul_chordTerm_le {N : ℕ → ℕ} {l : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2))) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ k, 3 ≤ k → k ≤ n →
      √(n : ℝ) * chordTerm n (N n) d k ≤ B * Real.exp (-(k / √(n : ℝ))) := by
  obtain ⟨B, hB, hB'⟩ := exists_pow_mul_exp_le (2 * d - 1) (|l| + 1)
  refine ⟨Real.exp (1 / 2) * 2 ^ d * B, by positivity, ?_⟩
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, admissible_of_tendsto_div (tendsto_div_of_window hN),
    (tendsto_sqrt_mul_sub hN).eventually_lt_const
      (show l < |l| + 1 by linarith [le_abs_self l]),
    hr.eventually_ge_atTop (|l| + 1)] with n hn hadm hw hr1 k hk hkn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hr0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hr2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  set A := |l| + 1 with hA
  set y := (k : ℝ) / √(n : ℝ) with hy
  have hy0 : 0 < y := by positivity
  have hA0 : 0 < A := by positivity
  set p := (N n : ℝ) / n.choose 2 with hp
  have hp0 : 0 ≤ p := by positivity
  have h1 : n * p ≤ 1 + A / √(n : ℝ) := by
    have : n * p - 1 ≤ A / √(n : ℝ) := by rw [le_div_iff₀ hr0]; linarith
    linarith
  have h2 : (n * p) ^ k ≤ Real.exp (A * y) := by
    have : n * p ≤ Real.exp (A / √(n : ℝ)) :=
      h1.trans (by linarith [Real.add_one_le_exp (A / √(n : ℝ))])
    calc (n * p) ^ k ≤ Real.exp (A / √(n : ℝ)) ^ k := by gcongr
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; rw [hy]; ring
  have h3 : (n * p) ^ d ≤ 2 ^ d := by
    have : A / √(n : ℝ) ≤ 1 := (div_le_one hr0).2 hr1
    gcongr
    linarith
  have h4 : (k : ℝ) ^ 2 / (2 * n) = y ^ 2 / 2 := by rw [hy, div_pow, hr2]; ring
  have h5 := descFactorial_le_exp hkn hn
  rw [h4] at h5
  calc √(n : ℝ) * chordTerm n (N n) d k
      ≤ √(n : ℝ) * (1 / 2 * ((n.descFactorial k : ℝ) / k) * ((k : ℝ) ^ 2) ^ d * p ^ (k + d)) := by
        gcongr
        exact chordTerm_le hk hadm
    _ ≤ √(n : ℝ) * (1 / 2 * (((n : ℝ) ^ k * Real.exp (1 / 2 - y ^ 2 / 2)) / k) *
          ((k : ℝ) ^ 2) ^ d * p ^ (k + d)) := by gcongr
    _ = 1 / 2 * y ^ (2 * d - 1) * Real.exp (1 / 2 - y ^ 2 / 2) * (n * p) ^ k * (n * p) ^ d := by
        have h6 : ((k : ℝ) ^ 2) ^ d = y ^ (2 * d) * (n : ℝ) ^ d := by
          rw [← pow_mul, hy, div_pow, pow_mul (√(n : ℝ)), hr2]
          field_simp
        have h7 : y ^ (2 * d) = y ^ (2 * d - 1) * y := by
          rw [← pow_succ]; congr 1; omega
        have h8 : √(n : ℝ) / k * y = 1 := by rw [hy]; field_simp
        rw [h6, h7, mul_pow, mul_pow, pow_add]
        linear_combination (1 / 2 * y ^ (2 * d - 1) * Real.exp (1 / 2 - y ^ 2 / 2) *
          (n : ℝ) ^ k * p ^ k * (n : ℝ) ^ d * p ^ d) * h8
    _ ≤ 1 * y ^ (2 * d - 1) * Real.exp (1 / 2 - y ^ 2 / 2) * Real.exp (A * y) * 2 ^ d := by
        gcongr
        norm_num
    _ = Real.exp (1 / 2) * 2 ^ d * (y ^ (2 * d - 1) * Real.exp (A * y - y ^ 2 / 2)) := by
        rw [Real.exp_sub, Real.exp_sub]; ring
    _ ≤ Real.exp (1 / 2) * 2 ^ d * (B * Real.exp (-y)) := by
        exact mul_le_mul_of_nonneg_left (hB' y hy0.le) (by positivity)
    _ = _ := by ring

/-! ### The sum of the terms -/

/-- The limit of the terms, as a function of `y = k / √n`. -/
noncomputable def chordDensity (d : ℕ) (l y : ℝ) : ℝ :=
  1 / (2 ^ (d + 1) * d.factorial) * (y ^ (2 * d - 1) * Real.exp (l * y - 2 * y ^ 2))

theorem integrableOn_diagonal (m : ℕ) (l : ℝ) :
    IntegrableOn (fun y : ℝ => y ^ m * Real.exp (l * y / 2 - y ^ 2 / 2)) (Set.Ioi 0) := by
  obtain ⟨B, -, hB⟩ := exists_pow_mul_exp_le m (l / 2)
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul B)
    (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_))
  have hy : 0 < y := hy
  rw [Real.norm_of_nonneg (by positivity), show l * y / 2 = l / 2 * y by ring]
  exact hB y hy.le

/-- The substitution `y = z / 2`: the integral of the limits of the terms is `ϱ`. -/
theorem integral_chordDensity {d : ℕ} (hd : 1 ≤ d) (l : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), chordDensity d l y = diagonalMean d l := by
  have h1 := integral_comp_mul_left_Ioi
    (fun z : ℝ => z ^ (2 * d - 1) * Real.exp (l * z / 2 - z ^ 2 / 2)) 0 (two_pos)
  rw [mul_zero, smul_eq_mul] at h1
  have h2 : ∀ y : ℝ, chordDensity d l y = 1 / (2 ^ (d + 1) * d.factorial) / 2 ^ (2 * d - 1) *
      ((2 * y) ^ (2 * d - 1) * Real.exp (l * (2 * y) / 2 - (2 * y) ^ 2 / 2)) := by
    intro y
    rw [chordDensity, mul_pow, show l * (2 * y) / 2 - (2 * y) ^ 2 / 2 = l * y - 2 * y ^ 2 by ring]
    field_simp
  simp_rw [h2]
  rw [integral_const_mul, h1, diagonalMean, ← mul_assoc]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have h3 : (8 : ℝ) ^ (m + 1) = 2 ^ (3 * (m + 1)) := by rw [pow_mul]; norm_num
  rw [h3, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  field_simp
  ring

/-- The orders `k = ⌈y√n⌉`. -/
theorem ceil_sqrt {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ => (⌈y * √(n : ℝ)⌉₊ : ℝ) / √n) atTop (𝓝 y) ∧
      ∀ᶠ n : ℕ in atTop, 4 ≤ ⌈y * √(n : ℝ)⌉₊ ∧ ⌈y * √(n : ℝ)⌉₊ ≤ n := by
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨(tendsto_nat_ceil_mul_div_atTop hy.le).comp hr, ?_⟩
  filter_upwards [hr.eventually_ge_atTop (4 / y), hr.eventually_ge_atTop (y + 1),
    eventually_gt_atTop 0] with n h1 h2 h3
  have h3 : (0 : ℝ) < n := by exact_mod_cast h3
  have h4 : 0 < √(n : ℝ) := Real.sqrt_pos.2 h3
  have h5 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt h3.le
  constructor
  · rw [div_le_iff₀ hy] at h1
    have h6 : (4 : ℝ) ≤ ⌈y * √(n : ℝ)⌉₊ := le_trans (by linarith) (Nat.le_ceil _)
    exact_mod_cast h6
  · refine Nat.ceil_le.2 ?_
    nlinarith

theorem sum_Icc_ite (F : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Icc 1 n, (if 4 ≤ k ∧ k ≤ n then F k else 0) = ∑ k ∈ Icc 4 n, F k := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [mem_filter, mem_Icc]
  omega

theorem tendsto_sum_chordTerm {N : ℕ → ℕ} {l : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2))) :
    Tendsto (fun n => ∑ k ∈ Icc 4 n, chordTerm n (N n) d k) atTop (𝓝 (diagonalMean d l)) := by
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨B, hB, hB'⟩ := exists_sqrt_mul_chordTerm_le hd hN
  rw [← integral_chordDensity hd l]
  simp_rw [← sum_Icc_ite]
  refine tendsto_sum_of_scaling (B := B) hr (fun n k h => ite_eq_right fun h' => by omega) ?_
    fun y hy => ?_
  · filter_upwards [hB'] with n hn k hk
    split_ifs with h
    · rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (chordTerm_nonneg _ _ _ _))]
      exact hn k (by omega) h.2
    · rw [mul_zero, abs_zero]; positivity
  · obtain ⟨h1, h2⟩ := ceil_sqrt hy
    have h3 := tendsto_sqrt_mul_chordTerm d hy hN h1
    have h4 : 1 / (2 * y) * Real.exp (-(y ^ 2 / 2)) * Real.exp (y * l) *
        (1 / d.factorial * (y ^ 2 / 2) ^ d) * Real.exp (-(y ^ 2)) *
        Real.exp (-(y ^ 2 / 2)) = chordDensity d l y := by
      have h5 : l * y - 2 * y ^ 2 = -(y ^ 2 / 2) + y * l + -(y ^ 2) + -(y ^ 2 / 2) := by ring
      have h6 : (y ^ 2 / 2) ^ d = y ^ (2 * d - 1) * y / 2 ^ d := by
        rw [div_pow, ← pow_mul, ← pow_succ]; congr 2; omega
      rw [chordDensity, h5, Real.exp_add, Real.exp_add, Real.exp_add, h6, pow_succ (2 : ℝ) d]
      field_simp
    rw [h4] at h3
    refine h3.congr' ?_
    filter_upwards [h2] with n hn
    rw [ite_eq_left hn]

/-- The terms of the sum in (8.4). -/
noncomputable def expTerm (d : ℕ) (l : ℝ) (n k : ℕ) : ℝ :=
  1 / (2 ^ (d + 1) * d.factorial * (n : ℝ) ^ d) *
    ((k : ℝ) ^ (2 * d - 1) * (1 + l / √n) ^ k * Real.exp (-(2 * (k : ℝ) ^ 2 / n)))

theorem sqrt_mul_expTerm {d : ℕ} (hd : 1 ≤ d) (l : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    √(n : ℝ) * expTerm d l n k = 1 / (2 ^ (d + 1) * d.factorial) *
      (((k : ℝ) / √n) ^ (2 * d - 1) * (1 + l / √n) ^ k *
        Real.exp (-(2 * ((k : ℝ) / √n) ^ 2))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hr2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have h1 : (n : ℝ) ^ d = √(n : ℝ) ^ (2 * d - 1) * √(n : ℝ) := by
    rw [← pow_succ, ← hr2, ← pow_mul]; congr 1
    · rw [hr2]
    · omega
  have h2 : 2 * (k : ℝ) ^ 2 / n = 2 * ((k : ℝ) / √n) ^ 2 := by rw [div_pow, hr2]; ring
  rw [expTerm, h2, h1, div_pow (k : ℝ) _ (2 * d - 1)]
  generalize (1 + l / √(n : ℝ)) ^ k = w
  field_simp

theorem tendsto_sum_expTerm {d : ℕ} (hd : 1 ≤ d) (l : ℝ) :
    Tendsto (fun n => ∑ k ∈ Icc 4 n, expTerm d l n k) atTop (𝓝 (diagonalMean d l)) := by
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨B, hB, hB'⟩ := exists_pow_mul_exp_le (2 * d - 1) |l|
  rw [← integral_chordDensity hd l]
  simp_rw [← sum_Icc_ite]
  refine tendsto_sum_of_scaling (B := B) hr (fun n k h => ite_eq_right fun h' => by omega) ?_
    fun y hy => ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn k hk
    split_ifs with h
    swap
    · rw [mul_zero, abs_zero]; positivity
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hr0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    rw [sqrt_mul_expTerm hd l hn]
    set y := (k : ℝ) / √(n : ℝ) with hy
    have hy0 : 0 ≤ y := by positivity
    have h1 : |(1 + l / √(n : ℝ)) ^ k| ≤ Real.exp (|l| * y) := by
      rw [abs_pow]
      have h2 : |1 + l / √(n : ℝ)| ≤ Real.exp (|l| / √(n : ℝ)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_one, abs_div, abs_of_pos hr0]
        linarith [Real.add_one_le_exp (|l| / √(n : ℝ))]
      calc |1 + l / √(n : ℝ)| ^ k ≤ Real.exp (|l| / √(n : ℝ)) ^ k := by gcongr
        _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; rw [hy]; ring
    have h3 : 1 / (2 ^ (d + 1) * (d.factorial : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h4 : (1 : ℝ) ≤ d.factorial := by exact_mod_cast d.factorial_pos
      have h5 : (1 : ℝ) ≤ 2 ^ (d + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) <
      1 / (2 ^ (d + 1) * (d.factorial : ℝ))), abs_of_nonneg (pow_nonneg hy0 _), Real.abs_exp]
    calc 1 / (2 ^ (d + 1) * (d.factorial : ℝ)) *
          (y ^ (2 * d - 1) * |(1 + l / √(n : ℝ)) ^ k| * Real.exp (-(2 * y ^ 2)))
        ≤ 1 * (y ^ (2 * d - 1) * Real.exp (|l| * y) * Real.exp (-(y ^ 2 / 2))) := by
          gcongr
          nlinarith [sq_nonneg y]
      _ = y ^ (2 * d - 1) * Real.exp (|l| * y - y ^ 2 / 2) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ _ := hB' y hy0
  · obtain ⟨h1, h2⟩ := ceil_sqrt hy
    have hr' : Tendsto (fun n : ℕ => l / √(n : ℝ)) atTop (𝓝 0) := hr.const_div_atTop l
    have h3 : Tendsto (fun n : ℕ => (1 + l / √(n : ℝ)) ^ ⌈y * √(n : ℝ)⌉₊) atTop
        (𝓝 (Real.exp (y * l))) := by
      refine tendsto_one_add_pow_exp hr' ((h1.mul_const l).congr fun n => ?_)
      ring
    have h4 := (((h1.pow (2 * d - 1)).mul h3).mul ((Real.continuous_exp.tendsto _).comp
      ((h1.pow 2).const_mul 2).neg)).const_mul (1 / (2 ^ (d + 1) * (d.factorial : ℝ)))
    have h5 : 1 / (2 ^ (d + 1) * (d.factorial : ℝ)) * (y ^ (2 * d - 1) * Real.exp (y * l) *
        Real.exp (-(2 * y ^ 2))) = chordDensity d l y := by
      rw [chordDensity, sub_eq_add_neg, Real.exp_add, mul_comm l y]; ring
    rw [h5] at h4
    refine h4.congr' ?_
    filter_upwards [h2, eventually_gt_atTop 0] with n hn hn0
    rw [ite_eq_left hn, sqrt_mul_expTerm hd l hn0]
    rfl

end Erdos1960.Diagonal
