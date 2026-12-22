module

public import Erdos1960.Basic.RiemannSum
public import Erdos1960.Model.Asymptotic
public import Erdos1960.Section3.Limits
public import Mathlib.Analysis.SpecialFunctions.Choose

/-! # Section 8: the terms of (8.3) and of (8.4)

For `N = (n + λ√n)/2 + o(√n)`, the term of the order `k` in (8.3) and the corresponding term of
(8.4) have a quotient that tends to `1` when `k` tends to infinity with `k = O(√n)`. The factor
`e^{-2k²/n}` of (8.4) is the product of `e^{-k²/2n}`, from the choice of the points, of `e^{-k²/n}`,
from the edges of the cycle, and of `e^{-k²/2n}`, from the condition that no other diagonal of the
cycle belongs to the graph. -/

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

/-- A `k`-gon has `k(k-3)/2` diagonals, which are the pairs of its points that are not its edges. -/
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

/-- `binom(n, k) (k - 1)! = n (n - 1) ⋯ (n - k + 1) / k`. -/
theorem choose_mul_factorial (hk : 1 ≤ k) :
    (n.choose k : ℝ) * (k - 1).factorial = (n.descFactorial k : ℝ) / k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.add_sub_cancel, Nat.factorial_succ]
  have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at this ⊢
  field_simp

/-- The quotient of `binom(M - t, N)` and `binom(M, N)`, as a quotient of falling factorials. -/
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

/-- The factors of the term of the order `k` in (8.3): the choice of the cycle, the choice of the
`d` diagonals, the presence of these `k + d` edges, and the absence of the other diagonals. -/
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

/-- The term of the order `k` in (8.4). -/
noncomputable def expTerm (d : ℕ) (l : ℝ) (n k : ℕ) : ℝ :=
  1 / (2 ^ (d + 1) * d.factorial * (n : ℝ) ^ d) *
    ((k : ℝ) ^ (2 * d - 1) * (1 + l / √n) ^ k * Real.exp (-(2 * (k : ℝ) ^ 2 / n)))

/-- `logFalling a b = -b² / 2a + o(1)` when `b` is at most of the order of `σ`, and `a` of the order
of `σ²`, for some `σ` that tends to infinity. -/
theorem tendsto_logFalling_add_sq {σ a : ℕ → ℝ} {b : ℕ → ℕ} {α B : ℝ} (hα : 0 < α)
    (hσ : Tendsto σ atTop atTop) (hb : ∀ᶠ n in atTop, (b n : ℝ) / σ n ≤ B)
    (ha : Tendsto (fun n => a n / σ n ^ 2) atTop (𝓝 α)) :
    Tendsto (fun n => logFalling (a n) (b n) + (b n : ℝ) ^ 2 / (2 * a n)) atTop (𝓝 0) := by
  have hσ' : Tendsto (fun n => (σ n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hσ
  have h1 : Tendsto (fun n => B * (σ n)⁻¹ / (a n / σ n ^ 2)) atTop (𝓝 0) := by
    have := (hσ'.const_mul B).div ha hα.ne'
    rwa [mul_zero, zero_div] at this
  have h2 : Tendsto (fun n => B ^ 3 * (σ n)⁻¹ / (a n / σ n ^ 2) ^ 2) atTop (𝓝 0) := by
    have := (hσ'.const_mul (B ^ 3)).div (ha.pow 2) (pow_pos hα 2).ne'
    rwa [mul_zero, zero_div] at this
  refine squeeze_zero_norm' ?_ (by simpa using h1.add h2)
  filter_upwards [hσ.eventually_gt_atTop 0, ha.eventually_const_lt hα,
    h1.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2), hb] with n hn hn' hn'' hbn
  have ha0 : 0 < a n := by
    have := mul_pos hn' (pow_pos hn 2)
    rwa [div_mul_cancel₀ _ (pow_pos hn 2).ne'] at this
  rw [div_le_iff₀ hn] at hbn
  have e1 : B * (σ n)⁻¹ / (a n / σ n ^ 2) = B * σ n / a n := by field_simp
  have e2 : B ^ 3 * (σ n)⁻¹ / (a n / σ n ^ 2) ^ 2 = (B * σ n) ^ 3 / a n ^ 2 := by field_simp
  rw [e1] at hn''
  rw [e1, e2, Real.norm_eq_abs]
  refine (Real.abs_logFalling_add_le ha0 ?_).trans ?_
  · rw [div_lt_iff₀ ha0] at hn''; linarith
  · gcongr

/-- `(1 + δ_n)^{t_n}` and `e^{t_n δ_n}` have a quotient that tends to `1` when `δ_n → 0` and
`t_n δ_n` is bounded. -/
theorem tendsto_one_add_pow_mul_exp {δ : ℕ → ℝ} {t : ℕ → ℕ} {B : ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (h : ∀ᶠ n in atTop, |t n * δ n| ≤ B) :
    Tendsto (fun n => (1 + δ n) ^ t n * Real.exp (-(t n * δ n))) atTop (𝓝 1) := by
  have hδ' : Tendsto (fun n => |δ n|) atTop (𝓝 0) := by simpa using hδ.abs
  have h1 : Tendsto (fun n => t n * Real.log (1 + δ n) - t n * δ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hδ'.const_mul (2 * B))
    filter_upwards [h, hδ'.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n h2 h3
    have h4 := (abs_lt.1 h3).1
    have h5 : 0 < 1 + δ n := by linarith
    have h6 := Real.log_le_sub_one_of_pos h5
    have h7 := Real.one_sub_inv_le_log_of_pos h5
    have h8 : 1 - (1 + δ n)⁻¹ = δ n - δ n ^ 2 / (1 + δ n) := by field_simp; ring
    have h9 : δ n ^ 2 / (1 + δ n) ≤ 2 * δ n ^ 2 := by
      rw [div_le_iff₀ h5]; nlinarith [sq_nonneg (δ n)]
    have h10 : |Real.log (1 + δ n) - δ n| ≤ 2 * |δ n| ^ 2 := by
      rw [sq_abs, abs_le]; constructor <;> nlinarith [sq_nonneg (δ n)]
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    calc |(t n : ℝ)| * |Real.log (1 + δ n) - δ n| ≤ |(t n : ℝ)| * (2 * |δ n| ^ 2) := by gcongr
      _ = 2 * |t n * δ n| * |δ n| := by rw [abs_mul]; ring
      _ ≤ 2 * B * |δ n| := by gcongr
  have h2 := (Real.continuous_exp.tendsto _).comp h1
  rw [Real.exp_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hδ.eventually_const_lt (by norm_num : (-1 : ℝ) < 0)] with n hn
  simp only [Function.comp]
  rw [sub_eq_add_neg, Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos (by linarith) _)]

/-! ### The quotient of the terms of (8.3) and of (8.4) -/

section quotient

variable {N k : ℕ → ℕ} {l : ℝ}

/-- If `N = (n + λ√n)/2 + o(√n)` then `N ~ n/2`. -/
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

/-- The term of the order `k` in (8.3) and the corresponding term of (8.4) have a quotient that
tends to `1`, for every sequence `k = k(n)` that tends to infinity with `k = O(√n)`.

The factors of (8.3) are compared one by one, with `p = N / binom(n, 2)`. The number of the choices
of the points gives `e^{-k²/2n}`, and `(n p)^k` gives `(1 + λ/√n)^k`. The choice of `d` diagonals
gives `(k²/2n)^d / d!`. That the edges of the cycle belong to the graph gives, besides `p^k`, the
factor `e^{-k²/n}`, and that the other `k(k - 3)/2 - d` diagonals do not belong to the graph gives
the factor `e^{-k²/2n}`. The product of the three exponentials is `e^{-2k²/n}`. -/
theorem tendsto_chordTerm_div_expTerm {d : ℕ} (hd : 1 ≤ d)
    (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2)))
    (hk : Tendsto k atTop atTop) {A : ℝ} (hkA : ∀ᶠ n in atTop, (k n : ℝ) / √n ≤ A) :
    Tendsto (fun n => chordTerm n (N n) d (k n) / expTerm d l n (k n)) atTop (𝓝 1) := by
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hr' : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn' : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hn
  have hk1 : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hk' : Tendsto (fun n => (k n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hk1
  have hrr : ∀ {n : ℕ}, 0 < n → 0 < √(n : ℝ) ∧ √(n : ℝ) ^ 2 = n := fun {n} h => by
    have h : (0 : ℝ) < n := by exact_mod_cast h
    exact ⟨Real.sqrt_pos.2 h, Real.sq_sqrt h.le⟩
  have hNn := tendsto_div_of_window hN
  have hadm : Admissible N := admissible_of_tendsto_div hNn
  have hMn : Tendsto (fun n : ℕ => (n.choose 2 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
    have := (hn'.const_sub 1).div_const 2
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n h
    have h : (0 : ℝ) < n := by exact_mod_cast h
    rw [Nat.cast_choose_two]
    field_simp
  -- `k² / n` is bounded, and `k / n` tends to `0`
  have hκ : ∀ᶠ n in atTop, |(k n : ℝ) / √n| ≤ A := by
    filter_upwards [hkA] with n h
    rwa [abs_of_nonneg (by positivity)]
  have hκ2 : ∀ᶠ n in atTop, |(k n : ℝ) ^ 2 / n| ≤ A ^ 2 := by
    filter_upwards [hkA, eventually_gt_atTop 0] with n h h0
    rw [abs_of_nonneg (by positivity), ← (hrr h0).2, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) h 2
  have hkn : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 0) := by
    refine (bdd_le_mul_tendsto_zero' A hκ hr').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n h
    obtain ⟨h1, h2⟩ := hrr h
    nth_rw 3 [← h2]
    field_simp
  -- the number `k + d` of the edges
  have hsn : Tendsto (fun n : ℕ => ((k n + d : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    have := hkn.add (hn'.const_mul (d : ℝ))
    rw [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    push_cast
    ring
  have hs : ∀ᶠ n : ℕ in atTop, ((k n + d : ℕ) : ℝ) / √n ≤ A + 1 := by
    have h1 : Tendsto (fun n : ℕ => (d : ℝ) * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using hr'.const_mul (d : ℝ)
    filter_upwards [hkA, h1.eventually_lt_const one_pos] with n h2 h3
    push_cast
    rw [add_div, div_eq_mul_inv (d : ℝ)]
    linarith
  -- the number of the diagonals
  have hQ : ∀ᶠ n in atTop, ((k n * (k n - 3) / 2 : ℕ) : ℝ) = k n * (k n - 3) / 2 := by
    filter_upwards [hk.eventually_ge_atTop 3] with n h3
    have h4 : (2 : ℝ) * ((k n * (k n - 3) / 2 : ℕ) : ℝ) = k n * (k n - 3) := by
      have := (two_mul_diagonals h3).2
      have h5 : ((k n - 3 : ℕ) : ℝ) = k n - 3 := by push_cast [Nat.cast_sub h3]; ring
      rw [← h5]
      exact_mod_cast this
    linarith
  have hdq : ∀ᶠ n in atTop, d ≤ k n * (k n - 3) / 2 := by
    filter_upwards [hk.eventually_ge_atTop (d + 4)] with n h
    have h1 := Nat.mul_le_mul h (show d + 1 ≤ k n - 3 by omega)
    have h2 : 2 * d ≤ (d + 4) * (d + 1) := by nlinarith
    omega
  -- the number of the other diagonals
  set t : ℕ → ℕ := fun n => (k n).choose 2 - (k n + d) with ht_def
  have ht : ∀ᶠ n in atTop, (t n : ℝ) = k n ^ 2 / 2 - (3 / 2 * k n + d) := by
    filter_upwards [hdq, hQ, hk.eventually_ge_atTop 3] with n h h' h3
    have h4 : t n = k n * (k n - 3) / 2 - d := by
      have := (two_mul_diagonals h3).1
      simp only [ht_def]; omega
    rw [h4, Nat.cast_sub h, h']; ring
  have htn : ∀ᶠ n in atTop, (t n : ℝ) / n ≤ A ^ 2 := by
    filter_upwards [ht, hκ2] with n h1 h2
    refine le_trans ?_ ((le_abs_self _).trans h2)
    rw [h1]
    gcongr
    have : (0 : ℝ) ≤ k n := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    nlinarith [sq_nonneg (k n : ℝ)]
  have htn' : ∀ᶠ n in atTop, |(t n : ℝ) / n| ≤ A ^ 2 := by
    filter_upwards [htn] with n h
    rwa [abs_of_nonneg (by positivity)]
  have hsN : ∀ᶠ n in atTop, k n + d ≤ N n := by
    filter_upwards [hsn.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
      hNn.eventually_const_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2), eventually_gt_atTop 0]
      with n h1 h2 h
    have h : (0 : ℝ) < n := by exact_mod_cast h
    have := h1.trans h2
    rw [div_lt_div_iff_of_pos_right h] at this
    exact_mod_cast this.le
  have htM : ∀ᶠ n in atTop, t n ≤ n.choose 2 - N n := by
    filter_upwards [htn, hNn.eventually_lt_const (by norm_num : (1 / 2 : ℝ) < 1),
      eventually_gt_atTop 0, hn.eventually_ge_atTop (2 * (A ^ 2 + 1) + 1), hadm]
      with n h1 h2 h h3 h4
    have h : (0 : ℝ) < n := by exact_mod_cast h
    rw [div_lt_iff₀ h] at h2
    rw [div_le_iff₀ h] at h1
    have h5 : (t n : ℝ) ≤ ((n.choose 2 - N n : ℕ) : ℝ) := by
      rw [Nat.cast_sub h4, Nat.cast_choose_two]
      nlinarith
    exact_mod_cast h5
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
  have hδ := tendsto_sqrt_mul_sub hN
  have hδ' : Tendsto (fun n : ℕ => (n : ℝ) * ((N n : ℝ) / n.choose 2)) atTop (𝓝 1) := by
    have := (hr'.mul hδ).add_const 1
    rw [zero_mul, zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n h
    rw [inv_mul_cancel_left₀ (hrr h).1.ne']; ring
  have hw : Tendsto (fun n : ℕ => 1 + l / √(n : ℝ)) atTop (𝓝 1) := by
    simpa using (hr.const_div_atTop l).const_add 1
  -- the choice of the points
  have F1 : Tendsto (fun n : ℕ => Real.exp (logFalling n (k n)) *
      Real.exp ((k n : ℝ) ^ 2 / (2 * n))) atTop (𝓝 1) := by
    have h1 := tendsto_logFalling_add_sq (σ := fun n : ℕ => √(n : ℝ)) (a := fun n : ℕ => (n : ℝ))
      one_pos hr hkA ((tendsto_const_nhds (x := (1 : ℝ))).congr' ?_)
    · have h2 := (Real.continuous_exp.tendsto _).comp h1
      rw [Real.exp_zero] at h2
      exact h2.congr fun n => Real.exp_add _ _
    · filter_upwards [eventually_gt_atTop 0] with n h
      rw [(hrr h).2, div_self]
      exact_mod_cast h.ne'
  -- `(n p)^k` and `(1 + λ/√n)^k`
  have F2 : Tendsto (fun n : ℕ => ((n : ℝ) * ((N n : ℝ) / n.choose 2)) ^ k n /
      (1 + l / √(n : ℝ)) ^ k n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * ((N n : ℝ) / n.choose 2) / (1 + l / √(n : ℝ)) - 1)
        atTop (𝓝 0) := by
      have := (hδ'.div hw one_ne_zero).sub_const 1
      rwa [div_one, sub_self] at this
    have h2 : Tendsto (fun n : ℕ => (√(n : ℝ) * (n * ((N n : ℝ) / n.choose 2) - 1) - l) /
        (1 + l / √(n : ℝ))) atTop (𝓝 0) := by
      have := (hδ.sub_const l).div hw one_ne_zero
      rwa [sub_self, zero_div] at this
    have h3 := tendsto_one_add_pow_exp (k := k) h1
      ((bdd_le_mul_tendsto_zero' A hκ h2).congr' ?_)
    · rw [Real.exp_zero] at h3
      refine h3.congr fun n => ?_
      rw [add_sub_cancel, div_pow]
    · filter_upwards [eventually_gt_atTop 0, hw.eventually_const_lt one_pos] with n h h'
      have h4 := (hrr h).1
      have h5 : √(n : ℝ) * (n * ((N n : ℝ) / n.choose 2) - 1) - l =
          √(n : ℝ) * (n * ((N n : ℝ) / n.choose 2) - (1 + l / √(n : ℝ))) := by field_simp; ring
      rw [h5, div_sub_one h'.ne']
      generalize 1 + l / √(n : ℝ) = w at *
      field_simp
  -- the choice of the `d` diagonals
  have F3 : Tendsto (fun n => ((k n * (k n - 3) / 2).choose d : ℝ) *
      ((N n : ℝ) / n.choose 2) ^ d * (2 ^ d * d.factorial * (n : ℝ) ^ d / (k n : ℝ) ^ (2 * d)))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => k n * (k n - 3) / 2) atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ hk
      filter_upwards [hk.eventually_ge_atTop 5] with n h
      have := Nat.mul_le_mul_left (k n) (show 2 ≤ k n - 3 by omega)
      omega
    have h2 : Tendsto (fun q : ℕ => (q.choose d : ℝ) * d.factorial / (q : ℝ) ^ d) atTop
        (𝓝 1) := by
      have hd0 : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
      refine ((Asymptotics.isEquivalent_iff_tendsto_one ?_).1 (isEquivalent_choose d)).congr' ?_
      · filter_upwards [eventually_gt_atTop 0] with q hq0
        have : (0 : ℝ) < q := by exact_mod_cast hq0
        positivity
      · filter_upwards [eventually_gt_atTop 0] with q hq0
        have : (0 : ℝ) < q := by exact_mod_cast hq0
        simp only [Pi.div_apply]
        field_simp
    have h3 : Tendsto (fun n => 2 * ((k n * (k n - 3) / 2 : ℕ) : ℝ) / (k n : ℝ) ^ 2) atTop
        (𝓝 1) := by
      have := (hk'.const_mul 3).const_sub 1
      rw [mul_zero, sub_zero] at this
      refine this.congr' ?_
      filter_upwards [hQ, hk.eventually_ge_atTop 1] with n h h'
      have : (0 : ℝ) < k n := by exact_mod_cast h'
      rw [h]
      field_simp
    have h4 := ((h2.comp h1).mul (h3.pow d)).mul (hδ'.pow d)
    simp only [one_pow, mul_one] at h4
    refine h4.congr' ?_
    filter_upwards [h1.eventually_gt_atTop 0, hk.eventually_ge_atTop 1] with n h h'
    have : (0 : ℝ) < k n := by exact_mod_cast h'
    have : (0 : ℝ) < ((k n * (k n - 3) / 2 : ℕ) : ℝ) := by exact_mod_cast h
    simp only [Function.comp]
    generalize ((k n * (k n - 3) / 2 : ℕ) : ℝ) = q at *
    rw [div_pow, mul_pow, mul_pow, pow_mul]
    field_simp
  -- the edges that belong to the graph
  have F4 : Tendsto (fun n => Real.exp (logFalling (N n) (k n + d) -
      logFalling (n.choose 2 : ℕ) (k n + d)) * Real.exp ((k n : ℝ) ^ 2 / n)) atTop (𝓝 1) := by
    have h1 := tendsto_logFalling_add_sq (σ := fun n : ℕ => √(n : ℝ)) (a := fun n : ℕ => (N n : ℝ))
      (by norm_num) hr hs (hNn.congr' ?_)
    swap
    · filter_upwards [eventually_gt_atTop 0] with n h
      rw [(hrr h).2]
    have h2 := tendsto_logFalling_add_sq (σ := fun n : ℕ => (n : ℝ))
      (a := fun n : ℕ => ((n.choose 2 : ℕ) : ℝ)) (by norm_num) hn
      (hsn.eventually_le_const one_pos) hMn
    have h3 : Tendsto (fun n : ℕ => (((k n + d : ℕ) : ℝ) / n) ^ 2 /
        (2 * ((n.choose 2 : ℝ) / (n : ℝ) ^ 2))) atTop (𝓝 0) := by
      have := (hsn.pow 2).div (hMn.const_mul 2) (by norm_num)
      rwa [zero_pow two_ne_zero, zero_div] at this
    have h4 : Tendsto (fun n : ℕ => ((k n : ℝ) ^ 2 / n) * (1 - 1 / (2 * ((N n : ℝ) / n))))
        atTop (𝓝 0) := by
      refine bdd_le_mul_tendsto_zero' _ hκ2 ?_
      have := ((tendsto_const_nhds (x := (1 : ℝ))).div (hNn.const_mul 2) (by norm_num)).const_sub 1
      norm_num at this
      simpa using this
    have h5 : Tendsto (fun n : ℕ => (2 * d * ((k n : ℝ) / n) + d ^ 2 * (n : ℝ)⁻¹) /
        (2 * ((N n : ℝ) / n))) atTop (𝓝 0) := by
      have := ((hkn.const_mul (2 * d : ℝ)).add (hn'.const_mul (d ^ 2 : ℝ))).div
        (hNn.const_mul 2) (by norm_num)
      rwa [mul_zero, mul_zero, add_zero, zero_div] at this
    have h6 := (((h1.sub h2).add h3).add h4).sub h5
    rw [sub_zero, add_zero, add_zero, sub_zero] at h6
    have h7 := (Real.continuous_exp.tendsto _).comp h6
    rw [Real.exp_zero] at h7
    refine h7.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hNn.eventually_const_lt (by norm_num : (0 : ℝ) < 1 / 2),
      hMn.eventually_const_lt (by norm_num : (0 : ℝ) < 1 / 2)] with n h h' h''
    have h : (0 : ℝ) < n := by exact_mod_cast h
    have h8 : (0 : ℝ) < N n := (div_pos_iff_of_pos_right h).1 h'
    have h9 : (0 : ℝ) < n.choose 2 := (div_pos_iff_of_pos_right (by positivity)).1 h''
    simp only [Function.comp]
    rw [← Real.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  -- the diagonals that do not belong to the graph
  have F5 : Tendsto (fun n => (((n.choose 2 - N n : ℕ) : ℝ) / (n.choose 2 - (k n + d) : ℕ)) ^
      t n * Real.exp ((k n : ℝ) ^ 2 / (2 * n))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => ((N n : ℝ) / n - ((k n + d : ℕ) : ℝ) / n) /
        (((n.choose 2 - (k n + d) : ℕ) : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 1) := by
      have := (hNn.sub hsn).div hMs (by norm_num)
      rwa [sub_zero, div_self (by norm_num)] at this
    set g : ℕ → ℝ := fun n : ℕ => ((N n : ℝ) / n - ((k n + d : ℕ) : ℝ) / n) /
      (((n.choose 2 - (k n + d) : ℕ) : ℝ) / (n : ℝ) ^ 2) with hg
    have h2 : ∀ᶠ n : ℕ in atTop, (((n.choose 2 - N n : ℕ) : ℝ) / (n.choose 2 - (k n + d) : ℕ)) =
        1 + -((n : ℝ)⁻¹ * g n) := by
      filter_upwards [hMs.eventually_const_lt (by norm_num : (0 : ℝ) < 1 / 2),
        eventually_gt_atTop 0, hadm, hsN] with n h h0 h1 h2
      have h0 : (0 : ℝ) < n := by exact_mod_cast h0
      have h := (div_pos_iff_of_pos_right (by positivity)).1 h
      simp only [hg]
      rw [Nat.cast_sub h1, Nat.cast_sub (h2.trans h1)]
      rw [Nat.cast_sub (h2.trans h1)] at h
      field_simp
      ring
    have h3 := tendsto_one_add_pow_mul_exp (δ := fun n : ℕ => -((n : ℝ)⁻¹ * g n)) (t := t)
      (B := A ^ 2 * 2) (by simpa using (hn'.mul h1).neg) ?_
    swap
    · filter_upwards [htn', h1.abs.eventually_le_const (by norm_num : |(1 : ℝ)| < 2)] with n h h'
      calc |(t n : ℝ) * -((n : ℝ)⁻¹ * g n)| = |(t n : ℝ) / n| * |g n| := by
            rw [← abs_mul, ← abs_neg]; congr 1; ring
        _ ≤ A ^ 2 * 2 := by gcongr
    have h4 : Tendsto (fun n => -((t n : ℝ) / n * (g n - 1)) +
        (3 / 2 * ((k n : ℝ) / n) + d * (n : ℝ)⁻¹)) atTop (𝓝 0) := by
      have h5 : Tendsto (fun n => g n - 1) atTop (𝓝 0) := by simpa using h1.sub_const 1
      have h6 := (hkn.const_mul (3 / 2)).add (hn'.const_mul (d : ℝ))
      have := (bdd_le_mul_tendsto_zero' _ htn' h5).neg.add h6
      simpa using this
    have h5 := h3.mul ((Real.continuous_exp.tendsto _).comp h4)
    rw [Real.exp_zero, one_mul] at h5
    refine h5.congr' ?_
    filter_upwards [h2, ht, eventually_gt_atTop 0] with n h h' h0
    have h0 : (0 : ℝ) < n := by exact_mod_cast h0
    simp only [Function.comp]
    rw [h, mul_assoc, ← Real.exp_add]
    congr 2
    rw [h']
    field_simp
    ring
  have F6 : Tendsto (fun n => Real.exp (logFalling (n.choose 2 - N n : ℕ) (t n) -
      logFalling (n.choose 2 - (k n + d) : ℕ) (t n))) atTop (𝓝 1) := by
    have h1 := (tendsto_logFalling_add_sq (σ := fun n : ℕ => (n : ℝ))
      (a := fun n : ℕ => ((n.choose 2 - N n : ℕ) : ℝ)) (by norm_num) hn htn hMN).sub
      (tendsto_logFalling_add_sq (σ := fun n : ℕ => (n : ℝ))
      (a := fun n : ℕ => ((n.choose 2 - (k n + d) : ℕ) : ℝ)) (by norm_num) hn htn hMs)
    have h2 : Tendsto (fun n : ℕ => ((t n : ℝ) / n) ^ 2 *
        (1 / (2 * (((n.choose 2 - (k n + d) : ℕ) : ℝ) / (n : ℝ) ^ 2)) -
          1 / (2 * (((n.choose 2 - N n : ℕ) : ℝ) / (n : ℝ) ^ 2)))) atTop (𝓝 0) := by
      refine bdd_le_mul_tendsto_zero' ((A ^ 2) ^ 2) ?_ ?_
      · filter_upwards [htn'] with n h
        rw [abs_pow]; gcongr
      · have := ((tendsto_const_nhds (x := (1 : ℝ))).div (hMs.const_mul 2) (by norm_num)).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div (hMN.const_mul 2) (by norm_num))
        rwa [sub_self] at this
    have h3 := h1.add h2
    rw [sub_zero, add_zero] at h3
    have h4 := (Real.continuous_exp.tendsto _).comp h3
    rw [Real.exp_zero] at h4
    refine h4.congr' ?_
    filter_upwards [hMs.eventually_const_lt (by norm_num : (0 : ℝ) < 1 / 2),
      hMN.eventually_const_lt (by norm_num : (0 : ℝ) < 1 / 2), eventually_gt_atTop 0]
      with n h h' h0
    have h0 : (0 : ℝ) < n := by exact_mod_cast h0
    have h := (div_pos_iff_of_pos_right (by positivity)).1 h
    have h' := (div_pos_iff_of_pos_right (by positivity)).1 h'
    simp only [Function.comp]
    congr 1
    field_simp
    ring
  have F := (((F1.mul F2).mul F3).mul F4).mul (F5.mul F6)
  simp only [mul_one] at F
  refine F.congr' ?_
  filter_upwards [hk.eventually_ge_atTop 3, hkn.eventually_lt_const one_pos, hsN, hadm, hdq, htM,
    eventually_gt_atTop 0, hw.eventually_const_lt one_pos] with n h1 h2 h3 h4 h5 h6 h7 h8
  have h7 : (0 : ℝ) < n := by exact_mod_cast h7
  rw [div_lt_one h7] at h2
  have h9 := (two_mul_diagonals h1).1
  have hk0 : (0 : ℝ) < k n := by exact_mod_cast (by omega : 0 < k n)
  rw [chordTerm_eq h1 (by exact_mod_cast h2.le) h3 h4 (by omega) h6, expTerm]
  have h10 : Real.exp (-(2 * (k n : ℝ) ^ 2 / n)) = (Real.exp ((k n : ℝ) ^ 2 / (2 * n)) *
      Real.exp ((k n : ℝ) ^ 2 / n) * Real.exp ((k n : ℝ) ^ 2 / (2 * n)))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_neg]
    congr 1; field_simp; ring
  have h11 : (k n : ℝ) ^ (2 * d) = (k n : ℝ) ^ (2 * d - 1) * k n := by
    rw [← pow_succ]; congr 1; omega
  rw [h10, h11, pow_succ (2 : ℝ) d]
  have h12 : 0 < (1 + l / √(n : ℝ)) ^ k n := pow_pos h8 _
  generalize (1 + l / √(n : ℝ)) ^ k n = w at *
  generalize Real.exp (logFalling (n.choose 2 - N n : ℕ) (t n) -
    logFalling (n.choose 2 - (k n + d) : ℕ) (t n)) = e6
  simp only [ht_def]
  field_simp

end quotient

end Erdos1960.Diagonal
