module

public import Erdos1960.Model.Isolated
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Probability.Distributions.Beta

/-! # Section 2: the probability that given subgraphs are isolated, for every number of edges

The probability `isoProb n N v e` that given subgraphs with `v` points and `e` edges are isolated
is at most a constant times the greatest value of `p^e (1 - p)^{s-e}`, where `s` is the number of
the pairs with an endpoint in the subgraphs. This holds for every number `N` of edges, with no
condition on `v`, and it comes from the integral `∫₀¹ x^a (1 - x)^b dx`. For a tree with many points
the probability increases with `N` below `n/2`, and decreases above `n/2`, by a factor whose
logarithm is of the order `k/n` for each edge. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N : ℕ}

/-- `∫₀¹ x^a (1 - x)^b dx = 1 / ((a + b + 1) binom(a + b, a))`. -/
theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b = 1 / ((a + b + 1) * (a + b).choose a) := by
  have h1 := Complex.betaIntegral_eval_nat_add_one_right (u := (a + 1 : ℂ)) (by
    simp; positivity) b
  have h2 : Complex.betaIntegral (a + 1 : ℂ) (b + 1) =
      ((∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [Complex.cpow_natCast]
  rw [h2] at h1
  have h3 : ∏ j ∈ range (b + 1), ((a + 1 : ℂ) + j) = ((a + 1).ascFactorial (b + 1) : ℕ) := by
    rw [Nat.ascFactorial_eq_prod_range]
    push_cast
    rfl
  rw [h3] at h1
  have h4 : (∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b) =
      (b.factorial : ℝ) / ((a + 1).ascFactorial (b + 1) : ℕ) := by
    refine Complex.ofReal_injective ?_
    rw [h1]
    push_cast
    rfl
  rw [h4]
  have h5 := Nat.factorial_mul_ascFactorial a (b + 1)
  have h6 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h6
  rw [div_eq_div_iff (by positivity) (by
    have := Nat.choose_pos (Nat.le_add_right a b); positivity)]
  have h7 : (a.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ h7
  rw [show a + (b + 1) = (a + b) + 1 by ring, Nat.factorial_succ, ← h6] at h5
  have h8 : ((a.factorial * (a + 1).ascFactorial (b + 1) : ℕ) : ℝ) =
      (((a + b + 1) * ((a + b).choose a * a.factorial * b.factorial) : ℕ) : ℝ) :=
    congrArg _ h5
  push_cast at h8
  linarith

/-- A bound of the probability that given subgraphs are isolated which holds for every number of
edges: the greatest value of `p^e (1 - p)^{s-e}` over `0 ≤ p ≤ 1`, where `s` is the number of the
pairs with an endpoint in the subgraphs, times the quotient of the numbers of pairs. -/
theorem isoProb_le_of_forall_le {v e : ℕ} (hve : (n - v).choose 2 + e ≤ n.choose 2) {H : ℝ}
    (hH : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      p ^ e * (1 - p) ^ (n.choose 2 - (n - v).choose 2 - e) ≤ H) :
    isoProb n N v e ≤ (n.choose 2 + 1) / ((n - v).choose 2 + 1) * H := by
  set M := n.choose 2 with hM
  set M' := (n - v).choose 2 with hM'
  have hH0 : 0 ≤ H := le_trans (by positivity) (hH 0 le_rfl zero_le_one)
  unfold isoProb
  split_ifs with he
  swap
  · positivity
  rcases lt_or_ge M' (N - e) with hj | hj
  · rw [Nat.choose_eq_zero_of_lt hj]
    simp only [CharP.cast_eq_zero, zero_div]
    positivity
  have h1 := integral_pow_mul_one_sub_pow N (M - N)
  have h2 := integral_pow_mul_one_sub_pow (N - e) (M' - (N - e))
  rw [show N + (M - N) = M by omega] at h1
  rw [show N - e + (M' - (N - e)) = M' by omega] at h2
  have e1 : (N : ℝ) + ((M - N : ℕ) : ℝ) = M := by
    rw [← Nat.cast_add]; congr 1; omega
  have e2 : ((N - e : ℕ) : ℝ) + ((M' - (N - e) : ℕ) : ℝ) = M' := by
    rw [← Nat.cast_add]; congr 1; omega
  rw [e1] at h1
  rw [e2] at h2
  have h3 : (∫ x in (0 : ℝ)..1, x ^ N * (1 - x) ^ (M - N)) ≤
      ∫ x in (0 : ℝ)..1, H * (x ^ (N - e) * (1 - x) ^ (M' - (N - e))) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
    have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
    have := mul_le_mul_of_nonneg_right (hH x hx.1 hx.2)
      (mul_nonneg (pow_nonneg hx.1 (N - e)) (pow_nonneg hx1 (M' - (N - e))))
    refine le_trans (le_of_eq ?_) this
    rw [show x ^ N = x ^ e * x ^ (N - e) by rw [← pow_add]; congr 1; omega,
      show (1 - x) ^ (M - N) = (1 - x) ^ (M - M' - e) * (1 - x) ^ (M' - (N - e)) by
        rw [← pow_add]; congr 1; omega]
    ring
  rw [intervalIntegral.integral_const_mul, h1, h2] at h3
  have hc1 : (0 : ℝ) < M.choose N := by exact_mod_cast Nat.choose_pos (by omega)
  have hc2 : (0 : ℝ) < M'.choose (N - e) := by exact_mod_cast Nat.choose_pos hj
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)] at h3
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hc1 (by positivity)]
  linarith


/-- `p^e (1 - p)^d ≤ (e / d)^e e^{-e}` for `0 ≤ p ≤ 1`. -/
theorem pow_mul_one_sub_pow_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (e : ℕ) {d : ℕ} (hd : 0 < d) :
    p ^ e * (1 - p) ^ d ≤ ((e : ℝ) / d) ^ e * Real.exp (-e) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simpa using pow_le_one₀ (by linarith) (by linarith)
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h2 : (1 - p) ^ d ≤ Real.exp (-(p * d)) := by
    rw [show -(p * d) = (d : ℝ) * (-p) by ring, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
  have h3 : p * d / e ≤ Real.exp (p * d / e - 1) := by
    linarith [Real.add_one_le_exp (p * d / e - 1)]
  have h4 : (p * d / e) ^ e ≤ Real.exp (p * d - e) := by
    refine (pow_le_pow_left₀ (by positivity) h3 e).trans (le_of_eq ?_)
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp
  calc p ^ e * (1 - p) ^ d ≤ p ^ e * Real.exp (-(p * d)) := by gcongr
    _ = ((e : ℝ) / d) ^ e * ((p * d / e) ^ e * Real.exp (-(p * d))) := by
        rw [← mul_assoc, ← mul_pow]; congr 2; field_simp
    _ ≤ ((e : ℝ) / d) ^ e * (Real.exp (p * d - e) * Real.exp (-(p * d))) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- The arithmetic and the geometric mean of `n - 1, …, n - m`, with the term of the third order. -/
theorem prod_sub_le {n m : ℕ} (hn : m + 1 ≤ n) :
    ∏ i ∈ range m, ((n : ℝ) - (i + 1)) ≤ (n - (m + 1) / 2 : ℝ) ^ m *
      Real.exp (-((m + 1) * m * (m - 1) / (24 * (n : ℝ) ^ 2))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm : (m : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set a : ℝ := n - (m + 1) / 2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have han : a ≤ n := by rw [ha]; linarith
  have hsum : ∀ m : ℕ, ∀ c : ℝ, ∑ i ∈ range m, ((i : ℝ) + 1 - c) ^ 2 =
      m * (m + 1) * (2 * m + 1) / 6 - c * (m * (m + 1)) + m * c ^ 2 := by
    intro m c
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have hP0 : 0 ≤ ∏ i ∈ range m, ((n : ℝ) - (i + 1)) := prod_nonneg fun i hi => by
    have : (i : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.1 hi
    linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : (∏ i ∈ range m, ((n : ℝ) - (i + 1))) ^ 2 =
      ∏ i ∈ range m, (a ^ 2 - ((i : ℝ) + 1 - (m + 1) / 2) ^ 2) := by
    rw [sq]
    nth_rewrite 2 [← prod_range_reflect]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [show m - 1 - i = m - (i + 1) by omega, Nat.cast_sub (by omega), ha]
    push_cast
    ring
  rw [h1]
  have h2 : ∀ i ∈ range m, a ^ 2 - ((i : ℝ) + 1 - (m + 1) / 2) ^ 2 ≤
      a ^ 2 * Real.exp (-(((i : ℝ) + 1 - (m + 1) / 2) ^ 2 / n ^ 2)) := by
    intro i _
    set w := ((i : ℝ) + 1 - (m + 1) / 2) ^ 2
    have hw : 0 ≤ w := sq_nonneg _
    have h3 : a ^ 2 / n ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ ha0.le han 2
    calc a ^ 2 - w ≤ a ^ 2 - a ^ 2 / n ^ 2 * w := by nlinarith
      _ = a ^ 2 * (-(w / n ^ 2) + 1) := by ring
      _ ≤ _ := by gcongr; exact Real.add_one_le_exp _
  refine (prod_le_prod₀ (fun i hi => ?_) h2).trans (le_of_eq ?_)
  · have : (i : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.1 hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [sub_nonneg, ← sq_abs ((i : ℝ) + 1 - _)]
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) 2 <;> rw [ha] <;> linarith
  · rw [prod_mul_distrib, prod_const, card_range, ← Real.exp_sum, sum_neg_distrib, ← sum_div,
      hsum, mul_pow, ← Real.exp_natCast_mul]
    congr 1
    · rw [← pow_mul, ← pow_mul, mul_comm]
    · congr 1
      push_cast
      field_simp
      ring

/-- The quotient of the probabilities `isoProb` for `N + 1` and for `N` edges. -/
theorem isoProb_succ_mul {v e : ℕ} (he : e ≤ N) (hN : N + 1 ≤ n.choose 2) :
    isoProb n (N + 1) v e * (((N : ℝ) + 1 - e) * ((n.choose 2 : ℕ) - N)) =
      isoProb n N v e * (((N : ℝ) + 1) * (((n - v).choose 2 : ℕ) - (N - e))) := by
  have h1 := Nat.choose_succ_right_eq (n.choose 2) N
  have h2 := Nat.choose_succ_right_eq ((n - v).choose 2) (N - e)
  have h1' : ((n.choose 2).choose (N + 1) : ℝ) * (N + 1) =
      (n.choose 2).choose N * ((n.choose 2 : ℕ) - N) := by
    rw [← Nat.cast_sub (by omega)]; exact_mod_cast h1
  have h2' : (((n - v).choose 2).choose (N + 1 - e) : ℝ) * (N + 1 - e) =
      ((n - v).choose 2).choose (N - e) * (((n - v).choose 2 : ℕ) - (N - e)) := by
    rcases le_or_gt (N - e) ((n - v).choose 2) with h | h
    · rw [← Nat.cast_sub he, ← Nat.cast_sub h, show N + 1 - e = N - e + 1 by omega]
      have : (N : ℝ) + 1 - e = ((N - e + 1 : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub he]; ring
      rw [this]; exact_mod_cast h2
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hc0 : ((n.choose 2).choose N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hc1 : ((n.choose 2).choose (N + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [isoProb, isoProb, ite_eq_left he, ite_eq_left (by omega), div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_eq_div_iff hc1 hc0]
  linear_combination ((n.choose 2 : ℕ) - N : ℝ) * (n.choose 2).choose N * h2' -
    ((n - v).choose 2).choose (N - e) * (((n - v).choose 2 : ℕ) - (N - e) : ℝ) * h1'

/-- Steps by one factor give a power of this factor. -/
theorem le_exp_mul_of_step {f : ℕ → ℝ} {κ : ℝ} {N₁ N₂ : ℕ} (h : N₁ ≤ N₂)
    (hf : ∀ N, N₁ ≤ N → N < N₂ → f N ≤ Real.exp (-κ) * f (N + 1)) :
    f N₁ ≤ Real.exp (-(κ * (N₂ - N₁))) * f N₂ := by
  induction N₂, h using Nat.le_induction with
  | base => simp
  | succ N₂ h ih =>
    refine (ih fun N h1 h2 => hf N h1 (by omega)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hf N₂ h (by omega)) (Real.exp_nonneg _)).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast; ring

theorem le_exp_mul_of_step' {f : ℕ → ℝ} {κ : ℝ} {N₁ N₂ : ℕ} (h : N₁ ≤ N₂)
    (hf : ∀ N, N₁ ≤ N → N < N₂ → f (N + 1) ≤ Real.exp (-κ) * f N) :
    f N₂ ≤ Real.exp (-(κ * (N₂ - N₁))) * f N₁ := by
  induction N₂, h using Nat.le_induction with
  | base => simp
  | succ N₂ h ih =>
    refine (hf N₂ h (by omega)).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih fun N h1 h2 => hf N h1 (by omega))
      (Real.exp_nonneg _)).trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast; ring

/-- Below `n/2` the probability that a tree with many points is isolated increases with the number
of edges. -/
theorem isoProb_step_below {b κ : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2) {k : ℕ} (hkn : k ≤ n)
    (hk : 4 ≤ (1 / 2 - b) * k) (hN : ((N + 1 : ℕ) : ℝ) ≤ b * n)
    (hκ : κ = (1 / 2 - b) / 2 * (k / n)) :
    isoProb n N k (k - 1) ≤ Real.exp (-κ) * isoProb n (N + 1) k (k - 1) := by
  rcases lt_or_ge N (k - 1) with he | he
  · have := isoProb_nonneg n (N + 1) k (k - 1)
    rw [isoProb, ite_eq_right (by omega)]
    positivity
  have hb' : 0 < 1 / 2 - b := by linarith
  have hk8 : (8 : ℝ) ≤ k := by
    have : (1 / 2 - b) * k ≤ 1 / 2 * k := by gcongr; linarith
    linarith
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hn0 : (0 : ℝ) < n := by linarith
  have hM : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have hM' : (((n - k).choose 2 : ℕ) : ℝ) = (n - k) * (n - k - 1) / 2 := by
    rw [Nat.cast_choose_two ℝ, Nat.cast_sub hkn]
  have he' : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
  have hNe : (k : ℝ) - 1 ≤ N := by rw [← he']; exact_mod_cast he
  push_cast at hN
  have hbn : b * n ≤ n / 2 := by nlinarith
  have hNM : N + 1 ≤ n.choose 2 := by
    have : ((N + 1 : ℕ) : ℝ) ≤ (n.choose 2 : ℕ) := by push_cast; rw [hM]; nlinarith
    exact_mod_cast this
  have h1 := isoProb_succ_mul (v := k) he hNM
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNM' : (N : ℝ) + 1 ≤ (n.choose 2 : ℕ) := by exact_mod_cast hNM
  rw [he'] at h1
  set M : ℝ := ((n.choose 2 : ℕ) : ℝ)
  set M' : ℝ := (((n - k).choose 2 : ℕ) : ℝ)
  set D : ℝ := ((N : ℝ) + 1 - (k - 1)) * (M - N) with hD
  set A : ℝ := ((N : ℝ) + 1) * (M' - (N - (k - 1))) with hA
  have hD0 : 0 < D := mul_pos (by linarith) (by linarith)
  have hDn : D ≤ (n : ℝ) ^ 3 / 4 := by
    calc D ≤ (n / 2) * ((n : ℝ) ^ 2 / 2) :=
          mul_le_mul (by linarith) (by rw [hM]; nlinarith) (by linarith) (by linarith)
      _ = _ := by ring
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hkn1 : (k : ℝ) / n ≤ 1 := (div_le_one hn0).2 hkn'
  have hκ1 : κ ≤ 1 := by
    rw [hκ]
    calc _ ≤ (1 / 2 - b) / 2 * 1 := by gcongr
      _ ≤ _ := by linarith
  have h2 : Real.exp κ ≤ 1 + 2 * κ := by
    have := Real.abs_exp_sub_one_sub_id_le (x := κ) (by rw [abs_of_nonneg hκ0]; exact hκ1)
    have := (abs_le.1 this).2
    nlinarith
  have h3 : 2 * κ * D ≤ (1 / 2 - b) * k * (n : ℝ) ^ 2 / 4 := by
    calc 2 * κ * D ≤ 2 * κ * ((n : ℝ) ^ 3 / 4) := by gcongr
      _ = _ := by rw [hκ]; field_simp
  have h4 : (1 / 2 - b) * k * (n : ℝ) ^ 2 / 4 ≤ A - D := by
    have h5 : A - D = (k - 1) * (M + 1) - (N + 1) * (M - M') := by rw [hA, hD]; ring
    have h6 : M - M' ≤ k * n := by rw [hM, hM']; nlinarith
    have h60 : 0 ≤ M - M' := by rw [hM, hM']; nlinarith
    have h7 : (N + 1 : ℝ) * (M - M') ≤ b * n * (k * n) := by gcongr
    have h8 : (k - 1 : ℝ) * (n * (n - 1) / 2) ≤ (k - 1) * (M + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); rw [hM]; linarith
    have h9 : 4 * (n : ℝ) ^ 2 ≤ (1 / 2 - b) * k * (n : ℝ) ^ 2 := by gcongr
    have h10 : 4 * ((k : ℝ) * n) ≤ (1 / 2 - b) * n * (k * n) := by
      gcongr
      exact hk.trans (by gcongr)
    rw [h5]
    nlinarith
  have h5 : D * Real.exp κ ≤ A := by nlinarith
  have hi := isoProb_nonneg n N k (k - 1)
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
  refine le_of_mul_le_mul_right ?_ hD0
  rw [h1]
  calc _ = isoProb n N k (k - 1) * (D * Real.exp κ) := by ring
    _ ≤ _ := by gcongr

/-- Above `n/2` the probability that a tree with at most `δ n` points is isolated decreases with the
number of edges. -/
theorem isoProb_step_above {a b κ : ℝ} (ha : 1 / 2 < a) {k : ℕ} (hk : 1 ≤ k)
    (hkn : 2 * a * k ≤ (a - 1 / 2) * n) (hN : a * n ≤ ((N + 1 : ℕ) : ℝ))
    (hN' : ((N + 1 : ℕ) : ℝ) ≤ b * n) (hNM : N + 1 ≤ n.choose 2)
    (hκ : κ = (a - 1 / 2) / b * (k / n)) :
    isoProb n (N + 1) k (k - 1) ≤ Real.exp (-κ) * isoProb n N k (k - 1) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha' : 0 < a - 1 / 2 := by linarith
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg n)
    rw [this, mul_zero] at hkn
    nlinarith
  have hkn2 : 2 * (k : ℝ) ≤ n := by
    have : 2 * a * k ≤ a * n := hkn.trans (by gcongr; linarith)
    have : a * (2 * k) ≤ a * n := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hkn' : k ≤ n := by
    have : (k : ℝ) ≤ n := by linarith
    exact_mod_cast this
  push_cast at hN hN'
  have hn2 : (n : ℝ) / 2 < N + 1 := by nlinarith
  have he : k - 1 ≤ N := by
    have : (k : ℝ) < (N + 1 : ℕ) := by push_cast; linarith
    have : k < N + 1 := by exact_mod_cast this
    omega
  have hM : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have hM' : (((n - k).choose 2 : ℕ) : ℝ) = (n - k) * (n - k - 1) / 2 := by
    rw [Nat.cast_choose_two ℝ, Nat.cast_sub hkn']
  have he' : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hNe : (k : ℝ) - 1 ≤ N := by rw [← he']; exact_mod_cast he
  have h1 := isoProb_succ_mul (v := k) he hNM
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNM' : (N : ℝ) + 1 ≤ (n.choose 2 : ℕ) := by exact_mod_cast hNM
  have hb0 : 0 < b := by
    by_contra h
    have : b * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hn0.le
    linarith
  rw [he'] at h1
  set M : ℝ := ((n.choose 2 : ℕ) : ℝ)
  set M' : ℝ := (((n - k).choose 2 : ℕ) : ℝ)
  set D : ℝ := ((N : ℝ) + 1 - (k - 1)) * (M - N) with hD
  set A : ℝ := ((N : ℝ) + 1) * (M' - (N - (k - 1))) with hA
  have hD0 : 0 < D := mul_pos (by linarith) (by linarith)
  have hDn : D ≤ b * n * ((n : ℝ) ^ 2 / 2) :=
    mul_le_mul (by linarith) (by rw [hM]; nlinarith) (by linarith) (by positivity)
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have h3 : κ * D ≤ (a - 1 / 2) * k * (n : ℝ) ^ 2 / 2 := by
    calc κ * D ≤ κ * (b * n * ((n : ℝ) ^ 2 / 2)) := by gcongr
      _ = _ := by rw [hκ]; field_simp
  have h4 : (a - 1 / 2) * k * (n : ℝ) ^ 2 / 2 ≤ D - A := by
    have h5 : D - A = (N + 1) * (M - M') - (k - 1) * (M + 1) := by rw [hA, hD]; ring
    have h6 : (k : ℝ) * (n - k) ≤ M - M' := by rw [hM, hM']; nlinarith
    have h7 : a * n * (k * (n - k)) ≤ (N + 1 : ℝ) * (M - M') := by
      refine mul_le_mul hN h6 (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have h8 : (k - 1 : ℝ) * (M + 1) ≤ k * ((n : ℝ) ^ 2 / 2) := by
      apply mul_le_mul (by linarith) _ (by positivity) (by linarith)
      rw [hM]; nlinarith
    have h9 : 2 * a * k * (n * k) ≤ (a - 1 / 2) * n * (n * k) := by gcongr
    rw [h5]
    nlinarith
  have h5 : A ≤ Real.exp (-κ) * D := by
    have : (1 - κ) * D ≤ Real.exp (-κ) * D := by
      gcongr; linarith [Real.add_one_le_exp (-κ)]
    nlinarith
  have hi := isoProb_nonneg n N k (k - 1)
  refine le_of_mul_le_mul_right ?_ hD0
  rw [h1]
  calc _ ≤ isoProb n N k (k - 1) * (Real.exp (-κ) * D) := by gcongr
    _ = _ := by ring

end Erdos1960
