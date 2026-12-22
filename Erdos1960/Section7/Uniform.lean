module

public import Erdos1960.Section7.Alpha
public import Erdos1960.Section7.Tuples
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Section 7: a bound of the mean numbers of isolated trees with the exact exponential rate

For `N / n ≤ 1/2` or `N / n ≥ 1` the mean number of isolated trees of order `k` is at most a
multiple of `n k^{-5/2} e^{-αk}` for every `k ≤ n`, with `α = α(N/n)`. For the values between
`1/2` and `1` the same holds for `k = O(√n)`. The quotient of the two sides is `exp(G(k))` up to a
constant factor, and the differences `G(k + 1) - G(k)` are estimated. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset

open Real (logFalling)

/-- The logarithm `G(k)` of the quotient of the mean number of isolated trees of order `k` and of
`(n / 2c) (k^{k-2} e^{-k} / k!) e^{-αk}`, up to a bounded term, for `c = N / n`. -/
noncomputable def growth (n N k : ℕ) : ℝ :=
  logFalling n k + logFalling N (k - 1) + 2 * (N - (k - 1 : ℝ)) * Real.log (1 - k / n) +
    2 * (N / n) * k

/-- The differences of `growth`, for real numbers. -/
private theorem growth_diff_le {n N k : ℝ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) (hkN : k ≤ N) :
    Real.log (1 - k / n) + Real.log (1 - (k - 1) / N) + 2 * (N - k) * Real.log (1 - (k + 1) / n) -
      2 * (N - (k - 1)) * Real.log (1 - k / n) + 2 * (N / n) ≤
      k * ((N - n) * (n - 2 * N)) / (N * n * (n - k)) + n / (N * (n - k)) -
        (N - k) / (n - k) ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hN0 : 0 < N := by linarith
  have hnk : 0 < n - k := by linarith
  have h1 : 0 < 1 - k / n := by rw [sub_pos, div_lt_one hn0]; linarith
  have h2 : 0 < 1 - (k - 1) / N := by rw [sub_pos, div_lt_one hN0]; linarith
  have h3 : 0 < 1 - (k + 1) / n := by rw [sub_pos, div_lt_one hn0]; linarith
  have e1 : Real.log (1 - (k - 1) / N) - Real.log (1 - k / n) ≤
      (1 - (k - 1) / N) / (1 - k / n) - 1 := by
    rw [← Real.log_div h2.ne' h1.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have e2 : Real.log (1 - (k + 1) / n) - Real.log (1 - k / n) ≤
      -(1 / (n - k)) - (1 / (n - k)) ^ 2 / 2 := by
    rw [← Real.log_div h3.ne' h1.ne']
    have : (1 - (k + 1) / n) / (1 - k / n) = 1 - 1 / (n - k) := by
      have : n - k ≠ 0 := hnk.ne'
      field_simp; ring
    rw [this]
    refine Real.log_one_sub_le (by positivity) ?_
    rw [div_lt_one hnk]; linarith
  have e3 := mul_le_mul_of_nonneg_left e2 (by linarith : 0 ≤ 2 * (N - k))
  have e4 : (1 - (k - 1) / N) / (1 - k / n) - 1 + 2 * (N - k) *
      (-(1 / (n - k)) - (1 / (n - k)) ^ 2 / 2) + 2 * (N / n) =
      k * ((N - n) * (n - 2 * N)) / (N * n * (n - k)) + n / (N * (n - k)) -
        (N - k) / (n - k) ^ 2 := by
    have : n - k ≠ 0 := hnk.ne'
    field_simp
    ring
  rw [← e4]
  linarith

theorem growth_one_le {n N : ℕ} (hn : 2 ≤ n) : growth n N 1 ≤ 0 := by
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.log (1 - 1 / (n : ℝ)) ≤ -(1 / n) := by
    have := Real.log_le_sub_one_of_pos (x := 1 - 1 / (n : ℝ)) (by
      rw [sub_pos, div_lt_one (by linarith)]; linarith)
    linarith
  have h2 : (0 : ℝ) ≤ N := N.cast_nonneg
  have h3 : growth n N 1 = 2 * N * (Real.log (1 - 1 / (n : ℝ)) + 1 / n) := by
    simp [growth, logFalling]; ring
  rw [h3]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- The differences of `growth`. -/
theorem growth_succ_sub_le {n N k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) (hkN : k ≤ N) :
    growth n N (k + 1) - growth n N k ≤
      k * (((N : ℝ) - n) * (n - 2 * N)) / (N * n * (n - k)) + n / (N * (n - k)) -
        ((N : ℝ) - k) / (n - k) ^ 2 := by
  have h := growth_diff_le (n := n) (N := N) (k := k) (by exact_mod_cast hk)
    (by exact_mod_cast hkn) (by exact_mod_cast hkN)
  refine le_trans (le_of_eq ?_) h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 : logFalling n (j + 1 + 1) = logFalling n (j + 1) + Real.log (1 - (j + 1 : ℕ) / n) :=
    sum_range_succ _ _
  have e2 : logFalling N (j + 1) = logFalling N j + Real.log (1 - j / N) := sum_range_succ _ _
  simp only [growth, Nat.add_sub_cancel]
  rw [e1, e2]
  generalize logFalling n (j + 1) = L1
  generalize logFalling N j = L2
  push_cast
  rw [show (j : ℝ) + 1 - 1 = j by ring, show (j : ℝ) + 1 + 1 - 1 = j + 1 by ring]
  ring

/-- `G(k)` is bounded, for `N ≥ n`, for `N ≤ n/2`, and for `k = O(√n)`. -/
theorem growth_le {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) {n N k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (hkN : k ≤ N + 1) (haN : a * n ≤ N)
    (h : 2 * N ≤ n ∨ n ≤ N ∨ (k : ℝ) ^ 2 ≤ K * n ∧ 2 * k ≤ n) :
    growth n N k ≤ 2 * K + 2 / a := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn0 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) haN
  -- a common bound of the differences below `k`
  have key : ∃ δ : ℝ, 0 ≤ δ ∧ k * δ ≤ 2 * K + 2 / a ∧ ∀ j : ℕ, 1 ≤ j → j + 1 ≤ k →
      growth n N (j + 1) - growth n N j ≤ δ := by
    rcases h with h | h | ⟨h, h'⟩
    · -- `N ≤ n/2`
      have h0 : 2 * (N : ℝ) ≤ n := by exact_mod_cast h
      have hkN' : (k : ℝ) ≤ N + 1 := by exact_mod_cast hkN
      refine ⟨2 / (a * n), by positivity, ?_, fun j hj hjk => ?_⟩
      · have : (k : ℝ) * (2 / (a * n)) = k / n * (2 / a) := by field_simp
        rw [this]
        have h1 : (k : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; linarith
        calc (k : ℝ) / n * (2 / a) ≤ 1 * (2 / a) := by gcongr
          _ ≤ _ := by linarith
      · have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
        have hjk0 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
        have hnj : (n : ℝ) / 2 ≤ n - j := by linarith
        have hnj0 : 0 < (n : ℝ) - j := by linarith
        refine (growth_succ_sub_le hj (by omega) (by omega)).trans ?_
        have h1 : (j : ℝ) * (((N : ℝ) - n) * (n - 2 * N)) / (N * n * (n - j)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith)
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))) (by positivity)
        have h2 : 0 ≤ ((N : ℝ) - j) / (n - j) ^ 2 := div_nonneg (by linarith) (by positivity)
        have h3 : (n : ℝ) / (N * (n - j)) ≤ 2 / (a * n) := by
          calc (n : ℝ) / (N * (n - j)) ≤ n / (a * n * (n / 2)) := by gcongr
            _ = _ := by field_simp
        linarith
    · -- `N ≥ n`
      have h0 : (n : ℝ) ≤ N := by exact_mod_cast h
      refine ⟨0, le_rfl, by rw [mul_zero]; positivity, fun j hj hjk => ?_⟩
      have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have hjk0 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
      have hnj0 : 0 < (n : ℝ) - j := by linarith
      refine (growth_succ_sub_le hj (by omega) (by omega)).trans ?_
      have h1 : (j : ℝ) * (((N : ℝ) - n) * (n - 2 * N)) / (N * n * (n - j)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))) (by positivity)
      have h2 : (n : ℝ) / (N * (n - j)) ≤ 1 / (n - j) := by
        rw [div_le_div_iff₀ (by positivity) hnj0]; nlinarith
      have h3 : 1 / ((n : ℝ) - j) ≤ (N - j) / (n - j) ^ 2 := by
        rw [div_le_div_iff₀ hnj0 (by positivity)]; nlinarith
      linarith
    · -- `k = O(√n)`
      have h0 : 2 * (k : ℝ) ≤ n := by exact_mod_cast h'
      refine ⟨(2 * k + 2 / a) / n, by positivity, ?_, fun j hj hjk => ?_⟩
      · have h1 : (k : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; linarith
        have h2 : (k : ℝ) ^ 2 / n ≤ K := by rwa [div_le_iff₀ hn0]
        calc (k : ℝ) * ((2 * k + 2 / a) / n) = 2 * ((k : ℝ) ^ 2 / n) + k / n * (2 / a) := by ring
          _ ≤ 2 * K + 1 * (2 / a) := by gcongr
          _ = _ := by ring
      · have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
        have hjk0 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
        have hnj : (n : ℝ) / 2 ≤ n - j := by linarith
        have hnj0 : 0 < (n : ℝ) - j := by linarith
        refine (growth_succ_sub_le hj (by omega) (by omega)).trans ?_
        have hjN : (j : ℝ) ≤ N := by
          have : j ≤ N := by omega
          exact_mod_cast this
        have h1 : (j : ℝ) * (((N : ℝ) - n) * (n - 2 * N)) / (N * n * (n - j)) ≤ 2 * k / n := by
          have h2 : ((N : ℝ) - n) * (n - 2 * N) ≤ N * n := by nlinarith [sq_nonneg ((N : ℝ) - n)]
          calc (j : ℝ) * (((N : ℝ) - n) * (n - 2 * N)) / (N * n * (n - j))
              ≤ j * (N * n) / (N * n * (n - j)) := by gcongr
            _ = j / (n - j) := by field_simp
            _ ≤ k / (n / 2) := by gcongr; linarith
            _ = _ := by field_simp
        have h2 : 0 ≤ ((N : ℝ) - j) / (n - j) ^ 2 := div_nonneg (by linarith) (by positivity)
        have h3 : (n : ℝ) / (N * (n - j)) ≤ 2 / (a * n) := by
          calc (n : ℝ) / (N * (n - j)) ≤ n / (a * n * (n / 2)) := by gcongr
            _ = _ := by field_simp
        have h4 : (2 * (k : ℝ) + 2 / a) / n = 2 * k / n + 2 / (a * n) := by field_simp
        rw [h4]
        linarith
  obtain ⟨δ, hδ, hkδ, hdiff⟩ := key
  have hind : ∀ j : ℕ, 1 ≤ j → j ≤ k → growth n N j ≤ j * δ := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => (growth_one_le (by omega)).trans (by positivity)
    | succ j hj ih =>
      intro hjk
      have h1 := ih (by omega)
      have h2 := hdiff j hj hjk
      push_cast
      linarith
  exact (hind k hk le_rfl).trans hkδ

/-- `(M)_e ≥ M^e e^{-8}` for `e ≤ n` and `M = binom(n, 2)`. -/
private theorem descFactorial_choose_ge {n e : ℕ} (hn : 8 ≤ n) (he : e ≤ n) :
    ((n.choose 2 : ℕ) : ℝ) ^ e * Real.exp (-8) ≤ ((n.choose 2).descFactorial e : ℝ) := by
  have hn0 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have he0 : (e : ℝ) ≤ n := by exact_mod_cast he
  have hM : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have hM4 : (n : ℝ) ^ 2 / 4 ≤ ((n.choose 2 : ℕ) : ℝ) := by rw [hM]; nlinarith
  have hM2 : 2 * (n : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by nlinarith
  have hM0 : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by linarith
  have heM : e ≤ n.choose 2 := by
    have : (e : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  rw [Real.cast_descFactorial_eq_exp heM]
  gcongr
  have h1 : ∀ i ∈ range e, -(2 * (e / ((n.choose 2 : ℕ) : ℝ))) ≤
      Real.log (1 - i / ((n.choose 2 : ℕ) : ℝ)) := by
    intro i hi
    have hie : (i : ℝ) ≤ e := by exact_mod_cast (mem_range.1 hi).le
    have h2 : (i : ℝ) / ((n.choose 2 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hM0]; linarith
    have h3 := (abs_le.1 (Real.abs_log_one_sub_le (by positivity) h2)).1
    have h4 : (i : ℝ) / ((n.choose 2 : ℕ) : ℝ) ≤ e / ((n.choose 2 : ℕ) : ℝ) := by gcongr
    linarith
  have h2 := sum_le_sum h1
  rw [sum_const, card_range, nsmul_eq_mul] at h2
  refine le_trans ?_ h2
  have h3 : (e : ℝ) * (e / ((n.choose 2 : ℕ) : ℝ)) ≤ 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hM0]
    nlinarith [(e.cast_nonneg : (0 : ℝ) ≤ e)]
  linarith

/-- The quotient of the numbers of pairs of the other points and of all the points. -/
private theorem choose_div_pow_le {b : ℝ} {n N e : ℕ} (hn : 8 ≤ n) (he : e + 2 ≤ n)
    (heN : e ≤ N) (hNb : (N : ℝ) ≤ b * n) :
    (((n - (e + 1)).choose 2 : ℝ) / (n.choose 2 - e : ℕ)) ^ (N - e) ≤
      Real.exp (2 * (N - e) * Real.log (1 - (e + 1 : ℕ) / n)) * Real.exp (8 * b) := by
  have hn0 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have he0 : (e : ℝ) + 2 ≤ n := by exact_mod_cast he
  have he1 : (0 : ℝ) ≤ e := e.cast_nonneg
  have hM : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have hM4 : (n : ℝ) ^ 2 / 4 ≤ ((n.choose 2 : ℕ) : ℝ) := by rw [hM]; nlinarith
  have hM2 : 2 * (n : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by nlinarith
  have hM0 : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by linarith
  have heM : e ≤ n.choose 2 := by
    have : (e : ℝ) ≤ ((n.choose 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have heN0 : (e : ℝ) ≤ N := by exact_mod_cast heN
  have hx : 0 < 1 - ((e + 1 : ℕ) : ℝ) / n := by
    rw [sub_pos, div_lt_one (by linarith)]; push_cast; linarith
  have h1 : (((n - (e + 1)).choose 2 : ℕ) : ℝ) ≤
      (1 - ((e + 1 : ℕ) : ℝ) / n) ^ 2 * ((n.choose 2 : ℕ) : ℝ) := by
    rw [Nat.cast_choose_two, hM, Nat.cast_sub (by omega)]
    have h2 : ((n : ℝ) - (e + 1 : ℕ)) = (1 - ((e + 1 : ℕ) : ℝ) / n) * n := by field_simp
    have h3 : (1 - ((e + 1 : ℕ) : ℝ) / n) ≤ 1 := by
      have : 0 ≤ ((e + 1 : ℕ) : ℝ) / n := by positivity
      linarith
    rw [h2]
    generalize 1 - ((e + 1 : ℕ) : ℝ) / n = x at *
    have : x * n * (x * n - 1) ≤ x ^ 2 * (n * (n - 1)) := by
      nlinarith [mul_nonneg (mul_nonneg hx.le (by linarith : (0 : ℝ) ≤ n)) (sub_nonneg.2 h3)]
    linarith
  have h2 : ((n.choose 2 : ℕ) : ℝ) * Real.exp (-(2 * (e / ((n.choose 2 : ℕ) : ℝ)))) ≤
      ((n.choose 2 - e : ℕ) : ℝ) := by
    have h3 : (e : ℝ) / ((n.choose 2 : ℕ) : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hM0]; linarith
    have h4 := (abs_le.1 (Real.abs_log_one_sub_le (by positivity) h3)).1
    have h5 : 0 < 1 - (e : ℝ) / ((n.choose 2 : ℕ) : ℝ) := by linarith
    calc ((n.choose 2 : ℕ) : ℝ) * Real.exp (-(2 * (e / ((n.choose 2 : ℕ) : ℝ))))
        ≤ ((n.choose 2 : ℕ) : ℝ) * Real.exp (Real.log (1 - (e : ℝ) / ((n.choose 2 : ℕ) : ℝ))) := by
          gcongr
      _ = _ := by rw [Real.exp_log h5, Nat.cast_sub heM]; field_simp
  have h3 : ((n - (e + 1)).choose 2 : ℝ) / (n.choose 2 - e : ℕ) ≤
      Real.exp (2 * Real.log (1 - (e + 1 : ℕ) / n) + 2 * (e / ((n.choose 2 : ℕ) : ℝ))) := by
    calc ((n - (e + 1)).choose 2 : ℝ) / (n.choose 2 - e : ℕ)
        ≤ (1 - ((e + 1 : ℕ) : ℝ) / n) ^ 2 * ((n.choose 2 : ℕ) : ℝ) /
          (((n.choose 2 : ℕ) : ℝ) * Real.exp (-(2 * (e / ((n.choose 2 : ℕ) : ℝ))))) := by gcongr
      _ = _ := by
        rw [Real.exp_add, two_mul (Real.log _), Real.exp_add, Real.exp_log hx, Real.exp_neg]
        field_simp
  calc (((n - (e + 1)).choose 2 : ℝ) / (n.choose 2 - e : ℕ)) ^ (N - e)
      ≤ Real.exp (2 * Real.log (1 - (e + 1 : ℕ) / n) +
          2 * (e / ((n.choose 2 : ℕ) : ℝ))) ^ (N - e) := by gcongr
    _ = Real.exp (2 * (N - e) * Real.log (1 - (e + 1 : ℕ) / n) +
          2 * ((N - e) * (e / ((n.choose 2 : ℕ) : ℝ)))) := by
        rw [← Real.exp_natCast_mul, Nat.cast_sub heN]; congr 1; ring
    _ ≤ Real.exp (2 * (N - e) * Real.log (1 - (e + 1 : ℕ) / n) + 8 * b) := by
        refine Real.exp_le_exp.2 ?_
        have h4 : ((N : ℝ) - e) * (e / ((n.choose 2 : ℕ) : ℝ)) ≤ 4 * b := by
          rw [← mul_div_assoc, div_le_iff₀ hM0]
          have hb : 0 ≤ b := by
            by_contra hb
            nlinarith
          calc ((N : ℝ) - e) * e ≤ (b * n) * n := by gcongr <;> linarith
            _ = 4 * b * ((n : ℝ) ^ 2 / 4) := by ring
            _ ≤ _ := by gcongr
        linarith
    _ = _ := Real.exp_add _ _

/-- The mean number of isolated trees of order `k ≤ n - 1`, with the function `growth` in the
exponent. -/
theorem mean_treeCount_le_growth {a : ℝ} (ha : 0 < a) (b : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ n N k : ℕ, 8 ≤ n → 1 ≤ k → k + 1 ≤ n → k ≤ N + 1 → N ≤ n.choose 2 → a * n ≤ N →
      (N : ℝ) ≤ b * n → mean n N (fun G => (treeCount k G : ℝ)) ≤
        C * (n / (k : ℝ) ^ (5 / 2 : ℝ)) * Real.exp (-(alpha (N / n) * k)) *
          Real.exp (growth n N k) := by
  refine ⟨1 / (2 * a) * Real.exp (9 + 8 * b), by positivity,
    fun n N k hn hk hkn hkN hNc haN hNb => ?_⟩
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 1 := ⟨k - 1, by omega⟩
  have hn0 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) haN
  have heN : e ≤ N := by omega
  have he0 : (e : ℝ) + 2 ≤ n := by exact_mod_cast hkn
  have hM : ((n.choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ n
  have hM0 : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by rw [hM]; nlinarith
  set y : ℝ := 2 * (N / n) with hy
  have hya : 2 * a ≤ y := by
    have : a ≤ (N : ℝ) / n := by rwa [le_div_iff₀ (by linarith)]
    linarith
  have hy0 : 0 < y := by positivity
  have h1 := isoProb_le (n := n) (N := N) (v := e + 1) (e := e) heN hNc
    (choose_two_sub_add_le (by omega) (by omega))
  have h2 := descFactorial_choose_ge (e := e) hn (by omega)
  have h3 := choose_div_pow_le hn (by omega) heN hNb
  rw [mean_treeCount hk, Nat.add_sub_cancel]
  set l : ℝ := Real.log (1 - (e + 1 : ℕ) / n) with hl
  -- the powers of `n`, of `N` and of `binom(n, 2)`
  have h4 : (n : ℝ) ^ (e + 1) * ((N : ℝ) ^ e / ((n.choose 2 : ℕ) : ℝ) ^ e) ≤
      n * (y ^ e * Real.exp 1) := by
    have h5 : (n : ℝ) * N / ((n.choose 2 : ℕ) : ℝ) ≤ y * Real.exp (1 / (n - 1)) := by
      have h6 : (n : ℝ) / (n - 1) ≤ Real.exp (1 / (n - 1)) := by
        have h7 := Real.add_one_le_exp (1 / ((n : ℝ) - 1))
        refine le_trans (le_of_eq ?_) h7
        have : (n : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      calc (n : ℝ) * N / ((n.choose 2 : ℕ) : ℝ) = y * (n / (n - 1)) := by
            have : (n : ℝ) - 1 ≠ 0 := by linarith
            rw [hM, hy]; field_simp
        _ ≤ _ := by gcongr
    calc (n : ℝ) ^ (e + 1) * ((N : ℝ) ^ e / ((n.choose 2 : ℕ) : ℝ) ^ e)
        = n * ((n : ℝ) * N / ((n.choose 2 : ℕ) : ℝ)) ^ e := by
          rw [div_pow, mul_pow, pow_succ]; ring
      _ ≤ n * (y * Real.exp (1 / (n - 1))) ^ e := by gcongr
      _ = n * (y ^ e * Real.exp (e * (1 / (n - 1)))) := by rw [mul_pow, ← Real.exp_natCast_mul]
      _ ≤ _ := by
          gcongr
          rw [mul_one_div, div_le_one (by linarith)]
          linarith
  have h5 : y ^ e ≤ 1 / (2 * a) * Real.exp (((e + 1 : ℕ) : ℝ) * Real.log y) := by
    rw [mul_comm ((e + 1 : ℕ) : ℝ), Real.exp_mul, Real.exp_log hy0, Real.rpow_natCast, pow_succ,
      one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    gcongr
  have hw := treeWeight_le hk
  have hchoose : ((n.choose (e + 1) : ℕ) : ℝ) = n.descFactorial (e + 1) / (e + 1).factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    have : ((e + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hwk : ((e + 1 : ℕ) : ℝ) ^ (e + 1 - 2) / (e + 1).factorial =
      treeWeight (e + 1) * Real.exp ((e + 1 : ℕ) : ℝ) := by
    rw [treeWeight, Real.exp_neg]; field_simp
  have hD : (N.descFactorial e : ℝ) / (n.choose 2).descFactorial e ≤
      (N : ℝ) ^ e * Real.exp (logFalling N e) /
        (((n.choose 2 : ℕ) : ℝ) ^ e * Real.exp (-8)) := by
    rw [Real.cast_descFactorial_eq_exp heN]
    gcongr
  have hw0 := treeWeight_nonneg (e + 1)
  calc (n.choose (e + 1) : ℝ) * ((e + 1 : ℕ) : ℝ) ^ (e + 1 - 2) * isoProb n N (e + 1) e
      = n.descFactorial (e + 1) * (treeWeight (e + 1) * Real.exp ((e + 1 : ℕ) : ℝ)) *
          isoProb n N (e + 1) e := by rw [hchoose, ← hwk]; ring
    _ ≤ (n : ℝ) ^ (e + 1) * Real.exp (logFalling n (e + 1)) *
          (treeWeight (e + 1) * Real.exp ((e + 1 : ℕ) : ℝ)) *
            ((N : ℝ) ^ e * Real.exp (logFalling N e) /
              (((n.choose 2 : ℕ) : ℝ) ^ e * Real.exp (-8)) *
                (Real.exp (2 * (N - e) * l) * Real.exp (8 * b))) := by
        rw [Real.cast_descFactorial_eq_exp (by omega : e + 1 ≤ n)]
        gcongr
        exact h1.trans (by gcongr)
    _ = ((n : ℝ) ^ (e + 1) * ((N : ℝ) ^ e / ((n.choose 2 : ℕ) : ℝ) ^ e)) * treeWeight (e + 1) *
          Real.exp (logFalling n (e + 1) + ((e + 1 : ℕ) : ℝ) + logFalling N e +
            2 * (N - e) * l + 8 + 8 * b) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg]
        field_simp
    _ ≤ (n * (1 / (2 * a) * Real.exp (((e + 1 : ℕ) : ℝ) * Real.log y) * Real.exp 1)) *
          (1 / ((e + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) *
          Real.exp (logFalling n (e + 1) + ((e + 1 : ℕ) : ℝ) + logFalling N e +
            2 * (N - e) * l + 8 + 8 * b) := by
        have h6 : (n : ℝ) * (y ^ e * Real.exp 1) ≤
            n * (1 / (2 * a) * Real.exp (((e + 1 : ℕ) : ℝ) * Real.log y) * Real.exp 1) := by
          gcongr
        exact mul_le_mul_of_nonneg_right (mul_le_mul (h4.trans h6) hw hw0 (by positivity))
          (Real.exp_pos _).le
    _ = 1 / (2 * a) * (n / ((e + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) *
          Real.exp ((9 + 8 * b) + (-(alpha (N / n) * (e + 1 : ℕ)) + growth n N (e + 1))) := by
        have e1 : (9 + 8 * b) + (-(alpha (N / n) * (e + 1 : ℕ)) + growth n N (e + 1)) =
            ((e + 1 : ℕ) : ℝ) * Real.log y + 1 + (logFalling n (e + 1) + ((e + 1 : ℕ) : ℝ) +
              logFalling N e + 2 * (N - e) * l + 8 + 8 * b) := by
          rw [growth, Nat.add_sub_cancel, ← hl, alpha, ← hy]
          push_cast
          ring
        rw [e1, Real.exp_add (_ + 1), Real.exp_add _ 1]
        generalize Real.exp (logFalling n (e + 1) + ((e + 1 : ℕ) : ℝ) +
              logFalling N e + 2 * (N - e) * l + 8 + 8 * b) = E
        ring
    _ = _ := by
        rw [Real.exp_add, Real.exp_add (-_)]
        ring

private theorem mean_treeCount_eq_zero {n k : ℕ} (h : n < k) (N : ℕ) :
    mean n N (fun G => (treeCount k G : ℝ)) = 0 := by
  have h1 : ∀ G : SimpleGraph (Fin n), treeCount k G = 0 := fun G => by
    by_contra h2
    exact absurd (le_of_treeCount_pos (Nat.pos_of_ne_zero h2)) (not_le.2 h)
  simp [mean, h1]

/-- For `N / n` in an interval without the point `1/2`, the mean number of isolated trees of order
`k` is at most a multiple of `n k^{-5/2} e^{-αk}`, `α = α(N/n)`: for every `k` if `N ≤ n/2` or
`N ≥ n`, and for `k = O(√n)` in every case. -/
theorem mean_treeCount_le_rate {a b K : ℝ} (ha : 0 < a) (hab : b < 1 / 2 ∨ 1 / 2 < a)
    (hK : 0 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ n N k : ℕ, 1 ≤ k → N ≤ n.choose 2 → a * n ≤ N →
      (N : ℝ) ≤ b * n → (2 * N ≤ n ∨ n ≤ N ∨ (k : ℝ) ^ 2 ≤ K * n) →
        mean n N (fun G => (treeCount k G : ℝ)) ≤
          C * (n / (k : ℝ) ^ (5 / 2 : ℝ)) * Real.exp (-(alpha (N / n) * k)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := mean_treeCount_le
  obtain ⟨C₂, hC₂, h₂⟩ := mean_treeCount_le_growth ha b
  obtain ⟨m, A, hm, hA, hmA⟩ := exists_alpha_bounds ha hab
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max 8 (4 * K))
  have hn8 : 8 ≤ n₀ := by exact_mod_cast (le_max_left _ _).trans hn₀
  have hnK : 4 * K ≤ n₀ := (le_max_right _ _).trans hn₀
  refine ⟨max (C₁ * Real.exp (A * n₀)) (C₂ * Real.exp (2 * K + 2 / a)), by positivity,
    fun n N k hk hNc haN hNb h => ?_⟩
  rcases lt_or_ge n k with hkn | hkn
  · rw [mean_treeCount_eq_zero hkn]; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hα := hmA (N / n) (by rwa [le_div_iff₀ hn0]) (by rwa [div_le_iff₀ hn0])
  rcases lt_or_ge n n₀ with hnn | hnn
  · -- finitely many values of `n`
    refine (h₁ n N k hk hNc).trans ?_
    have h3 : alpha (N / n) * k ≤ A * n₀ := by
      have h4 : (k : ℝ) ≤ n₀ := by exact_mod_cast hkn.trans hnn.le
      have := hα.2
      gcongr
    calc C₁ * (n / (k : ℝ) ^ (5 / 2 : ℝ))
        ≤ C₁ * (n / (k : ℝ) ^ (5 / 2 : ℝ)) * (Real.exp (A * n₀) *
            Real.exp (-(alpha (N / n) * k))) := by
          refine le_mul_of_one_le_right (by positivity) ?_
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith)
      _ = C₁ * Real.exp (A * n₀) * (n / (k : ℝ) ^ (5 / 2 : ℝ)) *
            Real.exp (-(alpha (N / n) * k)) := by ring
      _ ≤ _ := by
          gcongr
          exact le_max_left _ _
  have hn4 : 4 * K ≤ n := hnK.trans (by exact_mod_cast hnn)
  have hn8' : 8 ≤ n := hn8.trans hnn
  have h2k : (k : ℝ) ^ 2 ≤ K * n → 2 * k ≤ n := by
    intro h3
    by_contra h4
    have h5 : (n : ℝ) < 2 * k := by exact_mod_cast not_le.1 h4
    nlinarith
  have hzero : mean n N (fun G => (treeCount k G : ℝ)) = 0 →
      mean n N (fun G => (treeCount k G : ℝ)) ≤
        max (C₁ * Real.exp (A * n₀)) (C₂ * Real.exp (2 * K + 2 / a)) *
          (n / (k : ℝ) ^ (5 / 2 : ℝ)) * Real.exp (-(alpha (N / n) * k)) := by
    intro h3
    rw [h3]; positivity
  rcases lt_or_ge (N + 1) k with hkN | hkN
  · refine hzero ?_
    rw [mean_treeCount hk, isoProb_eq_zero_of_lt (by omega), mul_zero]
  rcases Nat.lt_or_ge k n with hkn' | hkn'
  · refine (h₂ n N k hn8' hk hkn' hkN hNc haN hNb).trans ?_
    have h3 := growth_le ha hK hk hkn' hkN haN
      (h.imp_right (Or.imp_right fun h => ⟨h, h2k h⟩))
    calc C₂ * (n / (k : ℝ) ^ (5 / 2 : ℝ)) * Real.exp (-(alpha (N / n) * k)) *
          Real.exp (growth n N k)
        ≤ C₂ * (n / (k : ℝ) ^ (5 / 2 : ℝ)) * Real.exp (-(alpha (N / n) * k)) *
          Real.exp (2 * K + 2 / a) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) (by positivity)
      _ = C₂ * Real.exp (2 * K + 2 / a) * (n / (k : ℝ) ^ (5 / 2 : ℝ)) *
          Real.exp (-(alpha (N / n) * k)) := by ring
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _
  · -- a tree on all the points has `n - 1` edges
    obtain rfl : k = n := le_antisymm hkn hkn'
    refine hzero ?_
    rcases h with h | h | h
    · omega
    · rw [mean_treeCount hk, isoProb, Nat.sub_self,
        Nat.choose_eq_zero_of_lt (by simp; omega : Nat.choose 0 2 < N - (k - 1))]
      simp
    · have := h2k h
      omega

end Erdos1960
