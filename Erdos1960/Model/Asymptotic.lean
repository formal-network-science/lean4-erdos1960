module

public import Erdos1960.Basic.FallingFactorial
public import Erdos1960.Model.Isolated
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Data.Nat.Choose.Cast

/-! # The size of the probabilities `edgeProb` and `isoProb`

The probability that `Γ_{n,N}` contains given edges, and the probability that given subgraphs are
isolated, as a main term and an exponential with an explicit error. -/

@[expose] public section

namespace Erdos1960

open Finset
open Real (logFalling)

variable {n N : ℕ}

/-- A quotient of binomial coefficients as a quotient of falling factorials. -/
private theorem choose_div_choose {a M e : ℕ} (he : e ≤ N) (h : N ≤ M) :
    (a.choose (N - e) : ℝ) / M.choose N =
      N.descFactorial e * a.descFactorial (N - e) / M.descFactorial N := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose a (N - e)
  have h2 := Nat.descFactorial_eq_factorial_mul_choose M N
  have h3 := Nat.factorial_mul_descFactorial he
  have h4 : 0 < M.choose N := Nat.choose_pos h
  have h5 : 0 < M.descFactorial N := Nat.descFactorial_pos.2 h
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [← h3] at h2
  norm_cast
  rw [h1, h2]
  ring

/-- `binom(M', N - e) / binom(M, N) = (N)_e (M')_{N-e} / (M)_N`, for the numbers `M` and `M'` of the
pairs of all points and of the pairs of the points outside the given subgraphs. -/
theorem isoProb_eq_descFactorial {v e : ℕ} (he : e ≤ N) (h : N ≤ n.choose 2) :
    isoProb n N v e = (N.descFactorial e : ℝ) * ((n - v).choose 2).descFactorial (N - e) /
      (n.choose 2).descFactorial N := by
  rw [isoProb, ite_eq_left he, choose_div_choose he h]

/-- The probability that `Γ_{n,N}` contains `m` given edges. -/
theorem edgeProb_eq {m : ℕ} (hm : m ≤ N) (h : N ≤ n.choose 2) :
    edgeProb n N m = ((N : ℝ) / n.choose 2) ^ m *
      Real.exp (logFalling N m - logFalling (n.choose 2 : ℕ) m) := by
  have h1 := Nat.descFactorial_mul_descFactorial (n := n.choose 2) hm
  have h2 : 0 < (n.choose 2 - m).descFactorial (N - m) := Nat.descFactorial_pos.2 (by omega)
  have h3 : 0 < (n.choose 2).descFactorial m := Nat.descFactorial_pos.2 (hm.trans h)
  rw [edgeProb, ite_eq_left hm, choose_div_choose hm h, ← h1, Nat.cast_mul,
    mul_comm (N.descFactorial m : ℝ), mul_div_mul_left _ _ (by positivity),
    Real.cast_descFactorial_eq_exp hm, Real.cast_descFactorial_eq_exp (hm.trans h), Real.exp_sub,
    div_pow]
  field_simp

/-- The logarithms of two falling factorials with `j` factors, of `b` and of a smaller `a`. -/
private theorem abs_logFalling_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {j : ℕ}
    (hj : (j : ℝ) ≤ 3 / 8 * a) :
    |logFalling a j - logFalling b j| ≤ (j : ℝ) ^ 2 * (b - a) / (a * b) := by
  have hb := ha.trans_le hab
  rw [logFalling, logFalling, ← sum_sub_distrib]
  have h1 : ∀ i ∈ range j, |Real.log (1 - i / a) - Real.log (1 - i / b)| ≤
      8 / 5 * ((b - a) / (a * b)) * i := fun i hi => by
    have hi : (i : ℝ) ≤ j := by exact_mod_cast (mem_range.1 hi).le
    have h2 : (i : ℝ) / a ≤ 3 / 8 := by rw [div_le_iff₀ ha]; linarith
    have h3 : (i : ℝ) / b ≤ i / a := by gcongr
    refine (Real.abs_log_sub_log_le (c := 5 / 8) (by norm_num) (by linarith)
      (by linarith)).trans ?_
    have h4 : (1 - i / a) - (1 - i / b) = -((b - a) / (a * b) * i) := by field_simp; ring
    have h5 : 0 ≤ (b - a) / (a * b) * i :=
      mul_nonneg (div_nonneg (by linarith) (by positivity)) i.cast_nonneg
    rw [h4, abs_neg, abs_of_nonneg h5]
    apply le_of_eq; ring
  have h6 : ∑ i ∈ range j, (i : ℝ) ≤ (j : ℝ) ^ 2 / 2 := by
    have := Finset.sum_range_id_mul_two j
    have h : (∑ i ∈ range j, (i : ℝ)) * 2 = j * ((j - 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_mul, ← this]; push_cast; ring
    have h' : ((j - 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 1
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h7 : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  calc |∑ i ∈ range j, (Real.log (1 - i / a) - Real.log (1 - i / b))|
      ≤ ∑ i ∈ range j, 8 / 5 * ((b - a) / (a * b)) * i :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum h1)
    _ = 8 / 5 * ((b - a) / (a * b)) * ∑ i ∈ range j, (i : ℝ) := by rw [mul_sum]
    _ ≤ 8 / 5 * ((b - a) / (a * b)) * ((j : ℝ) ^ 2 / 2) := by gcongr
    _ ≤ _ := by
      rw [mul_div_assoc]
      nlinarith [mul_nonneg h7 (sq_nonneg (j : ℝ))]

/-- The last `e` terms of the logarithm of a falling factorial. -/
private theorem abs_logFalling_sub_logFalling_le {b : ℝ} (hb : 0 < b) {N e : ℕ} (he : e ≤ N)
    (hN : (N : ℝ) ≤ b / 2) :
    |logFalling b (N - e) - logFalling b N| ≤ 2 * e * N / b := by
  have h1 : logFalling b N - logFalling b (N - e) =
      ∑ i ∈ Finset.Ico (N - e) N, Real.log (1 - i / b) := by
    rw [logFalling, logFalling, sum_Ico_eq_sub _ (Nat.sub_le N e)]
  rw [abs_sub_comm, h1]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ i ∈ Finset.Ico (N - e) N, |Real.log (1 - i / b)| ≤ 2 * N / b := fun i hi => by
    have hi : (i : ℝ) ≤ N := by exact_mod_cast (mem_Ico.1 hi).2.le
    have h3 : (i : ℝ) / b ≤ 1 / 2 := by rw [div_le_iff₀ hb]; linarith
    refine (Real.abs_log_one_sub_le (by positivity) h3).trans ?_
    calc 2 * ((i : ℝ) / b) = 2 * i / b := by ring
      _ ≤ _ := by gcongr
  refine (sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
  rw [Nat.card_Ico, Nat.sub_sub_self he, nsmul_eq_mul]
  ring

/-- The probability that given subgraphs are isolated, with `v` points and `e` edges together. The
error is small when `v`, `e` and `N` are small against `n`, `n` and `n^{3/2}`. -/
theorem isoProb_eq {v e : ℕ} (hv : 2 * v ≤ n) (he : e ≤ N) (hN : 32 * N ≤ n ^ 2) : ∃ θ : ℝ,
    |θ| ≤ 2 * e / n + 3 * N * v / (n : ℝ) ^ 2 + 8 * e * N / (n : ℝ) ^ 2 +
      128 * (N : ℝ) ^ 2 * v / (n : ℝ) ^ 3 ∧
    isoProb n N v e = (2 * N / (n : ℝ) ^ 2) ^ e *
      Real.exp (logFalling N e + 2 * (N - e) * Real.log (1 - v / n) + θ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · obtain rfl : e = 0 := by omega
    exact ⟨0, by simp, by simp [isoProb]⟩
  have hn : 6 ≤ n := by nlinarith
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hNR : 32 * (N : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < N := by exact_mod_cast hN0
  have hvR : 2 * (v : ℝ) ≤ n := by exact_mod_cast hv
  have hv0 : (0 : ℝ) ≤ v := v.cast_nonneg
  have heR : (e : ℝ) ≤ N := by exact_mod_cast he
  have he0 : (0 : ℝ) ≤ e := e.cast_nonneg
  -- the numbers of pairs
  set M : ℝ := ((n.choose 2 : ℕ) : ℝ) with hM
  set M' : ℝ := (((n - v).choose 2 : ℕ) : ℝ) with hM'
  have hMe : M = n * (n - 1) / 2 := by rw [hM, Nat.cast_choose_two]
  have hMe' : M' = (n - v) * (n - v - 1) / 2 := by
    rw [hM', Nat.cast_choose_two, Nat.cast_sub (by omega)]
  have hM1 : 5 / 12 * (n : ℝ) ^ 2 ≤ M := by rw [hMe]; nlinarith
  have hM1' : 1 / 12 * (n : ℝ) ^ 2 ≤ M' := by rw [hMe']; nlinarith
  have hMM : M - M' ≤ n * v := by rw [hMe, hMe']; nlinarith
  have hMM0 : M' ≤ M := by rw [hMe, hMe']; nlinarith
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hM0 : 0 < M := by linarith
  have hM0' : 0 < M' := by linarith
  have hNM : N ≤ n.choose 2 := by
    have : (N : ℝ) ≤ M := by linarith
    rw [hM] at this
    exact_mod_cast this
  have hNeR : ((N - e : ℕ) : ℝ) = N - e := by rw [Nat.cast_sub he]
  have hNM' : N - e ≤ (n - v).choose 2 := by
    have : ((N - e : ℕ) : ℝ) ≤ M' := by rw [hNeR]; linarith
    rw [hM'] at this
    exact_mod_cast this
  -- the four comparisons
  set u : ℝ := 1 - v / n with hu
  have hu0 : 1 / 2 ≤ u := by
    have : (v : ℝ) / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
    linarith
  set w : ℝ := 1 - v / (n - 1) with hw
  have hw0 : 1 / 3 ≤ w := by
    have : (v : ℝ) / (n - 1) ≤ 2 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hMuw : M' = M * u * w := by
    rw [hMe, hMe', hu, hw]
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hMn : M = (n : ℝ) ^ 2 / 2 * (1 - 1 / n) := by rw [hMe]; field_simp
  have t1 : |Real.log (1 - 1 / n)| ≤ 2 / n := by
    have h1 : (1 : ℝ) / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
    exact (Real.abs_log_one_sub_le (by positivity) h1).trans (le_of_eq (by ring))
  have t2 : |Real.log w - Real.log u| ≤ 3 * v / (n : ℝ) ^ 2 := by
    have h1 : w ≤ u := by
      rw [hu, hw]
      have : (v : ℝ) / n ≤ v / (n - 1) := by
        apply div_le_div_of_nonneg_left hv0 (by linarith) (by linarith)
      linarith
    refine (Real.abs_log_sub_log_le (c := w) (by linarith) le_rfl h1).trans ?_
    rw [abs_sub_comm, abs_of_nonneg (by linarith), div_le_div_iff₀ (by linarith) hn2]
    have h2 : u - w = v / (n * (n - 1)) := by
      rw [hu, hw]
      have : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have h3 : w = (n - 1 - v) / (n - 1) := by
      rw [hw]
      have : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [h2, h3, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by nlinarith) (by linarith)]
    have h4 : (n : ℝ) ≤ 3 * (n - 1 - v) := by linarith
    have h5 : 0 ≤ (v : ℝ) * n * (n - 1) := by
      have : (0 : ℝ) ≤ n - 1 := by linarith
      positivity
    nlinarith
  have t3 := abs_logFalling_sub_le hM0' hMM0 (j := N - e) (by rw [hNeR]; linarith)
  have t4 := abs_logFalling_sub_logFalling_le hM0 he (by linarith)
  have t3' : |logFalling M' (N - e) - logFalling M (N - e)| ≤
      128 * (N : ℝ) ^ 2 * v / (n : ℝ) ^ 3 := by
    refine t3.trans ?_
    have h1 : ((N - e : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by gcongr; omega
    calc ((N - e : ℕ) : ℝ) ^ 2 * (M - M') / (M' * M)
        ≤ (N : ℝ) ^ 2 * (n * v) / (1 / 12 * (n : ℝ) ^ 2 * (5 / 12 * (n : ℝ) ^ 2)) := by
          have : 0 ≤ M - M' := by linarith
          gcongr
      _ = 144 / 5 * ((N : ℝ) ^ 2 * v / (n : ℝ) ^ 3) := by field_simp; ring
      _ ≤ 128 * ((N : ℝ) ^ 2 * v / (n : ℝ) ^ 3) := by gcongr; norm_num
      _ = _ := by ring
  have t4' : |logFalling M (N - e) - logFalling M N| ≤ 8 * e * N / (n : ℝ) ^ 2 := by
    refine t4.trans ?_
    calc 2 * (e : ℝ) * N / M ≤ 2 * (e : ℝ) * N / (5 / 12 * (n : ℝ) ^ 2) := by gcongr
      _ = 24 / 5 * (e * N / (n : ℝ) ^ 2) := by field_simp; ring
      _ ≤ 8 * (e * N / (n : ℝ) ^ 2) := by gcongr; norm_num
      _ = _ := by ring
  refine ⟨-(e * Real.log (1 - 1 / n)) + (N - e) * (Real.log w - Real.log u) +
    (logFalling M (N - e) - logFalling M N) +
    (logFalling M' (N - e) - logFalling M (N - e)), ?_, ?_⟩
  · refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)) t4')) t3')
    · rw [abs_neg, abs_mul, abs_of_nonneg he0]
      calc (e : ℝ) * _ ≤ e * (2 / n) := by gcongr
        _ = _ := by ring
    · rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ N - e)]
      calc ((N : ℝ) - e) * _ ≤ N * (3 * v / (n : ℝ) ^ 2) := by
            gcongr
            linarith
        _ = _ := by ring
  · rw [isoProb_eq_descFactorial he hNM, Real.cast_descFactorial_eq_exp he,
      Real.cast_descFactorial_eq_exp hNM', Real.cast_descFactorial_eq_exp hNM, ← hM, ← hM']
    have p1 : ∀ {x : ℝ}, 0 < x → ∀ j : ℕ, x ^ j = Real.exp (j * Real.log x) := fun hx j => by
      rw [Real.exp_natCast_mul, Real.exp_log hx]
    have q1 : (0 : ℝ) < 1 - 1 / n := by
      have h1 : (1 : ℝ) / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
      linarith
    have q2 : Real.log M' = Real.log M + Real.log u + Real.log w := by
      rw [hMuw, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity)]
    have q3 : Real.log (2 * N / (n : ℝ) ^ 2) = Real.log N + Real.log (1 - 1 / n) - Real.log M := by
      rw [← Real.log_mul (by positivity) q1.ne', ← Real.log_div (by positivity) (by positivity)]
      congr 1
      rw [hMn]
      have : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [p1 hN1, p1 hM0, p1 hM0', p1 (x := 2 * N / (n : ℝ) ^ 2) (by positivity), ← Real.exp_add,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, q2, q3, hNeR]
    congr 1
    ring

/-- The probability that given subgraphs are isolated, with `v` points and `e` edges together, as
the main term `(2N / n²)^e e^{-2Nv/n}` and an error in the exponent. -/
theorem isoProb_eq_exp {v e : ℕ} (hv : 2 * v ≤ n) (he : 2 * e ≤ N) (hN : 32 * N ≤ n ^ 2) :
    ∃ δ : ℝ, |δ| ≤ 3 * (e : ℝ) ^ 2 / N + 2 * N * (v : ℝ) ^ 2 / (n : ℝ) ^ 2 + 4 * e * v / n +
      (2 * e / n + 3 * N * v / (n : ℝ) ^ 2 + 8 * e * N / (n : ℝ) ^ 2 +
        128 * (N : ℝ) ^ 2 * v / (n : ℝ) ^ 3) ∧
      isoProb n N v e = (2 * N / (n : ℝ) ^ 2) ^ e * Real.exp (-(2 * N * v / n)) * Real.exp δ := by
  obtain ⟨θ, hθ, h⟩ := isoProb_eq hv (by omega : e ≤ N) hN
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · obtain rfl : e = 0 := by omega
    exact ⟨θ, by simpa using hθ, by rw [h]; simp⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hN; omega
    · exact hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN1 : (0 : ℝ) < N := by exact_mod_cast hN0
  have he0 : (0 : ℝ) ≤ e := e.cast_nonneg
  have heR : 2 * (e : ℝ) ≤ N := by exact_mod_cast he
  set x : ℝ := v / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ hn0]
    have : 2 * (v : ℝ) ≤ n := by exact_mod_cast hv
    linarith
  have h1 : |logFalling N e| ≤ 3 * (e : ℝ) ^ 2 / N := by
    have h2 := Real.abs_logFalling_add_le hN1 (b := e) (by linarith)
    have h3 : (e : ℝ) / N ≤ (e : ℝ) ^ 2 / N := by
      gcongr
      exact_mod_cast Nat.le_self_pow two_ne_zero e
    have h4 : (e : ℝ) ^ 3 / N ^ 2 ≤ (e : ℝ) ^ 2 / N := by
      rw [div_le_div_iff₀ (by positivity) hN1]
      nlinarith [mul_nonneg (sq_nonneg (e : ℝ)) hN1.le]
    have h5 : (e : ℝ) ^ 2 / (2 * N) = (e : ℝ) ^ 2 / N / 2 := by ring
    have h6 : 3 * (e : ℝ) ^ 2 / N = 3 * ((e : ℝ) ^ 2 / N) := by ring
    have h7 : 0 ≤ (e : ℝ) ^ 2 / N := by positivity
    rw [h5] at h2
    rw [h6]
    have h8 := abs_le.1 h2
    rw [abs_le]
    constructor <;> linarith [h8.1, h8.2]
  have h2 : |Real.log (1 - x) + x| ≤ x ^ 2 := by
    have h3 := Real.log_one_sub_le hx0 (by linarith)
    have h4 := Real.le_log_one_sub hx0 hx1
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 / 2 - x)]
  have h3 := Real.abs_log_one_sub_le hx0 hx1
  refine ⟨logFalling N e + (2 * N * (Real.log (1 - x) + x) - 2 * e * Real.log (1 - x)) + θ, ?_, ?_⟩
  · refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) hθ)
    rw [add_assoc]
    refine add_le_add h1 ((abs_sub _ _).trans (add_le_add ?_ ?_))
    · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
      calc 2 * (N : ℝ) * |Real.log (1 - x) + x| ≤ 2 * N * x ^ 2 := by gcongr
        _ = _ := by rw [hx]; ring
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * e)]
      calc 2 * (e : ℝ) * |Real.log (1 - x)| ≤ 2 * e * (2 * x) := by gcongr
        _ = _ := by rw [hx]; ring
  · rw [h, mul_assoc (_ ^ e), ← Real.exp_add]
    congr 2
    rw [show 2 * (N : ℝ) * v / n = 2 * N * x by rw [hx]; ring]
    ring

/-- `(a)_j / (b)_j ≤ (a / b)^j` for `a ≤ b`, factor by factor. -/
private theorem descFactorial_div_le {a b j : ℕ} (hab : a ≤ b) (hj : j ≤ b) :
    (a.descFactorial j : ℝ) / b.descFactorial j ≤ ((a : ℝ) / b) ^ j := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    Nat.cast_prod, ← prod_div_distrib, ← card_range j, ← prod_const, card_range]
  refine prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
  have hi : i < b := (mem_range.1 hi).trans_le hj
  have hb : (0 : ℝ) < b := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt hi) hb]
  rcases Nat.lt_or_ge a i with h | h
  · rw [Nat.sub_eq_zero_of_le h.le]; simp; positivity
  · rw [Nat.cast_sub h, Nat.cast_sub hi.le]
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

/-- `binom(a, N - e) / binom(M, N) ≤ ((N)_e / (M)_e) (a / (M - e))^{N-e}`, for `a + e ≤ M`: the
probability that `Γ_{n,N}` contains `e` given edges and all its other edges are among `a` given
pairs. -/
theorem choose_div_choose_le {a M e : ℕ} (he : e ≤ N) (h : N ≤ M) (ha : a + e ≤ M) :
    (a.choose (N - e) : ℝ) / M.choose N ≤ (N.descFactorial e : ℝ) / M.descFactorial e *
      ((a : ℝ) / (M - e : ℕ)) ^ (N - e) := by
  have h1 := Nat.descFactorial_mul_descFactorial (n := M) he
  have h2 : 0 < (M - e).descFactorial (N - e) := Nat.descFactorial_pos.2 (by omega)
  have h3 : 0 < M.descFactorial e := Nat.descFactorial_pos.2 (he.trans h)
  have key := descFactorial_div_le (a := a) (b := M - e) (j := N - e) (by omega) (by omega)
  rw [choose_div_choose he h, ← h1, Nat.cast_mul]
  calc (N.descFactorial e : ℝ) * a.descFactorial (N - e) /
        ((M - e).descFactorial (N - e) * M.descFactorial e)
      = (N.descFactorial e : ℝ) / M.descFactorial e *
        (a.descFactorial (N - e) / (M - e).descFactorial (N - e)) := by field_simp
    _ ≤ _ := by gcongr

/-- `(N)_e / (M)_e ≤ (N / M)^e` for `N ≤ M`. -/
theorem descFactorial_div_descFactorial_le {M e : ℕ} (he : e ≤ N) (h : N ≤ M) :
    (N.descFactorial e : ℝ) / M.descFactorial e ≤ ((N : ℝ) / M) ^ e :=
  descFactorial_div_le h (he.trans h)

/-- An upper bound of the probability that given subgraphs are isolated, without conditions. -/
theorem isoProb_le {v e : ℕ} (he : e ≤ N) (h : N ≤ n.choose 2)
    (hve : (n - v).choose 2 + e ≤ n.choose 2) :
    isoProb n N v e ≤ (N.descFactorial e : ℝ) / (n.choose 2).descFactorial e *
      (((n - v).choose 2 : ℝ) / (n.choose 2 - e : ℕ)) ^ (N - e) := by
  rw [isoProb, ite_eq_left he]
  exact choose_div_choose_le he h hve

/-- A subgraph with `v` points and fewer than `v` edges has no more edges than there are pairs with
one of its points. -/
theorem pairs_outside_add_edges_le {v e : ℕ} (hv : v ≤ n) (hev : e + 1 ≤ v) :
    (n - v).choose 2 + e ≤ n.choose 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hv
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  have h1 : (w : ℝ) ≤ (w : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero w
  have h2 : (e : ℝ) ≤ w := by exact_mod_cast Nat.le_of_succ_le_succ hev
  have h3 : (0 : ℝ) ≤ m * (w + 1) := by positivity
  have : (((w + 1 + m - (w + 1)).choose 2 + e : ℕ) : ℝ) ≤ (((w + 1 + m).choose 2 : ℕ) : ℝ) := by
    rw [Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast
    nlinarith
  exact_mod_cast this

/-- An upper bound of the probability that given subgraphs are isolated, with the order of magnitude
of its main term, up to a factor to the power `e`. -/
theorem isoProb_le_exp {v e : ℕ} (he : e ≤ N) (h : N ≤ n.choose 2) (hv : v ≤ n)
    (hve : (n - v).choose 2 + e ≤ n.choose 2) :
    isoProb n N v e ≤ (2 * Real.exp 3) ^ e * ((2 * N / (n : ℝ) ^ 2) ^ e *
      Real.exp (-(2 * N * v / n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hN : N = 0 := by simpa using h
    subst hN
    obtain rfl : e = 0 := by omega
    simp [isoProb]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hvn : (v : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hv
  have hv0 : (0 : ℝ) ≤ v / n := by positivity
  have heN : (e : ℝ) ≤ N := by exact_mod_cast he
  have hNM : (N : ℝ) ≤ (n.choose 2 : ℕ) := by exact_mod_cast h
  have he0 : (0 : ℝ) ≤ e := e.cast_nonneg
  -- the edges of the subgraphs
  have h1 : (N.descFactorial e : ℝ) / (n.choose 2).descFactorial e ≤
      (2 * (2 * N / (n : ℝ) ^ 2)) ^ e := by
    refine (descFactorial_div_le h (he.trans h)).trans ?_
    rcases Nat.eq_zero_or_pos e with rfl | he'
    · simp
    have hn2 : 2 ≤ n := by
      by_contra hn2
      rw [Nat.choose_eq_zero_of_lt (by omega)] at h
      omega
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    gcongr
    rw [Nat.cast_choose_two, ← mul_div_assoc,
      div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      (mul_nonneg hn0.le (by linarith : (0 : ℝ) ≤ n - 2))]
  -- the other edges
  have h2 : (((n - v).choose 2 : ℝ) / (n.choose 2 - e : ℕ)) ^ (N - e) ≤
      Real.exp (e + 2 * e) * Real.exp (-(2 * N * v / n)) := by
    rw [← Real.exp_add]
    rcases he.eq_or_lt with rfl | he'
    · rw [Nat.sub_self, pow_zero]
      refine Real.one_le_exp ?_
      have : 2 * (e : ℝ) * v / n = 2 * e * (v / n) := by ring
      rw [this]
      nlinarith
    have hNe : ((N - e : ℕ) : ℝ) = N - e := by rw [Nat.cast_sub he]
    have hMe : ((n.choose 2 - e : ℕ) : ℝ) = (n.choose 2 : ℕ) - e := by
      rw [Nat.cast_sub (he.trans h)]
    have heN' : (e : ℝ) < N := by exact_mod_cast he'
    have hMe0 : (0 : ℝ) < (n.choose 2 : ℕ) - e := by linarith
    have h3 : (((n - v).choose 2 : ℕ) : ℝ) ≤ (n.choose 2 : ℕ) * Real.exp (-(2 * (v / n))) := by
      have h4 : (1 - (v : ℝ) / n) ^ 2 ≤ Real.exp (-(2 * (v / n))) := by
        have : Real.exp (-(2 * ((v : ℝ) / n))) = Real.exp (-(v / n)) ^ 2 := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
        rw [this]
        have := Real.add_one_le_exp (-((v : ℝ) / n))
        gcongr
        · linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))
      rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub hv]
      have : (n : ℝ) * (n - 1) / 2 * (1 - v / n) ^ 2 =
          (n - v) * (n - v - 1) / 2 + (n - v) * v / (2 * n) := by field_simp; ring
      rw [this]
      have : (0 : ℝ) ≤ n - v := by rw [sub_nonneg]; exact_mod_cast hv
      have : 0 ≤ ((n : ℝ) - v) * v / (2 * n) := by positivity
      linarith
    have h5 : (((n - v).choose 2 : ℕ) : ℝ) / (n.choose 2 - e : ℕ) ≤
        Real.exp (e / ((n.choose 2 : ℕ) - e) - 2 * (v / n)) := by
      rw [hMe, div_le_iff₀ hMe0]
      refine h3.trans ?_
      have h6 : ((n.choose 2 : ℕ) : ℝ) ≤
          Real.exp (e / ((n.choose 2 : ℕ) - e)) * ((n.choose 2 : ℕ) - e) := by
        have := Real.add_one_le_exp ((e : ℝ) / ((n.choose 2 : ℕ) - e))
        calc ((n.choose 2 : ℕ) : ℝ)
            = (e / ((n.choose 2 : ℕ) - e) + 1) * ((n.choose 2 : ℕ) - e) := by
              field_simp; ring
          _ ≤ _ := by gcongr
      rw [sub_eq_add_neg, Real.exp_add]
      calc _ ≤ Real.exp (e / ((n.choose 2 : ℕ) - e)) * ((n.choose 2 : ℕ) - e) *
            Real.exp (-(2 * (v / n))) := by gcongr
        _ = _ := by ring
    refine (pow_le_pow_left₀ (by positivity) h5 _).trans ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp, hNe]
    have h7 : ((N : ℝ) - e) * (e / ((n.choose 2 : ℕ) - e)) ≤ e := by
      rw [mul_div_assoc', div_le_iff₀ hMe0]
      nlinarith
    have h8 : 2 * (N : ℝ) * v / n = 2 * N * (v / n) := by ring
    rw [h8]
    nlinarith
  calc isoProb n N v e ≤ _ := isoProb_le he h hve
    _ ≤ (2 * (2 * N / (n : ℝ) ^ 2)) ^ e *
        (Real.exp (e + 2 * e) * Real.exp (-(2 * N * v / n))) := by gcongr
    _ = _ := by
      rw [show (e : ℝ) + 2 * e = e * 3 by ring, Real.exp_natCast_mul, mul_pow, mul_pow]
      ring

/-- The probability that two groups of subgraphs are isolated: when the first ones are, the rest of
the random graph is a random graph on the other points. The edges of the second group join points of
that group (`he'`). -/
theorem isoProb_add {v e v' e' : ℕ} (he : e ≤ N)
    (he' : (n - (v + v')).choose 2 + e' ≤ (n - v).choose 2) :
    isoProb n N (v + v') (e + e') = isoProb n N v e * isoProb (n - v) (N - e) v' e' := by
  unfold isoProb
  rw [ite_eq_left he]
  by_cases h1 : e + e' ≤ N
  · rw [ite_eq_left h1, ite_eq_left (by omega : e' ≤ N - e), Nat.sub_sub, Nat.sub_sub]
    rcases Nat.lt_or_ge ((n - v).choose 2) (N - e) with h2 | h2
    · rw [Nat.choose_eq_zero_of_lt (by omega : (n - (v + v')).choose 2 < N - (e + e'))]
      simp
    · have : ((((n - v).choose 2).choose (N - e) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos h2).ne'
      field_simp
  · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ e' ≤ N - e), mul_zero]

/-! ### Sequences `N(n)` -/

section Sequences

open Filter Asymptotics
open scoped Topology

variable {N : ℕ → ℕ}

/-- `P(Γ_{n,N} ∋ e_1, …, e_m) ~ (2N / n²)^m` for a fixed number `m` of edges, when `N → ∞`. -/
theorem edgeProb_isEquivalent (hN : Admissible N)
    (hlim : Tendsto N atTop atTop) (m : ℕ) :
    (fun n => edgeProb n (N n) m) ~[atTop] fun n => (2 * N n / (n : ℝ) ^ 2) ^ m := by
  have hM : Tendsto (fun n : ℕ => n.choose 2) atTop atTop :=
    tendsto_atTop_mono' _ hN hlim
  have h1 := (isEquivalent_descFactorial m).comp_tendsto hlim
  have h2 := (isEquivalent_descFactorial m).comp_tendsto hM
  have h3 : (fun n : ℕ => ((n.choose 2 : ℕ) : ℝ) ^ m) ~[atTop] fun n =>
      ((n : ℝ) ^ 2 / (2 : ℕ).factorial) ^ m := (isEquivalent_choose 2).pow m
  have h4 := h1.div (h2.trans h3)
  refine (h4.congr_left ?_).congr_right ?_
  · filter_upwards [hN, hlim.eventually_ge_atTop m] with n h h'
    simp only [Function.comp, Pi.div_apply]
    exact (edgeProb_eq_descFactorial h m).symm
  · refine Eventually.of_forall fun n => ?_
    simp only [Function.comp, Pi.div_apply, Nat.factorial_two, Nat.cast_ofNat]
    rw [← div_pow, div_div_eq_mul_div, mul_comm]

/-- `N(n) ~ cn` edges are, from some point on, not more than the number of pairs. -/
theorem admissible_of_tendsto_div {c : ℝ} (h : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Admissible N := by
  have h1 : ∀ᶠ n : ℕ in atTop, 2 * (c + 1) + 1 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h.eventually_le_const (lt_add_one c), h1, eventually_gt_atTop 0] with n h2 h3 h4
  have hn : (0 : ℝ) < n := by exact_mod_cast h4
  rw [div_le_iff₀ hn] at h2
  have h5 : (N n : ℝ) ≤ n.choose 2 := by
    rw [Nat.cast_choose_two]; nlinarith
  exact_mod_cast h5

end Sequences

end Erdos1960
