module

public import Erdos1960.Model.Asymptotic
public import Erdos1960.Section2.TreeTuples
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Section 2: the exponent of the mean number of isolated trees

The mean number of isolated trees of order `k` is `n (k^{k-2} / k!) (2N/n)^{k-1}` times the
exponential of an explicit sum. The comparison of this sum with `-2kN/n` gives the formula (2.18)
with a bound that is uniform in `k`, and the comparison of the sums for `(n, N)` and for
`(n - j, N - j + 1)` shows how little the mean number changes when a tree of order `j` is
removed. -/

@[expose] public section

namespace Erdos1960

open Finset

open Real (logFalling)

variable {n N : ℕ}

private theorem abs_exp_sub_one_le_mul_exp (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.one_le_exp h])]
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h])]
    have h1 := Real.add_one_le_exp x
    have h2 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith

/-- `|log (1 - x) + x| ≤ x²` and `|log (1 - x)| ≤ 2 x` for `0 ≤ x ≤ 1 / 2`. -/
private theorem abs_log_one_sub_add_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ x ^ 2 ∧ |Real.log (1 - x)| ≤ 2 * x := by
  have h2 := Real.log_one_sub_le h0 (by linarith)
  have h3 := Real.le_log_one_sub h0 h1
  have h4 : x ^ 3 ≤ x ^ 2 / 2 := by nlinarith [sq_nonneg x]
  have h5 : x ^ 2 ≤ x / 2 := by nlinarith
  exact ⟨abs_le.2 ⟨by linarith, by linarith [sq_nonneg x]⟩,
    abs_le.2 ⟨by linarith, by linarith [sq_nonneg x]⟩⟩

/-- The mean number of isolated trees of order `k`, as a main term and an exponential with an
explicit error. -/
theorem mean_treeCount_eq_exponent {k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (hkN : k - 1 ≤ N)
    (hN : 32 * N ≤ n ^ 2) : ∃ θ : ℝ,
    |θ| ≤ 2 * (k - 1 : ℕ) / n + 3 * N * k / (n : ℝ) ^ 2 + 8 * (k - 1 : ℕ) * N / (n : ℝ) ^ 2 +
      128 * (N : ℝ) ^ 2 * k / (n : ℝ) ^ 3 ∧
    mean n N (fun G => (treeCount k G : ℝ)) =
      (k : ℝ) ^ (k - 2) / k.factorial * (n * (2 * N / n) ^ (k - 1)) *
        Real.exp (logFalling n k + logFalling N (k - 1) +
          2 * (N - (k - 1 : ℕ)) * Real.log (1 - k / n) + θ) := by
  obtain ⟨θ, h1, h2⟩ := isoProb_eq hkn hkN hN
  refine ⟨θ, h1, ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [mean_treeCount_eq_descFactorial hk, h2, Real.cast_descFactorial_eq_exp (by omega),
    show logFalling n k + logFalling N (k - 1) + 2 * (N - (k - 1 : ℕ)) * Real.log (1 - k / n) + θ =
      logFalling n k + (logFalling N (k - 1) + 2 * (N - (k - 1 : ℕ)) * Real.log (1 - k / n) + θ)
      by ring, Real.exp_add (logFalling n k)]
  have h3 : (n : ℝ) ^ k * (2 * N / (n : ℝ) ^ 2) ^ (k - 1) = n * (2 * N / n) ^ (k - 1) := by
    obtain ⟨e, rfl⟩ : ∃ e, k = e + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm ((n : ℝ) ^ e), mul_assoc, ← mul_pow]
    congr 2
    field_simp
  rw [← h3]
  ring

/-- The error of `mean_treeCount_eq_exponent` is `O(k / n)` when `N = O(n)`. -/
theorem treeExponent_error_le {k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b)
    (hN : (N : ℝ) ≤ b * n) :
    2 * ((k - 1 : ℕ) : ℝ) / n + 3 * N * k / (n : ℝ) ^ 2 + 8 * (k - 1 : ℕ) * N / (n : ℝ) ^ 2 +
      128 * (N : ℝ) ^ 2 * k / (n : ℝ) ^ 3 ≤ (2 + 11 * b + 128 * b ^ 2) * (k / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (N : ℝ) / n ≤ b := (div_le_iff₀ hn0).2 hN
  have he : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
  set x : ℝ := (N : ℝ) / n
  have hx0 : 0 ≤ x := by positivity
  calc _ = 2 * (((k - 1 : ℕ) : ℝ) / n) + 3 * x * (k / n) + 8 * x * (((k - 1 : ℕ) : ℝ) / n) +
        128 * x ^ 2 * (k / n) := by simp only [x]; field_simp
    _ ≤ 2 * ((k : ℝ) / n) + 3 * b * (k / n) + 8 * b * ((k : ℝ) / n) +
        128 * b ^ 2 * (k / n) := by gcongr
    _ = _ := by ring

theorem treeMean_eq_mul_exp {n N k : ℕ} : treeMean k n N = (k : ℝ) ^ (k - 2) / k.factorial *
    (n * (2 * N / n) ^ (k - 1)) * Real.exp (-(k * (2 * N / n))) := by
  rw [treeMean, m]; ring

theorem treeMean_pos_of_edges {n N k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) (hN : k = 1 ∨ 0 < N) :
    0 < treeMean k n N := by
  rw [treeMean_eq_mul_exp]
  rcases hN with rfl | hN
  · simp; positivity
  · positivity

/-- `log ((n)_k / n^k) = O(k² / n)`. -/
theorem abs_logFalling_points_le {k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) (h2k : 2 * k ≤ n)
    (hkn : (k : ℝ) ^ 2 ≤ n) : |logFalling n k| ≤ 3 * ((k : ℝ) ^ 2 / n) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2k' : 2 * (k : ℝ) ≤ n := by exact_mod_cast h2k
  set K : ℝ := (k : ℝ) ^ 2 / n with hK
  have hK0 : 0 < K := by positivity
  have hK1 : K ≤ 1 := (div_le_one hn0').2 hkn
  have hkK : (k : ℝ) / n ≤ K := by rw [hK]; gcongr; nlinarith
  have h2 := Real.abs_logFalling_add_le hn0' (b := k) (by linarith)
  have h3 : (k : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ K := by
    calc (k : ℝ) ^ 3 / (n : ℝ) ^ 2 = K * (k / n) := by rw [hK]; field_simp
      _ ≤ K * 1 := by gcongr; exact hkK.trans hK1
      _ = K := mul_one _
  have h4 : (k : ℝ) ^ 2 / (2 * n) = K / 2 := by rw [hK]; field_simp
  rw [h4] at h2
  have h5 := abs_le.1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `log ((N)_{k-1} / N^{k-1}) = O((k² - k) / N)`. -/
theorem abs_logFalling_edges_le {k : ℕ} (hk : 1 ≤ k) (hkN : k = 1 ∨ (k : ℝ) ^ 2 ≤ N) :
    |logFalling N (k - 1)| ≤ 2 * (((k : ℝ) ^ 2 - k) / N) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have he' : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hkk : 0 ≤ (k : ℝ) ^ 2 - k := by nlinarith
  set J : ℝ := ((k : ℝ) ^ 2 - k) / N with hJ
  have hJ0 : 0 ≤ J := by positivity
  rcases hkN with rfl | hkN
  · simpa using hJ0
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    simpa using hJ0
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast h
  have hN0' : (0 : ℝ) < N := by nlinarith
  have h2 := Real.abs_logFalling_add_le hN0' (b := k - 1) (by rw [he']; nlinarith)
  rw [he'] at h2
  have h3 : ((k : ℝ) - 1) ^ 3 / (N : ℝ) ^ 2 ≤ (k - 1) / N := by
    rw [div_le_div_iff₀ (by positivity) hN0']
    have : ((k : ℝ) - 1) ^ 2 ≤ N := by nlinarith
    calc ((k : ℝ) - 1) ^ 3 * N = ((k : ℝ) - 1) * N * ((k : ℝ) - 1) ^ 2 := by ring
      _ ≤ ((k : ℝ) - 1) * N * N := by
          gcongr
      _ = _ := by ring
  have h4 : ((k : ℝ) - 1) ^ 2 / (2 * N) + 2 * ((k - 1) / N) ≤ 2 * J := by
    rw [hJ, ← sub_nonneg]
    have : 2 * (((k : ℝ) ^ 2 - k) / N) - (((k : ℝ) - 1) ^ 2 / (2 * N) + 2 * ((k - 1) / N)) =
        (4 * (k ^ 2 - k) - (k - 1) ^ 2 - 4 * (k - 1)) / (2 * N) := by field_simp; ring
    rw [this]
    apply div_nonneg _ (by positivity)
    nlinarith
  have h5 := abs_le.1 h2
  have h6 : 0 ≤ ((k : ℝ) - 1) ^ 2 / (2 * N) := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `2 (N - k + 1) log (1 - k/n) = -2kN/n + O(k² / n)` when `N = O(n)`. -/
theorem abs_edges_mul_log_le {k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) (h2k : 2 * k ≤ n) {b : ℝ}
    (hNb : (N : ℝ) ≤ |b| * n) :
    |2 * (N - (k - 1 : ℕ)) * Real.log (1 - k / n) + k * (2 * N / n)| ≤
      (4 + 2 * |b|) * ((k : ℝ) ^ 2 / n) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2k' : 2 * (k : ℝ) ≤ n := by exact_mod_cast h2k
  have he' : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  obtain ⟨h2, h3⟩ := abs_log_one_sub_add_le (x := (k : ℝ) / n) (by positivity)
    (by rw [div_le_iff₀ hn0']; linarith)
  have h4 : 2 * (N - (k - 1 : ℕ)) * Real.log (1 - k / n) + k * (2 * N / n) =
      2 * N * (Real.log (1 - k / n) + k / n) - 2 * (k - 1) * Real.log (1 - k / n) := by
    rw [he']; ring
  have hk1 : (0 : ℝ) ≤ k - 1 := by linarith
  rw [h4]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul (2 * (N : ℝ)), abs_mul (2 * ((k : ℝ) - 1)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * N),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k - 1))]
  calc 2 * N * |Real.log (1 - k / n) + k / n| + 2 * (k - 1) * |Real.log (1 - k / n)|
      ≤ 2 * (|b| * n) * (k / n) ^ 2 + 2 * k * (2 * (k / n)) := by gcongr; linarith
    _ = _ := by field_simp; ring

/-- The formula `M(τ_k) = M_{n,N} (1 + O(k²/n + (k² - k)/N))` for `n ≥ 32 b`. -/
theorem abs_mean_treeCount_sub_le_large {b C₁ : ℝ} (hC₁ : C₁ = 9 + 22 * |b| + 128 * |b| ^ 2)
    {k : ℕ} (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hbn : 32 * |b| ≤ n) (hN : (N : ℝ) ≤ b * n)
    (hkn : (k : ℝ) ^ 2 ≤ n) (hkN : k = 1 ∨ (k : ℝ) ^ 2 ≤ N) :
    |mean n N (fun G => (treeCount k G : ℝ)) - treeMean k n N| ≤
      C₁ * Real.exp (2 * C₁) * ((k : ℝ) ^ 2 / n + ((k : ℝ) ^ 2 - k) / N) * treeMean k n N := by
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkk : 0 ≤ (k : ℝ) ^ 2 - k := by nlinarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ht0 : 0 < treeMean k n N := treeMean_pos_of_edges hk (by omega) (hkN.imp id fun h => by
    have : (0 : ℝ) < N := by nlinarith
    exact_mod_cast this)
  have hNb : (N : ℝ) ≤ |b| * n := hN.trans (by gcongr; exact le_abs_self b)
  have h2k : 2 * k ≤ n := by
    rcases Nat.lt_or_ge k 2 with h | h
    · omega
    · have h1 : k ^ 2 ≤ n := by exact_mod_cast hkn
      nlinarith
  have h2k' : 2 * (k : ℝ) ≤ n := by exact_mod_cast h2k
  have heN : k - 1 ≤ N := by
    rcases hkN with rfl | hkN
    · simp
    · have : (k : ℝ) ≤ N := by nlinarith
      have : k ≤ N := by exact_mod_cast this
      omega
  have h32 : 32 * N ≤ n ^ 2 := by
    have : 32 * (N : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    exact_mod_cast this
  obtain ⟨θ, hθ, h1⟩ := mean_treeCount_eq_exponent hk h2k heN h32
  have he' : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  set K : ℝ := (k : ℝ) ^ 2 / n with hK
  set J : ℝ := ((k : ℝ) ^ 2 - k) / N with hJ
  have hK0 : 0 < K := by positivity
  have hJ0 : 0 ≤ J := by positivity
  have hK1 : K ≤ 1 := (div_le_one hn0').2 hkn
  have hJ1 : J ≤ 1 := by
    rcases hkN with rfl | hkN
    · simp [hJ]
    · exact div_le_one_of_le₀ (by linarith) hN0
  have hkK : (k : ℝ) / n ≤ K := by rw [hK]; gcongr; nlinarith
  -- the four parts of the exponent
  have e1 := abs_logFalling_points_le hk (by omega) h2k hkn
  have e2 := abs_logFalling_edges_le hk hkN
  have e3 := abs_edges_mul_log_le hk (by omega) h2k hNb
  rw [← hK] at e1 e3
  rw [← hJ] at e2
  have e4 : |θ| ≤ (2 + 11 * |b| + 128 * |b| ^ 2) * K := by
    refine (hθ.trans (treeExponent_error_le hk (by omega) (abs_nonneg b) hNb)).trans ?_
    gcongr
  set X : ℝ := logFalling n k + logFalling N (k - 1) +
    2 * (N - (k - 1 : ℕ)) * Real.log (1 - k / n) + θ + k * (2 * N / n) with hX
  have hXle : |X| ≤ C₁ * (K + J) := by
    have h2 : X = logFalling n k + logFalling N (k - 1) +
      (2 * (N - (k - 1 : ℕ)) * Real.log (1 - k / n) + k * (2 * N / n)) + θ := by rw [hX]; ring
    have h3 : |X| ≤ 3 * K + 2 * J + (4 + 2 * |b|) * K + (2 + 11 * |b| + 128 * |b| ^ 2) * K := by
      rw [h2]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)) e4)
    have hb0 := abs_nonneg b
    refine h3.trans ?_
    rw [hC₁, ← sub_nonneg]
    have : (9 + 22 * |b| + 128 * |b| ^ 2) * (K + J) - (3 * K + 2 * J + (4 + 2 * |b|) * K +
        (2 + 11 * |b| + 128 * |b| ^ 2) * K) =
        9 * |b| * K + (7 + 22 * |b| + 128 * |b| ^ 2) * J := by ring
    rw [this]; positivity
  have h2 : mean n N (fun G => (treeCount k G : ℝ)) = treeMean k n N * Real.exp X := by
    rw [h1, treeMean_eq_mul_exp, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
    congr 2
    rw [hX]; ring
  have h3 := abs_exp_sub_one_le_mul_exp X
  have h4 : Real.exp |X| ≤ Real.exp (2 * C₁) := by
    rw [Real.exp_le_exp]
    refine hXle.trans ?_
    nlinarith
  rw [h2, show treeMean k n N * Real.exp X - treeMean k n N =
    (Real.exp X - 1) * treeMean k n N by ring, abs_mul, abs_of_pos ht0]
  gcongr
  calc |Real.exp X - 1| ≤ |X| * Real.exp |X| := h3
    _ ≤ C₁ * (K + J) * Real.exp (2 * C₁) := by gcongr
    _ = C₁ * Real.exp (2 * C₁) * (K + J) := by ring

/-- The difference of two values of `logFalling` with the same number of factors. -/
theorem abs_logFalling_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {k : ℕ} (hkx : 2 * (k : ℝ) ≤ x)
    (hky : 2 * (k : ℝ) ≤ y) :
    |logFalling x k - logFalling y k| ≤ 2 * (k : ℝ) ^ 2 * |x - y| / (x * y) := by
  rw [logFalling, logFalling, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i ∈ range k, |Real.log (1 - i / x) - Real.log (1 - i / y)| ≤
      2 * k * |x - y| / (x * y) := by
    intro i hi
    have hik : (i : ℝ) ≤ k := by exact_mod_cast (mem_range.1 hi).le
    have h1 : (i : ℝ) / x ≤ 1 / 2 := by rw [div_le_iff₀ hx]; linarith
    have h2 : (i : ℝ) / y ≤ 1 / 2 := by rw [div_le_iff₀ hy]; linarith
    refine (Real.abs_log_sub_log_le (c := 1 / 2) (by norm_num) (by linarith)
      (by linarith)).trans ?_
    have h3 : (1 - i / x) - (1 - i / y) = i * (x - y) / (x * y) := by field_simp; ring
    rw [h3, abs_div, abs_mul, abs_of_pos (mul_pos hx hy), Nat.abs_cast]
    calc (i : ℝ) * |x - y| / (x * y) / (1 / 2) = 2 * i * |x - y| / (x * y) := by ring
      _ ≤ _ := by gcongr
  refine (sum_le_sum h).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- The change of the factors `log (1 - k/n)` when `j` points and `j - 1` edges are removed. -/
theorem abs_edges_mul_log_sub_le {b n N n₁ N₁ j e k : ℝ} (hb : 0 < b) (hj : 1 ≤ j) (he : e = k - 1)
    (hk : 1 ≤ k) (hn₁ : n₁ = n - j) (hN₁ : N₁ = N - (j - 1)) (hn : 0 < n)
    (hNb : N ≤ b * n) (hn2 : n / 2 ≤ n₁) (h2 : 4 * k ≤ n) (heN : e ≤ N) :
    |2 * (N₁ - e) * Real.log (1 - k / n₁) - 2 * (N - e) * Real.log (1 - k / n)| ≤
      (8 + 8 * b) * (j * k / n) := by
  have hn0 : 0 < n₁ := by linarith
  have hk0 : 0 < k := by linarith
  have hj0 : 0 < j := by linarith
  have h3 : k / n₁ ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
  have h4 : k / n ≤ 1 / 2 := by rw [div_le_iff₀ hn]; linarith
  have h5 := (abs_log_one_sub_add_le (by positivity) h3).2
  have h6 := Real.abs_log_sub_log_le (c := 1 / 2) (by norm_num)
    (by linarith : (1 : ℝ) / 2 ≤ 1 - k / n₁) (by linarith : (1 : ℝ) / 2 ≤ 1 - k / n)
  have h7 : (1 - k / n₁) - (1 - k / n) = -(k * j / (n * n₁)) := by
    have : n = n₁ + j := by linarith
    field_simp
    rw [this]; ring
  rw [h7, abs_neg, abs_of_nonneg (by positivity : 0 ≤ k * j / (n * n₁))] at h6
  have h8 : k / n₁ ≤ 2 * (k / n) := by
    rw [div_le_iff₀ hn0]
    calc k = 2 * (k / n) * (n / 2) := by field_simp
      _ ≤ _ := by gcongr
  have h9 : k * j / (n * n₁) ≤ 2 * (k * j / n ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    calc k * j = 2 * (k * j / n ^ 2) * (n * (n / 2)) := by field_simp
      _ ≤ _ := by gcongr
  have h10 : 2 * (N₁ - e) * Real.log (1 - k / n₁) - 2 * (N - e) * Real.log (1 - k / n) =
      2 * (N - e) * (Real.log (1 - k / n₁) - Real.log (1 - k / n)) -
        2 * (j - 1) * Real.log (1 - k / n₁) := by rw [hN₁]; ring
  have he0 : 0 ≤ e := by linarith
  rw [h10]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul (2 * (N - e)), abs_mul (2 * (j - 1)),
    abs_of_nonneg (by linarith : 0 ≤ 2 * (N - e)), abs_of_nonneg (by linarith : 0 ≤ 2 * (j - 1))]
  have h11 : 2 * (N - e) * |Real.log (1 - k / n₁) - Real.log (1 - k / n)| ≤
      8 * b * (j * k / n) := by
    calc _ ≤ 2 * (b * n) * (2 * (k * j / n ^ 2) / (1 / 2)) := by
          gcongr
          · linarith
          · exact h6.trans (by gcongr)
      _ = _ := by field_simp; ring
  have h12 : 2 * (j - 1) * |Real.log (1 - k / n₁)| ≤ 8 * (j * k / n) := by
    calc _ ≤ 2 * j * (2 * (2 * (k / n))) := by
          gcongr
          · linarith
          · exact h5.trans (by gcongr)
      _ = _ := by ring
  linarith

/-- The change of the exponent of the mean number of isolated trees when `j` points and `j - 1`
edges are removed. -/
theorem abs_exponent_shift_le {a b C₁ C₂ C₃ n N n₁ N₁ j θ θ' : ℝ} {k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hC₁ : C₁ = 4 + 2 / a + 4 + 4 / a ^ 2 + (8 + 8 * b) + C₂ + 2 * C₃) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn₁ : n₁ = n - j) (hN₁ : N₁ = N - (j - 1)) (hn : 0 < n) (hN : 0 < N)
    (haN : a * n ≤ N) (hNb : N ≤ b * n) (hn2 : n / 2 ≤ n₁) (hN2 : a * n / 2 ≤ N₁)
    (h2 : 4 * (k : ℝ) ≤ n) (h4 : 4 * (k : ℝ) ≤ a * n)
    (hθ : |θ| ≤ C₂ * (k / n)) (hθ' : |θ'| ≤ C₃ * (k / n₁)) :
    |(Real.log n₁ - Real.log n) + (k - 1 : ℕ) * ((Real.log N₁ - Real.log N) -
        (Real.log n₁ - Real.log n)) +
      ((logFalling n₁ k + logFalling N₁ (k - 1) +
          2 * (N₁ - (k - 1 : ℕ)) * Real.log (1 - k / n₁) + θ') -
        (logFalling n k + logFalling N (k - 1) +
          2 * (N - (k - 1 : ℕ)) * Real.log (1 - k / n) + θ))| ≤ C₁ * (j * k / n) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hn0 : 0 < n₁ := by linarith
  have han : 0 < a * n := by positivity
  have hN0 : 0 < N₁ := by linarith
  set P := j * k / n with hP
  have hP0 : 0 < P := by positivity
  have hkP : k / n ≤ P := by rw [hP]; gcongr; nlinarith
  have hjP : j / n ≤ P := by rw [hP]; gcongr; nlinarith
  have hkn : (k : ℝ) / n ≤ 1 := by rw [div_le_one hn]; linarith
  have he0 : (0 : ℝ) ≤ (k - 1 : ℕ) := Nat.cast_nonneg _
  have hek : ((k - 1 : ℕ) : ℝ) ≤ k := by rw [he]; linarith
  -- the logarithms of the quotients of the numbers of points and of edges
  have p1 : |Real.log n₁ - Real.log n| ≤ 2 * (j / n) := by
    refine (Real.abs_log_sub_log_le (c := n / 2) (by positivity) hn2 (by linarith)).trans ?_
    rw [hn₁, show n - j - n = -j by ring, abs_neg, abs_of_pos (by linarith)]
    exact le_of_eq (by field_simp)
  have p2 : |Real.log N₁ - Real.log N| ≤ 2 / a * (j / n) := by
    refine (Real.abs_log_sub_log_le (c := a * n / 2) (by positivity) hN2 (by linarith)).trans ?_
    rw [hN₁, show N - (j - 1) - N = -(j - 1) by ring, abs_neg, abs_of_nonneg (by linarith)]
    calc (j - 1) / (a * n / 2) ≤ j / (a * n / 2) := by gcongr; linarith
      _ = _ := by field_simp
  have p3 : |((k - 1 : ℕ) : ℝ) * ((Real.log N₁ - Real.log N) - (Real.log n₁ - Real.log n))| ≤
      (2 / a + 2) * P := by
    rw [abs_mul, abs_of_nonneg he0]
    calc _ ≤ (k : ℝ) * (2 / a * (j / n) + 2 * (j / n)) := by
          gcongr
          exact (abs_sub _ _).trans (add_le_add p2 p1)
      _ = _ := by rw [hP]; ring
  -- the falling factorials
  have p4 : |logFalling n₁ k - logFalling n k| ≤ 4 * P := by
    refine (abs_logFalling_sub_le hn0 hn (by linarith) (by linarith)).trans ?_
    rw [hn₁, show n - j - n = -j by ring, abs_neg, abs_of_pos (by linarith), ← hn₁]
    calc 2 * (k : ℝ) ^ 2 * j / (n₁ * n) ≤ 2 * (k : ℝ) ^ 2 * j / (n / 2 * n) := by gcongr
      _ = 4 * P * (k / n) := by rw [hP]; field_simp; ring
      _ ≤ 4 * P * 1 := by gcongr
      _ = _ := mul_one _
  have p5 : |logFalling N₁ (k - 1) - logFalling N (k - 1)| ≤ 4 / a ^ 2 * P := by
    refine (abs_logFalling_sub_le hN0 hN (by linarith) (by linarith)).trans ?_
    rw [hN₁, show N - (j - 1) - N = -(j - 1) by ring, abs_neg, abs_of_nonneg (by linarith), ← hN₁]
    calc 2 * ((k - 1 : ℕ) : ℝ) ^ 2 * (j - 1) / (N₁ * N) ≤
          2 * (k : ℝ) ^ 2 * j / (a * n / 2 * (a * n)) := by
            gcongr
            linarith
      _ = 4 / a ^ 2 * P * (k / n) := by rw [hP]; field_simp; ring
      _ ≤ 4 / a ^ 2 * P * 1 := by gcongr
      _ = _ := mul_one _
  have p6 := abs_edges_mul_log_sub_le (e := ((k - 1 : ℕ) : ℝ)) hb hj he hk0 hn₁ hN₁ hn hNb hn2 h2
    (by linarith)
  have p7 : |θ| ≤ C₂ * P := hθ.trans (by gcongr)
  have p8 : |θ'| ≤ 2 * C₃ * P := by
    refine hθ'.trans ?_
    calc C₃ * (k / n₁) ≤ C₃ * (k / (n / 2)) := by gcongr
      _ = 2 * C₃ * (k / n) := by field_simp
      _ ≤ _ := by gcongr
  rw [← hP] at p6
  have p1' : |Real.log n₁ - Real.log n| ≤ 2 * P := p1.trans (by gcongr)
  have h := (abs_le.1 p1'); have h' := abs_le.1 p3; have h'' := abs_le.1 p4
  have q := (abs_le.1 p5); have q' := abs_le.1 p6; have q'' := abs_le.1 p7
  have q3 := abs_le.1 p8
  have hC : C₁ * P = 2 * P + (2 / a + 2) * P + 4 * P + 4 / a ^ 2 * P + (8 + 8 * b) * P +
      C₂ * P + 2 * C₃ * P := by rw [hC₁]; ring
  rw [hC]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The mean number of isolated trees of order `k` changes by a factor `1 + O(jk/n)` when `j` points
and `j - 1` edges are removed. -/
theorem abs_mean_treeCount_shift_le {a b C₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hC₁ : C₁ = 4 + 2 / a + 4 + 4 / a ^ 2 + (8 + 8 * b) + (2 + 11 * b + 128 * b ^ 2) +
      2 * (2 + 11 * (2 * b) + 128 * (2 * b) ^ 2)) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (haN : a * n ≤ N) (hNb : (N : ℝ) ≤ b * n) (h1 : 2 * (j : ℝ) ≤ n) (h2 : 4 * (k : ℝ) ≤ n)
    (h3 : 2 * (j : ℝ) ≤ a * n) (h4 : 4 * (k : ℝ) ≤ a * n) (h5 : 128 * b ≤ n)
    (hjk : (j : ℝ) * k ≤ n) :
    |mean (n - j) (N - (j - 1)) (fun G => (treeCount k G : ℝ)) -
      mean n N (fun G => (treeCount k G : ℝ))| ≤
        C₁ * Real.exp C₁ * (j * k / n) * mean n N (fun G => (treeCount k G : ℝ)) := by
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by linarith
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) haN
  have hjn : j ≤ n := by
    have : (j : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hjN : j - 1 ≤ N := by
    have : (j : ℝ) ≤ N := by linarith
    have : j ≤ N := by exact_mod_cast this
    omega
  have hn' : ((n - j : ℕ) : ℝ) = n - j := Nat.cast_sub hjn
  have hN' : ((N - (j - 1) : ℕ) : ℝ) = N - (j - 1) := by
    rw [Nat.cast_sub hjN, Nat.cast_sub hj, Nat.cast_one]
  have he : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  -- the two mean values as exponentials
  have hn2 : (n : ℝ) / 2 ≤ (n - j : ℕ) := by rw [hn']; linarith
  have hN2 : a * n / 2 ≤ (N - (j - 1) : ℕ) := by rw [hN']; linarith
  have hNN : ((N - (j - 1) : ℕ) : ℝ) ≤ N := by rw [hN']; linarith
  have hnn : ((n - j : ℕ) : ℝ) ≤ n := by rw [hn']; linarith
  obtain ⟨θ, hθ, e1⟩ := mean_treeCount_eq_exponent (n := n) (N := N) hk
    (by have : 2 * (k : ℝ) ≤ n := by linarith
        exact_mod_cast this)
    (by have : ((k - 1 : ℕ) : ℝ) ≤ N := by rw [he]; linarith
        exact_mod_cast this)
    (by have : 32 * (N : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        exact_mod_cast this)
  obtain ⟨θ', hθ', e2⟩ := mean_treeCount_eq_exponent (n := n - j) (N := N - (j - 1)) hk
    (by have : 2 * (k : ℝ) ≤ (n - j : ℕ) := by linarith
        exact_mod_cast this)
    (by have : ((k - 1 : ℕ) : ℝ) ≤ (N - (j - 1) : ℕ) := by rw [he]; linarith
        exact_mod_cast this)
    (by have : 32 * ((N - (j - 1) : ℕ) : ℝ) ≤ ((n - j : ℕ) : ℝ) ^ 2 := by nlinarith
        exact_mod_cast this)
  have hθ := hθ.trans (treeExponent_error_le hk (by exact_mod_cast hn0) hb.le hNb)
  have hθ' := hθ'.trans (treeExponent_error_le hk (by
    have : (0 : ℝ) < (n - j : ℕ) := by linarith
    exact_mod_cast this) (b := 2 * b) (by positivity) (by nlinarith))
  have hn0' : (0 : ℝ) < (n - j : ℕ) := by linarith
  have hN0' : (0 : ℝ) < (N - (j - 1) : ℕ) := lt_of_lt_of_le (by positivity) hN2
  have hY := abs_exponent_shift_le ha hb (by positivity) (by positivity) hC₁ hj0 hk hn' hN' hn0 hN0
    haN hNb hn2 hN2 h2 h4 hθ hθ'
  set n₁ : ℝ := ((n - j : ℕ) : ℝ)
  set N₁ : ℝ := ((N - (j - 1) : ℕ) : ℝ)
  set E : ℝ := logFalling n k + logFalling N (k - 1) +
    2 * (N - (k - 1 : ℕ)) * Real.log (1 - k / n) + θ
  set E' : ℝ := logFalling n₁ k + logFalling N₁ (k - 1) +
    2 * (N₁ - (k - 1 : ℕ)) * Real.log (1 - k / n₁) + θ'
  set Y : ℝ := (Real.log n₁ - Real.log n) + (k - 1 : ℕ) * ((Real.log N₁ - Real.log N) -
        (Real.log n₁ - Real.log n)) + (E' - E)
  have h6 : n₁ * (2 * N₁ / n₁) ^ (k - 1) = n * (2 * N / n) ^ (k - 1) *
      Real.exp ((Real.log n₁ - Real.log n) + (k - 1 : ℕ) * ((Real.log N₁ - Real.log N) -
        (Real.log n₁ - Real.log n))) := by
    simp only [Real.exp_add, Real.exp_natCast_mul, Real.exp_sub, Real.exp_log hn0',
      Real.exp_log hn0, Real.exp_log hN0', Real.exp_log hN0]
    rw [mul_mul_mul_comm, ← mul_pow]
    congr 2 <;> field_simp
  have h7 : mean (n - j) (N - (j - 1)) (fun G => (treeCount k G : ℝ)) =
      mean n N (fun G => (treeCount k G : ℝ)) * Real.exp Y := by
    have h8 : Real.exp E' = Real.exp E * Real.exp (E' - E) := by rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2, h6, h8, Real.exp_add _ (E' - E)]
    ring
  have h8 : 0 ≤ mean n N (fun G => (treeCount k G : ℝ)) :=
    mean_nonneg fun _ _ => Nat.cast_nonneg _
  have h9 := abs_exp_sub_one_le_mul_exp Y
  have hP1 : (j : ℝ) * k / n ≤ 1 := (div_le_one hn0).2 hjk
  have h10 : Real.exp |Y| ≤ Real.exp C₁ := by
    rw [Real.exp_le_exp]
    refine hY.trans ?_
    calc C₁ * (j * k / n) ≤ C₁ * 1 := by gcongr
      _ = C₁ := mul_one _
  rw [h7, show mean n N (fun G => (treeCount k G : ℝ)) * Real.exp Y -
    mean n N (fun G => (treeCount k G : ℝ)) =
    (Real.exp Y - 1) * mean n N (fun G => (treeCount k G : ℝ)) by ring, abs_mul, abs_of_nonneg h8]
  gcongr
  calc |Real.exp Y - 1| ≤ |Y| * Real.exp |Y| := h9
    _ ≤ C₁ * (j * k / n) * Real.exp C₁ := by gcongr
    _ = _ := by ring

end Erdos1960
