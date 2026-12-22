module

public import Erdos1960.Section7.Tuples

/-! # Section 7: the isolated trees for `N = n/2 + O(n^{2/3})`

The covariances of the numbers of isolated trees of two orders, and the mean value and the variance
of the number of isolated trees of order at least `n^{2/3} / ω`. For orders `j` and `k` of the
order of magnitude `n^{2/3}` the product `jk` is larger than `n`, and the presence of one tree
changes the probability of the other one by a factor that does not tend to `1`. The covariance is
estimated from an upper bound of the quotient of the mean values, by the expansion `tupleMean_eq`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset Asymptotics

variable {n N : ℕ}

/-- The coefficients of the exponent of `tupleMean_eq` near `c = 1/2`, for `ε = 2c - 1`. -/
theorem abs_coeff_le {c : ℝ} (hc : |2 * c - 1| ≤ 1 / 18) :
    |alpha c - (2 * c - 1) ^ 2 / 2| ≤ 2 * |2 * c - 1| ^ 3 ∧
      |3 / 2 - 1 / (2 * c) - c| ≤ 2 * |2 * c - 1| ∧
        |5 / 6 - 1 / (6 * c ^ 2) - 2 * c / 3 + 1 / 6| ≤ 3 * |2 * c - 1| := by
  obtain ⟨e, he⟩ : ∃ e, e = 2 * c - 1 := ⟨_, rfl⟩
  have hce : c = (1 + e) / 2 := by rw [he]; ring
  rw [← he] at hc ⊢
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  have h0 : 0 < 1 + e := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h := Real.abs_log_sub_add_sum_range_le (x := -e) (by rw [abs_neg]; linarith) 2
    norm_num [sum_range_succ] at h
    rw [alpha, hce, show 2 * ((1 + e) / 2) = 1 + e by ring]
    have h3 : |e| ^ 3 / (1 - |e|) ≤ 2 * |e| ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg (abs_nonneg e) 3]
    refine le_trans (le_of_eq ?_) (h.trans h3)
    rw [← abs_neg]
    congr 1
    ring
  · have : 3 / 2 - 1 / (2 * c) - c = e * ((1 - e) / (2 * (1 + e))) := by
      rw [hce]; field_simp; ring
    rw [this, abs_mul, mul_comm]
    gcongr
    rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
    linarith
  · have : 5 / 6 - 1 / (6 * c ^ 2) - 2 * c / 3 + 1 / 6 =
        e * ((3 - e ^ 2) / (3 * (1 + e) ^ 2)) := by
      rw [hce]; field_simp; ring
    rw [this, abs_mul, mul_comm]
    gcongr
    rw [abs_of_nonneg (div_nonneg (by nlinarith) (by positivity)), div_le_iff₀ (by positivity)]
    nlinarith

/-- For large `n`, a number of edges `N` with `|N - n/2| ≤ K n^{2/3}` is near `n/2`. -/
theorem eventually_window (K : ℝ) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℕ, ∀ n N : ℕ, n₀ ≤ n →
    |(N : ℝ) - n / 2| ≤ K * (n : ℝ) ^ (2 / 3 : ℝ) →
      1 ≤ n ∧ |2 * (N / n : ℝ) - 1| ≤ 2 * K * (n : ℝ) ^ (-(1 / 3) : ℝ) ∧
        2 * K * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ η ∧ N ≤ n.choose 2 ∧ 32 * N ≤ n ^ 2 := by
  have h1 : Tendsto (fun n : ℕ => 2 * K * (n : ℝ) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop).const_mul (2 * K)
    rwa [mul_zero] at this
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (h1.eventually (ge_mem_nhds (lt_min hη one_pos)))
  refine ⟨max n₁ 32, fun n N hn hN => ?_⟩
  have hn32 : 32 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (32 : ℝ) ≤ n := by exact_mod_cast hn32
  have hle := hn₁ n ((le_max_left _ _).trans hn)
  have h2 : |2 * (N / n : ℝ) - 1| ≤ 2 * K * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    have e1 : 2 * (N / n : ℝ) - 1 = 2 / n * (N - n / 2) := by field_simp
    have e2 : (n : ℝ) ^ (-(1 / 3) : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) / n := by
      rw [show (-(1 / 3) : ℝ) = 2 / 3 - 1 by norm_num, Real.rpow_sub (by linarith),
        Real.rpow_one]
    rw [e1, abs_mul, abs_of_nonneg (by positivity), e2]
    calc 2 / (n : ℝ) * |(N : ℝ) - n / 2| ≤ 2 / n * (K * (n : ℝ) ^ (2 / 3 : ℝ)) := by gcongr
      _ = _ := by ring
  have h3 : (N : ℝ) ≤ n := by
    have := (abs_le.1 (h2.trans (hle.trans (min_le_right _ _)))).2
    have h4 : (N : ℝ) / n ≤ 1 := by linarith
    rwa [div_le_one (by linarith)] at h4
  have h4 : N ≤ n := by exact_mod_cast h3
  refine ⟨by omega, h2, hle.trans (min_le_left _ _), h4.trans ?_, by nlinarith⟩
  have h5 : (n : ℝ) ≤ n.choose 2 := by rw [Nat.cast_choose_two]; nlinarith
  exact_mod_cast h5

/-- `(1 + T³) e^{KT² - ϱT³}` is bounded. -/
theorem exists_mul_exp_cube_le (K : ℝ) {ϱ : ℝ} (hϱ : 0 < ϱ) : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 ≤ T →
    (1 + T ^ 3) * Real.exp (K * T ^ 2 - ϱ * T ^ 3) ≤ C := by
  refine ⟨(1 + 2 / ϱ) * Real.exp (|K| * (2 * |K| / ϱ) ^ 2), by positivity, fun T hT => ?_⟩
  have h1 : 1 + T ^ 3 ≤ (1 + 2 / ϱ) * Real.exp (ϱ / 2 * T ^ 3) := by
    have h2 := Real.add_one_le_exp (ϱ / 2 * T ^ 3)
    have h3 : 0 ≤ ϱ / 2 * T ^ 3 := by positivity
    have h4 : T ^ 3 = 2 / ϱ * (ϱ / 2 * T ^ 3) := by field_simp
    have h5 : 0 < 2 / ϱ := by positivity
    calc 1 + T ^ 3 = 1 + 2 / ϱ * (ϱ / 2 * T ^ 3) := by rw [← h4]
      _ ≤ (1 + 2 / ϱ) * (ϱ / 2 * T ^ 3 + 1) := by nlinarith
      _ ≤ _ := by gcongr
  have h2 : K * T ^ 2 - ϱ / 2 * T ^ 3 ≤ |K| * (2 * |K| / ϱ) ^ 2 := by
    have h3 : K * T ^ 2 ≤ |K| * T ^ 2 := by gcongr; exact le_abs_self K
    rcases le_total T (2 * |K| / ϱ) with h | h
    · have : |K| * T ^ 2 ≤ |K| * (2 * |K| / ϱ) ^ 2 := by gcongr
      have : 0 ≤ ϱ / 2 * T ^ 3 := by positivity
      linarith
    · have h4 : |K| ≤ ϱ / 2 * T := by
        rw [div_le_iff₀ hϱ] at h; linarith
      have h5 : |K| * T ^ 2 ≤ ϱ / 2 * T * T ^ 2 := by gcongr
      have : 0 ≤ |K| * (2 * |K| / ϱ) ^ 2 := by positivity
      nlinarith
  calc (1 + T ^ 3) * Real.exp (K * T ^ 2 - ϱ * T ^ 3)
      ≤ (1 + 2 / ϱ) * Real.exp (ϱ / 2 * T ^ 3) * Real.exp (K * T ^ 2 - ϱ * T ^ 3) := by gcongr
    _ = (1 + 2 / ϱ) * Real.exp (K * T ^ 2 - ϱ / 2 * T ^ 3) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by gcongr

/-- The exponent for two trees together, against the exponents for each of them. -/
private theorem exponent_add_le {K C₁ C₂ n j k al A B t t₁ t₂ : ℝ} (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hn0 : 0 < n) (hj0 : 0 < j) (hk0 : 0 < k)
    (hA : A ≤ 4 * K * n ^ (-(1 / 3) : ℝ)) (hB : B ≤ 0)
    (ht : |t| ≤ C₂ * ((j + k) / n + (j + k) ^ 4 / n ^ 3))
    (ht₁ : |t₁| ≤ C₁ * (j / n + j ^ 4 / n ^ 3)) (ht₂ : |t₂| ≤ C₁ * (k / n + k ^ 4 / n ^ 3)) :
    -(al * (j + k)) + A * ((j + k) ^ 2 / n) + B * ((j + k) ^ 3 / n ^ 2) + t ≤
      -(al * j) + A * (j ^ 2 / n) + B * (j ^ 3 / n ^ 2) + t₁ +
        (-(al * k) + A * (k ^ 2 / n) + B * (k ^ 3 / n ^ 2) + t₂) +
        (8 * K + C₂ + 2 * C₁ + 1) *
          (j * k / n ^ (4 / 3 : ℝ) + ((j + k) / n + (j + k) ^ 4 / n ^ 3)) := by
  have hz1 : 0 ≤ j * k / n ^ (4 / 3 : ℝ) := by positivity
  -- the quadratic term
  have hA' : A * (2 * (j * k) / n) ≤ 8 * K * (j * k / n ^ (4 / 3 : ℝ)) := by
    have h3 : n ^ (4 / 3 : ℝ) = n / n ^ (-(1 / 3) : ℝ) := by
      rw [show (4 / 3 : ℝ) = 1 - -(1 / 3) by norm_num, Real.rpow_sub hn0, Real.rpow_one]
    rw [h3]
    calc A * (2 * (j * k) / n) ≤ 4 * K * n ^ (-(1 / 3) : ℝ) * (2 * (j * k) / n) := by gcongr
      _ = _ := by field_simp; ring
  -- the cubic term is negative
  have hB' : B * (3 * (j * k * (j + k)) / n ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hB (by positivity)
  -- the errors
  have h6 : j / n + j ^ 4 / n ^ 3 ≤ (j + k) / n + (j + k) ^ 4 / n ^ 3 := by gcongr <;> linarith
  have h7 : k / n + k ^ 4 / n ^ 3 ≤ (j + k) / n + (j + k) ^ 4 / n ^ 3 := by gcongr <;> linarith
  have hz2 : 0 ≤ (j + k) / n + (j + k) ^ 4 / n ^ 3 := by positivity
  have key : -(al * (j + k)) + A * ((j + k) ^ 2 / n) + B * ((j + k) ^ 3 / n ^ 2) + t =
      -(al * j) + A * (j ^ 2 / n) + B * (j ^ 3 / n ^ 2) + t₁ +
        (-(al * k) + A * (k ^ 2 / n) + B * (k ^ 3 / n ^ 2) + t₂) +
        (A * (2 * (j * k) / n) + B * (3 * (j * k * (j + k)) / n ^ 2) + (t - t₁ - t₂)) := by
    ring
  rw [key]
  refine add_le_add le_rfl ?_
  generalize j * k / n ^ (4 / 3 : ℝ) = z1 at *
  generalize (j + k) / n + (j + k) ^ 4 / n ^ 3 = z2 at *
  have e1 := (le_abs_self t).trans ht
  have e2 := (neg_abs_le t₁).trans' (neg_le_neg (ht₁.trans (mul_le_mul_of_nonneg_left h6 hC₁)))
  have e3 := (neg_abs_le t₂).trans' (neg_le_neg (ht₂.trans (mul_le_mul_of_nonneg_left h7 hC₁)))
  nlinarith [mul_nonneg hK hz2, mul_nonneg hC₂ hz1, mul_nonneg hC₁ hz1]

/-- The quotient of `tupleMean` for two trees and of the product of the mean values, for
`N = n/2 + O(n^{2/3})` and for orders that are small against `n`. -/
theorem pairMean_le_mul_exp {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ,
    ∀ n N j k : ℕ, n₀ ≤ n → 1 ≤ j → 1 ≤ k → |(N : ℝ) - n / 2| ≤ K * (n : ℝ) ^ (2 / 3 : ℝ) →
      8 * ((j : ℝ) + k) ≤ n → pairMean n N j k ≤ mean n N (fun G => (treeCount j G : ℝ)) *
        mean n N (fun G => (treeCount k G : ℝ)) *
          Real.exp (C * ((j : ℝ) * k / (n : ℝ) ^ (4 / 3 : ℝ) +
            ((j + k) / n + (j + k) ^ 4 / (n : ℝ) ^ 3))) := by
  obtain ⟨C₁, hC₁, h₁⟩ := tupleMean_eq (a := 1 / 4) (by norm_num) (by norm_num) 1 1 le_rfl
  obtain ⟨C₂, hC₂, h₂⟩ := tupleMean_eq (a := 1 / 4) (by norm_num) (by norm_num) 1 2 (by norm_num)
  obtain ⟨n₀, hn₀⟩ := eventually_window K (η := 1 / 18) (by norm_num)
  refine ⟨8 * K + C₂ + 2 * C₁ + 1, by positivity, n₀, fun n N j k hn hj hk hN hjk => ?_⟩
  obtain ⟨hn1, hc1, hc2, hNc, h32⟩ := hn₀ n N hn hN
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc := abs_le.1 (hc1.trans hc2)
  have haN : 1 / 4 * (n : ℝ) ≤ N := by
    have : 1 / 4 ≤ (N / n : ℝ) := by linarith
    rwa [le_div_iff₀ hn0] at this
  have hNb : (N : ℝ) ≤ 1 * n := by
    have : (N / n : ℝ) ≤ 1 := by linarith
    rwa [div_le_iff₀ hn0] at this
  obtain ⟨t, ht, e⟩ := h₂ n N ![j, k] (by intro i; fin_cases i <;> simpa) haN hNb h32
    (by simp [Fin.sum_univ_two]; linarith)
  obtain ⟨t₁, ht₁, e₁⟩ := h₁ n N (fun _ => j) (fun _ => hj) haN hNb h32 (by simp; linarith)
  obtain ⟨t₂, ht₂, e₂⟩ := h₁ n N (fun _ => k) (fun _ => hk) haN hNb h32 (by simp; linarith)
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    univ_unique, Fin.default_eq_zero, sum_singleton, prod_singleton] at ht e ht₁ e₁ ht₂ e₂
  rw [pairMean_eq_tupleMean hj hk hNc, mean_treeCount_eq_tupleMean hj,
    mean_treeCount_eq_tupleMean hk, e, e₁, e₂]
  obtain ⟨-, hA, hB⟩ := abs_coeff_le (hc1.trans hc2)
  set A : ℝ := 3 / 2 - 1 / (2 * (N / n)) - N / n
  set B : ℝ := 5 / 6 - 1 / (6 * (N / n : ℝ) ^ 2) - 2 * (N / n) / 3
  have hP : 0 ≤ (n : ℝ) / (2 * (N / n)) := by positivity
  have hw1 := treeWeight_nonneg j
  have hw2 := treeWeight_nonneg k
  have hA' : A ≤ 4 * K * (n : ℝ) ^ (-(1 / 3) : ℝ) := by linarith [le_abs_self A]
  have hB' : B ≤ 0 := by linarith [(abs_le.1 hB).2]
  have hY := exponent_add_le (al := alpha (N / n)) hK hC₁ hC₂ hn0 hj0 hk0 hA' hB' ht ht₁ ht₂
  rw [show ∀ x y z P w1 w2 : ℝ, P * w1 * Real.exp x * (P * w2 * Real.exp y) * Real.exp z =
    P * w1 * (P * w2) * Real.exp (x + y + z) from fun x y z P w1 w2 => by
      rw [Real.exp_add, Real.exp_add]; ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hY) (by positivity)

/-- For orders that are small against `n` the exponential decrease of the mean values outweighs the
growth of the quotient. -/
private theorem excess_le {C₁ ϱ δ C₄ j k n : ℝ} (hC₁ : 0 < C₁) (hϱ : 0 < ϱ)
    (hδ2 : C₁ * δ ≤ ϱ / 8) (hn0 : 0 < n) (hj0 : 0 < j) (hk0 : 0 < k) (hjk : j + k ≤ δ * n)
    (h₄ : ∀ T : ℝ, 0 ≤ T → (1 + T ^ 3) * Real.exp (C₁ * T ^ 2 - ϱ / 8 * T ^ 3) ≤ C₄) :
    C₁ * (j * k / n ^ (4 / 3 : ℝ) + ((j + k) / n + (j + k) ^ 4 / n ^ 3)) *
      Real.exp (C₁ * (j * k / n ^ (4 / 3 : ℝ) + ((j + k) / n + (j + k) ^ 4 / n ^ 3)) -
        ϱ * (j ^ 3 / n ^ 2 + k ^ 3 / n ^ 2)) ≤
      C₁ * (Real.exp (C₁ * δ) * C₄) * (j * k / n ^ (4 / 3 : ℝ) + (j + k) / n) := by
  obtain ⟨T, hT⟩ : ∃ T, T = (j + k) / n ^ (2 / 3 : ℝ) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hn23 : (n ^ (2 / 3 : ℝ)) ^ 3 = n ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hn43 : n ^ (4 / 3 : ℝ) = (n ^ (2 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hT3 : T ^ 3 = (j + k) ^ 3 / n ^ 2 := by rw [hT, div_pow, hn23]
  have hv : (j + k) / n ≤ δ := by rwa [div_le_iff₀ hn0]
  have b1 : (j + k) ^ 4 / n ^ 3 = (j + k) / n * T ^ 3 := by rw [hT3]; field_simp
  have b2 : j * k / n ^ (4 / 3 : ℝ) ≤ T ^ 2 := by
    rw [hn43, hT, div_pow]
    gcongr
    nlinarith
  have hcube : T ^ 3 / 4 ≤ j ^ 3 / n ^ 2 + k ^ 3 / n ^ 2 := by
    rw [hT3, ← add_div, div_right_comm]
    gcongr
    nlinarith [mul_nonneg (add_pos hj0 hk0).le (sq_nonneg (j - k))]
  have hz1 : 0 ≤ j * k / n ^ (4 / 3 : ℝ) := by positivity
  have hz2 : 0 ≤ (j + k) / n := by positivity
  rw [b1]
  generalize j * k / n ^ (4 / 3 : ℝ) = z1 at *
  generalize (j + k) / n = z2 at *
  generalize j ^ 3 / n ^ 2 + k ^ 3 / n ^ 2 = q at *
  have hT30 : 0 ≤ T ^ 3 := by positivity
  have c1 : z1 + (z2 + z2 * T ^ 3) ≤ (z1 + z2) * (1 + T ^ 3) := by
    nlinarith [mul_nonneg hz1 hT30]
  have c2 : C₁ * (z1 + (z2 + z2 * T ^ 3)) - ϱ * q ≤
      C₁ * δ + (C₁ * T ^ 2 - ϱ / 8 * T ^ 3) := by
    have d1 : C₁ * z1 ≤ C₁ * T ^ 2 := by gcongr
    have d2 : C₁ * z2 ≤ C₁ * δ := by gcongr
    have d3 : C₁ * z2 * T ^ 3 ≤ ϱ / 8 * T ^ 3 := by gcongr; exact d2.trans hδ2
    have d4 : ϱ * (T ^ 3 / 4) ≤ ϱ * q := by gcongr
    linarith
  calc C₁ * (z1 + (z2 + z2 * T ^ 3)) * Real.exp (C₁ * (z1 + (z2 + z2 * T ^ 3)) - ϱ * q)
      ≤ C₁ * ((z1 + z2) * (1 + T ^ 3)) *
          Real.exp (C₁ * δ + (C₁ * T ^ 2 - ϱ / 8 * T ^ 3)) := by gcongr
    _ = C₁ * Real.exp (C₁ * δ) * (z1 + z2) * ((1 + T ^ 3) *
          Real.exp (C₁ * T ^ 2 - ϱ / 8 * T ^ 3)) := by rw [Real.exp_add]; ring
    _ ≤ C₁ * Real.exp (C₁ * δ) * (z1 + z2) * C₄ := by gcongr; exact h₄ T hT0
    _ = _ := by ring

/-- The covariance of the numbers of isolated trees of the orders `j` and `k`, for
`N = n/2 + O(n^{2/3})`. -/
theorem pairMean_sub_le_critical {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ,
    ∀ n N j k : ℕ, n₀ ≤ n → 1 ≤ j → 1 ≤ k → |(N : ℝ) - n / 2| ≤ K * (n : ℝ) ^ (2 / 3 : ℝ) →
      pairMean n N j k - mean n N (fun G => (treeCount j G : ℝ)) *
        mean n N (fun G => (treeCount k G : ℝ)) ≤
          C * ((n / (j : ℝ) ^ (5 / 2 : ℝ)) * (n / (k : ℝ) ^ (5 / 2 : ℝ))) *
            ((j : ℝ) * k / (n : ℝ) ^ (4 / 3 : ℝ) + (j + k) / n) := by
  obtain ⟨C₁, hC₁, n₁, h₁⟩ := pairMean_le_mul_exp hK
  obtain ⟨C₂, ϱ, hC₂, hϱ, h₂⟩ := mean_treeCount_le_critical K
  obtain ⟨C₃, hC₃, h₃⟩ := tupleMean_le
  obtain ⟨n₂, hn₂⟩ := eventually_window K (η := 1) one_pos
  -- the orders `j` and `k` with `j + k ≤ δ n`, and the others
  set δ : ℝ := min (1 / 8) (ϱ / (8 * C₁)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ2 : C₁ * δ ≤ ϱ / 8 := by
    calc C₁ * δ ≤ C₁ * (ϱ / (8 * C₁)) := by gcongr; exact min_le_right _ _
      _ = ϱ / 8 := by field_simp
  obtain ⟨C₄, hC₄, h₄⟩ := exists_mul_exp_cube_le C₁ (ϱ := ϱ / 8) (by positivity)
  refine ⟨C₂ ^ 2 * C₁ * (Real.exp (C₁ * δ) * C₄) + C₃ ^ 2 / δ, by positivity, max n₁ n₂,
    fun n N j k hn hj hk hN => ?_⟩
  obtain ⟨hn1, -, -, hNc, -⟩ := hn₂ n N ((le_max_right _ _).trans hn) hN
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set P : ℝ := (n / (j : ℝ) ^ (5 / 2 : ℝ)) * (n / (k : ℝ) ^ (5 / 2 : ℝ)) with hP
  have hP0 : 0 < P := by positivity
  set Z : ℝ := (j : ℝ) * k / (n : ℝ) ^ (4 / 3 : ℝ) + (j + k) / n with hZ
  have hZ0 : 0 < Z := by positivity
  have hMj : 0 ≤ mean n N fun G => (treeCount j G : ℝ) := mean_nonneg fun _ _ => Nat.cast_nonneg _
  have hMk : 0 ≤ mean n N fun G => (treeCount k G : ℝ) := mean_nonneg fun _ _ => Nat.cast_nonneg _
  rcases le_or_gt ((j : ℝ) + k) (δ * n) with hjk | hjk
  · -- both orders are small against `n`
    have hNc' : (N : ℝ) ≤ n / 2 + K * (n : ℝ) ^ (2 / 3 : ℝ) := by linarith [(abs_le.1 hN).2]
    have a1 := h₁ n N j k ((le_max_left _ _).trans hn) hj hk hN (by nlinarith)
    have a2 := h₂ n N j hj hNc hNc'
    have a3 := h₂ n N k hk hNc hNc'
    have hex := excess_le hC₁ hϱ hδ2 hn0 hj0 hk0 hjk h₄
    set Y : ℝ := C₁ * ((j : ℝ) * k / (n : ℝ) ^ (4 / 3 : ℝ) +
        ((j + k) / n + (j + k) ^ 4 / (n : ℝ) ^ 3)) with hYdef
    have hY0 : 0 ≤ Y := by positivity
    have hexp : Real.exp Y - 1 ≤ Y * Real.exp Y := by
      have := Real.add_one_le_exp (-Y)
      have h5 : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos Y]
    calc pairMean n N j k - mean n N (fun G => (treeCount j G : ℝ)) *
          mean n N (fun G => (treeCount k G : ℝ))
        ≤ mean n N (fun G => (treeCount j G : ℝ)) * mean n N (fun G => (treeCount k G : ℝ)) *
            (Real.exp Y - 1) := by linarith
      _ ≤ (C₂ * (n / (j : ℝ) ^ (5 / 2 : ℝ)) * Real.exp (-(ϱ * (j : ℝ) ^ 3 / (n : ℝ) ^ 2))) *
          (C₂ * (n / (k : ℝ) ^ (5 / 2 : ℝ)) * Real.exp (-(ϱ * (k : ℝ) ^ 3 / (n : ℝ) ^ 2))) *
            (Y * Real.exp Y) := by
          have : 0 ≤ Real.exp Y - 1 := by linarith [Real.one_le_exp hY0]
          gcongr
      _ = C₂ ^ 2 * P * (Y * Real.exp (Y - ϱ * ((j : ℝ) ^ 3 / (n : ℝ) ^ 2 +
            (k : ℝ) ^ 3 / (n : ℝ) ^ 2))) := by
          rw [show Y - ϱ * ((j : ℝ) ^ 3 / (n : ℝ) ^ 2 + (k : ℝ) ^ 3 / (n : ℝ) ^ 2) =
            -(ϱ * (j : ℝ) ^ 3 / (n : ℝ) ^ 2) + -(ϱ * (k : ℝ) ^ 3 / (n : ℝ) ^ 2) + Y by ring,
            Real.exp_add, Real.exp_add, hP]
          ring
      _ ≤ C₂ ^ 2 * P * (C₁ * (Real.exp (C₁ * δ) * C₄) * Z) := by gcongr
      _ = C₂ ^ 2 * C₁ * (Real.exp (C₁ * δ) * C₄) * P * Z := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · -- together they have more than `δ n` points
    have a1 := h₃ 2 n N ![j, k] (by intro i; fin_cases i <;> simpa) hNc
    rw [← pairMean_eq_tupleMean hj hk hNc] at a1
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at a1
    have hZ1 : 1 ≤ Z / δ := by
      rw [one_le_div hδ0, hZ]
      have : δ ≤ (j + k) / n := by rw [le_div_iff₀ hn0]; exact hjk.le
      have : 0 ≤ (j : ℝ) * k / (n : ℝ) ^ (4 / 3 : ℝ) := by positivity
      linarith
    calc pairMean n N j k - mean n N (fun G => (treeCount j G : ℝ)) *
          mean n N (fun G => (treeCount k G : ℝ)) ≤ pairMean n N j k := by
          linarith [mul_nonneg hMj hMk]
      _ ≤ C₃ ^ 2 * P * 1 := by rw [hP]; linarith
      _ ≤ C₃ ^ 2 * P * (Z / δ) := by gcongr
      _ = C₃ ^ 2 / δ * P * Z := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

/-- The mean number of isolated trees of order at least `h` is `O(n / h^{3/2})`, uniformly in all
the parameters. -/
theorem mean_treeCountFrom_le : ∃ C : ℝ, 0 < C ∧ ∀ n N h : ℕ, 1 ≤ h → N ≤ n.choose 2 →
    mean n N (fun G => (treeCountFrom h G : ℝ)) ≤ C * (n / (h : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC, h1⟩ := mean_treeCount_le
  refine ⟨C * (5 / 3), by positivity, fun n N h hh hN => ?_⟩
  have e1 : mean n N (fun G => (treeCountFrom h G : ℝ)) =
      ∑ k ∈ Icc (max h 1) n, mean n N fun G => (treeCount k G : ℝ) := by
    rw [← mean_sum]
    exact mean_congr fun G _ => by rw [treeCountFrom_eq]; push_cast; rfl
  have h2 := sum_rpow_neg_le (p := 3 / 2) (by norm_num) hh (Icc (max h 1) n)
    fun k hk => (le_max_left _ _).trans (mem_Icc.1 hk).1
  calc mean n N (fun G => (treeCountFrom h G : ℝ))
      ≤ ∑ k ∈ Icc (max h 1) n, C * n * (1 / (k : ℝ) ^ (3 / 2 + 1 : ℝ)) := by
        rw [e1]
        refine sum_le_sum fun k hk => (h1 n N k ((le_max_right _ _).trans (mem_Icc.1 hk).1)
          hN).trans (le_of_eq ?_)
        rw [show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num]
        ring
    _ = C * n * ∑ k ∈ Icc (max h 1) n, 1 / (k : ℝ) ^ (3 / 2 + 1 : ℝ) := by rw [mul_sum]
    _ ≤ C * n * ((1 + 1 / (3 / 2)) * (1 / (h : ℝ) ^ (3 / 2 : ℝ))) := by gcongr
    _ = _ := by ring

/-- The variance of the number of isolated trees of order at least `h`, for
`N = n/2 + O(n^{2/3})`. -/
theorem variance_treeCountFrom_le {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ,
    ∀ n N h : ℕ, n₀ ≤ n → 1 ≤ h → |(N : ℝ) - n / 2| ≤ K * (n : ℝ) ^ (2 / 3 : ℝ) →
      variance n N (fun G => (treeCountFrom h G : ℝ)) ≤
        C * (n / (h : ℝ) ^ (3 / 2 : ℝ) + (n : ℝ) ^ (2 / 3 : ℝ) / h + n / (h : ℝ) ^ 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := mean_treeCountFrom_le
  obtain ⟨C₂, hC₂, n₁, h₂⟩ := pairMean_sub_le_critical hK
  obtain ⟨n₂, hn₂⟩ := eventually_window K (η := 1) one_pos
  refine ⟨C₁ + 10 * C₂, by positivity, max n₁ n₂, fun n N h hn hh hN => ?_⟩
  obtain ⟨hn1, -, -, hNc, -⟩ := hn₂ n N ((le_max_right _ _).trans hn) hN
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  set s := Icc (max h 1) n with hs
  have hs1 : ∀ k ∈ s, 1 ≤ k := fun k hk => (le_max_right _ _).trans (mem_Icc.1 hk).1
  have hsh : ∀ k ∈ s, h ≤ k := fun k hk => (le_max_left _ _).trans (mem_Icc.1 hk).1
  have e1 : ∀ G : SimpleGraph (Fin n), (treeCountFrom h G : ℝ) =
      ∑ k ∈ s, (1 : ℝ) * treeCount k G := fun G => by
    rw [treeCountFrom_eq]; push_cast; simp [hs]
  have e2 : variance n N (fun G => (treeCountFrom h G : ℝ)) =
      mean n N (fun G => (treeCountFrom h G : ℝ)) + ∑ j ∈ s, ∑ k ∈ s, (pairMean n N j k -
        mean n N (fun G => (treeCount j G : ℝ)) * mean n N fun G => (treeCount k G : ℝ)) := by
    simp_rw [e1]
    rw [variance_sum_treeCount hNc s fun _ => 1, mean_sum]
    simp
  -- the sums over the orders of the two trees
  have a1 := sum_rpow_neg_le (p := 1 / 2) (by norm_num) hh s hsh
  have a2 := sum_rpow_neg_le (p := 3 / 2) (by norm_num) hh s hsh
  set S₁ := ∑ k ∈ s, 1 / (k : ℝ) ^ (1 / 2 + 1 : ℝ) with hS₁
  set S₂ := ∑ k ∈ s, 1 / (k : ℝ) ^ (3 / 2 + 1 : ℝ) with hS₂
  have hS₁0 : 0 ≤ S₁ := sum_nonneg fun k _ => by positivity
  have hS₂0 : 0 ≤ S₂ := sum_nonneg fun k _ => by positivity
  have e3 : ∑ j ∈ s, ∑ k ∈ s, C₂ * ((n / (j : ℝ) ^ (5 / 2 : ℝ)) * (n / (k : ℝ) ^ (5 / 2 : ℝ))) *
      ((j : ℝ) * k / (n : ℝ) ^ (4 / 3 : ℝ) + (j + k) / n) =
      C₂ * ((n : ℝ) ^ (2 / 3 : ℝ) * (S₁ * S₁) + n * (S₁ * S₂ + S₂ * S₁)) := by
    rw [hS₁, hS₂, sum_mul_sum, sum_mul_sum, sum_mul_sum, ← sum_add_distrib, mul_sum, mul_sum,
      ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hs1 j hj
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hs1 k hk
    have p1 : ∀ x : ℝ, 0 < x → x ^ (5 / 2 : ℝ) = x * x ^ (3 / 2 : ℝ) := fun x hx => by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]
    have p2 : (n : ℝ) * n = (n : ℝ) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hn0, ← sq, ← Real.rpow_natCast]; norm_num
    have p3 : (n : ℝ) ^ (2 / 3 : ℝ) = n * n / (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [p2]; field_simp
    rw [show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num, show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num,
      p1 _ hj0, p1 _ hk0, p3]
    field_simp
  have hr1 : (h : ℝ) ^ (1 / 2 : ℝ) * (h : ℝ) ^ (1 / 2 : ℝ) = h := by
    rw [← Real.rpow_add hh0]; norm_num
  have hr2 : (h : ℝ) ^ (1 / 2 : ℝ) * (h : ℝ) ^ (3 / 2 : ℝ) = (h : ℝ) ^ 2 := by
    rw [← Real.rpow_add hh0, ← Real.rpow_natCast]; norm_num
  have b1 : S₁ * S₁ ≤ 9 * (1 / h) := by
    calc S₁ * S₁ ≤ ((1 + 1 / (1 / 2)) * (1 / (h : ℝ) ^ (1 / 2 : ℝ))) *
          ((1 + 1 / (1 / 2)) * (1 / (h : ℝ) ^ (1 / 2 : ℝ))) := by gcongr
      _ = 9 * (1 / ((h : ℝ) ^ (1 / 2 : ℝ) * (h : ℝ) ^ (1 / 2 : ℝ))) := by field_simp; norm_num
      _ = _ := by rw [hr1]
  have b2 : S₁ * S₂ ≤ 5 * (1 / (h : ℝ) ^ 2) := by
    calc S₁ * S₂ ≤ ((1 + 1 / (1 / 2)) * (1 / (h : ℝ) ^ (1 / 2 : ℝ))) *
          ((1 + 1 / (3 / 2)) * (1 / (h : ℝ) ^ (3 / 2 : ℝ))) := by gcongr
      _ = 5 * (1 / ((h : ℝ) ^ (1 / 2 : ℝ) * (h : ℝ) ^ (3 / 2 : ℝ))) := by field_simp; norm_num
      _ = _ := by rw [hr2]
  have c1 : ∑ j ∈ s, ∑ k ∈ s, (pairMean n N j k -
      mean n N (fun G => (treeCount j G : ℝ)) * mean n N fun G => (treeCount k G : ℝ)) ≤
      C₂ * ((n : ℝ) ^ (2 / 3 : ℝ) * (S₁ * S₁) + n * (S₁ * S₂ + S₂ * S₁)) := by
    rw [← e3]
    exact sum_le_sum fun j hj => sum_le_sum fun k hk =>
      h₂ n N j k ((le_max_left _ _).trans hn) (hs1 j hj) (hs1 k hk) hN
  rw [e2]
  have d1 : (n : ℝ) ^ (2 / 3 : ℝ) * (S₁ * S₁) ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (9 * (1 / h)) := by gcongr
  have d2 : n * (S₁ * S₂ + S₂ * S₁) ≤ n * (10 * (1 / (h : ℝ) ^ 2)) := by
    gcongr; linarith [mul_comm S₁ S₂]
  have d3 := h₁ n N h hh hNc
  have x1 : 0 ≤ (n : ℝ) / (h : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have x2 : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) / h := by positivity
  have x3 : 0 ≤ (n : ℝ) / (h : ℝ) ^ 2 := by positivity
  calc _ ≤ C₁ * (n / (h : ℝ) ^ (3 / 2 : ℝ)) + C₂ * ((n : ℝ) ^ (2 / 3 : ℝ) * (9 * (1 / h)) +
        n * (10 * (1 / (h : ℝ) ^ 2))) :=
        add_le_add d3 (c1.trans (by gcongr))
    _ = C₁ * (n / (h : ℝ) ^ (3 / 2 : ℝ)) + 9 * C₂ * ((n : ℝ) ^ (2 / 3 : ℝ) / h) +
        10 * C₂ * (n / (h : ℝ) ^ 2) := by ring
    _ ≤ _ := by nlinarith [mul_nonneg hC₁.le x2, mul_nonneg hC₁.le x3, mul_nonneg hC₂.le x1,
        mul_nonneg hC₂.le x2]

/-- The exponent of `tupleMean_eq` near `c = 1/2`: the main term is `-v³ / 6n²`. -/
theorem abs_exponent_add_le {c n v : ℝ} (hc : |2 * c - 1| ≤ 1 / 18) (hn : 0 < n) (hv : 0 ≤ v) :
    |-(alpha c * v) + (3 / 2 - 1 / (2 * c) - c) * (v ^ 2 / n) +
      (5 / 6 - 1 / (6 * c ^ 2) - 2 * c / 3) * (v ^ 3 / n ^ 2) + v ^ 3 / (6 * n ^ 2)| ≤
      (2 * c - 1) ^ 2 * v + 2 * |2 * c - 1| * (v ^ 2 / n) + 3 * |2 * c - 1| * (v ^ 3 / n ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := abs_coeff_le hc
  have hal : |alpha c| ≤ (2 * c - 1) ^ 2 := by
    have h4 : |alpha c| ≤ |alpha c - (2 * c - 1) ^ 2 / 2| + |(2 * c - 1) ^ 2 / 2| := by
      have := abs_add_le (alpha c - (2 * c - 1) ^ 2 / 2) ((2 * c - 1) ^ 2 / 2)
      rwa [sub_add_cancel] at this
    have h5 : |(2 * c - 1) ^ 2 / 2| = |2 * c - 1| ^ 2 / 2 := by
      rw [abs_of_nonneg (by positivity), sq_abs]
    rw [h5] at h4
    rw [← sq_abs (2 * c - 1)]
    nlinarith [sq_nonneg |2 * c - 1|, abs_nonneg (2 * c - 1)]
  have e : -(alpha c * v) + (3 / 2 - 1 / (2 * c) - c) * (v ^ 2 / n) +
      (5 / 6 - 1 / (6 * c ^ 2) - 2 * c / 3) * (v ^ 3 / n ^ 2) + v ^ 3 / (6 * n ^ 2) =
      -(alpha c * v) + (3 / 2 - 1 / (2 * c) - c) * (v ^ 2 / n) +
        (5 / 6 - 1 / (6 * c ^ 2) - 2 * c / 3 + 1 / 6) * (v ^ 3 / n ^ 2) := by
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_neg, abs_mul, abs_of_nonneg hv]; gcongr
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ v ^ 2 / n)]; gcongr
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ v ^ 3 / n ^ 2)]; gcongr

/-- The exponent of `tupleMean_eq` near `c = 1/2`, with the main terms of the parts that contain
`ε = 2c - 1` together: they are `-(ε/2) (ε - v/n) v`. -/
theorem abs_exponent_add_le_of_lt {c n v : ℝ} (hc : |2 * c - 1| ≤ 1 / 18) (hn : 0 < n)
    (hv : 0 ≤ v) (hvn : v ≤ n) :
    |-(alpha c * v) + (3 / 2 - 1 / (2 * c) - c) * (v ^ 2 / n) +
      (5 / 6 - 1 / (6 * c ^ 2) - 2 * c / 3) * (v ^ 3 / n ^ 2) + v ^ 3 / (6 * n ^ 2)| ≤
      10 * |(2 * c - 1) * (2 * c - 1 - v / n) * v| + 30 * (v ^ 4 / n ^ 3) := by
  obtain ⟨h1, -, h3⟩ := abs_coeff_le hc
  obtain ⟨e, he⟩ : ∃ e, e = 2 * c - 1 := ⟨_, rfl⟩
  have hce : c = (1 + e) / 2 := by rw [he]; ring
  rw [← he] at hc h1 h3 ⊢
  obtain ⟨hc1, hc2⟩ := abs_le.1 hc
  have h2 : |3 / 2 - 1 / (2 * c) - c - e / 2| ≤ 2 * |e| ^ 2 := by
    have : 3 / 2 - 1 / (2 * c) - c - e / 2 = -(e ^ 2 * (1 / (1 + e))) := by
      have : (1 : ℝ) + e ≠ 0 := by linarith
      rw [hce]; field_simp; ring
    rw [this, abs_neg, abs_mul, sq_abs, abs_of_nonneg (sq_nonneg e), mul_comm]
    gcongr
    rw [abs_of_nonneg (one_div_nonneg.2 (by linarith)), div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨w, hw⟩ : ∃ w, w = v / n := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hw1 : w ≤ 1 := by rw [hw, div_le_one hn]; exact hvn
  have e1 : v ^ 2 / n = w * v := by rw [hw]; ring
  have e2 : v ^ 3 / n ^ 2 = w ^ 2 * v := by rw [hw]; ring
  have e3 : v ^ 4 / n ^ 3 = w ^ 3 * v := by rw [hw]; ring
  have e4 : v ^ 3 / (6 * n ^ 2) = w ^ 2 * v / 6 := by rw [hw]; ring
  rw [e1, e2, e3, e4, ← hw]
  generalize alpha c = al at *
  generalize 3 / 2 - 1 / (2 * c) - c = A at *
  generalize 5 / 6 - 1 / (6 * c ^ 2) - 2 * c / 3 = B at *
  have key : -(al * v) + A * (w * v) + B * (w ^ 2 * v) + w ^ 2 * v / 6 =
      (-(e * (e - w)) / 2 - (al - e ^ 2 / 2) + (A - e / 2) * w + (B + 1 / 6) * w ^ 2) * v := by
    ring
  rw [key, abs_mul, abs_mul, abs_of_nonneg hv]
  have hb : |-(e * (e - w)) / 2 - (al - e ^ 2 / 2) + (A - e / 2) * w + (B + 1 / 6) * w ^ 2| ≤
      |e * (e - w)| / 2 + 2 * |e| ^ 3 + 2 * |e| ^ 2 * w + 3 * |e| * w ^ 2 := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (le_of_eq ?_) h1)) ?_)) ?_)
    · rw [abs_div, abs_neg]; norm_num
    · rw [abs_mul, abs_of_nonneg hw0]; gcongr
    · rw [abs_mul, abs_of_nonneg (sq_nonneg w)]; gcongr
  have hx0 := abs_nonneg e
  have hmain : |e * (e - w)| / 2 + 2 * |e| ^ 3 + 2 * |e| ^ 2 * w + 3 * |e| * w ^ 2 ≤
      10 * |e * (e - w)| + 30 * w ^ 3 := by
    have hw3 : 0 ≤ w ^ 3 := by positivity
    rcases le_total (2 * w) |e| with h | h
    · -- `ε` is larger than `v/n`
      have h4 : |e| ^ 2 / 2 ≤ |e * (e - w)| := by
        have : |e| - w ≤ |e - w| := by
          have := abs_sub_abs_le_abs_sub e w
          rwa [abs_of_nonneg hw0] at this
        rw [abs_mul]
        nlinarith
      have h5 : |e| ^ 3 ≤ 1 / 18 * |e| ^ 2 := by nlinarith [sq_nonneg |e|]
      have h6 : |e| ^ 2 * w ≤ |e| ^ 2 * 1 := by gcongr
      have h7 : |e| * w ^ 2 ≤ |e| ^ 2 * 1 := by
        have : w ^ 2 ≤ |e| * 1 := by nlinarith
        nlinarith
      nlinarith
    · have h5 : |e| ^ 3 ≤ 8 * w ^ 3 := by
        calc |e| ^ 3 ≤ (2 * w) ^ 3 := by gcongr
          _ = _ := by ring
      have h6 : |e| ^ 2 * w ≤ 4 * w ^ 3 := by
        calc |e| ^ 2 * w ≤ (2 * w) ^ 2 * w := by gcongr
          _ = _ := by ring
      have h7 : |e| * w ^ 2 ≤ 2 * w ^ 3 := by
        calc |e| * w ^ 2 ≤ (2 * w) * w ^ 2 := by gcongr
          _ = _ := by ring
      have := abs_nonneg (e * (e - w))
      nlinarith
  calc _ ≤ (10 * |e * (e - w)| + 30 * w ^ 3) * v :=
        mul_le_mul_of_nonneg_right (hb.trans hmain) hv
    _ = _ := by ring

/-- A lower bound of the mean number of isolated trees of order `k = O(n^{2/3})`, for
`N = n/2 + O(n^{2/3})`. -/
theorem le_mean_treeCount_critical {K : ℝ} (hK : 0 ≤ K) {D : ℝ} (hD : 0 ≤ D) : ∃ A : ℝ, 0 < A ∧
    ∃ n₀ : ℕ, ∀ n N k : ℕ, n₀ ≤ n → 1 ≤ k → |(N : ℝ) - n / 2| ≤ K * (n : ℝ) ^ (2 / 3 : ℝ) →
      (k : ℝ) ≤ D * (n : ℝ) ^ (2 / 3 : ℝ) →
        A * (n / (k : ℝ) ^ (5 / 2 : ℝ)) ≤ mean n N fun G => (treeCount k G : ℝ) := by
  obtain ⟨C, hC, h₁⟩ := tupleMean_eq (a := 1 / 4) (by norm_num) (by norm_num) 1 1 le_rfl
  obtain ⟨n₁, hn₁⟩ := eventually_window K (η := 1 / 18) (by norm_num)
  -- the orders are small against `n`
  have hlim : Tendsto (fun n : ℕ => 8 * D * (n : ℝ) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop).const_mul (8 * D)
    rwa [mul_zero] at this
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds one_pos))
  set E : ℝ := D ^ 3 / 6 + (4 * K ^ 2 * D + 4 * K * D ^ 2 + 6 * K * D ^ 3) + C * (D + D ^ 4)
    with hE
  refine ⟨Real.exp (-1) * Real.exp (-E) * (1 / 2), by positivity, max n₁ n₂,
    fun n N k hn hk hN hkD => ?_⟩
  obtain ⟨hn1, hc1, hc2, hNc, h32⟩ := hn₁ n N ((le_max_left _ _).trans hn) hN
  have hs := hn₂ n ((le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc := abs_le.1 (hc1.trans hc2)
  have haN : 1 / 4 * (n : ℝ) ≤ N := by
    have : 1 / 4 ≤ (N / n : ℝ) := by linarith
    rwa [le_div_iff₀ hn0] at this
  have hNb : (N : ℝ) ≤ 1 * n := by
    have : (N / n : ℝ) ≤ 1 := by linarith
    rwa [div_le_iff₀ hn0] at this
  -- powers of `n^{1/3}`
  obtain ⟨q, hq⟩ : ∃ q, q = (n : ℝ) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_rpow hn1' (by norm_num)
  have hq2 : (n : ℝ) ^ (2 / 3 : ℝ) = q ^ 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hq3 : (n : ℝ) = q ^ 3 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hqi : (n : ℝ) ^ (-(1 / 3) : ℝ) = 1 / q := by
    rw [hq, Real.rpow_neg hn0.le, inv_eq_one_div]
  rw [hq2] at hkD
  rw [hqi] at hc1 hc2 hs
  have hkn : 2 * (k : ℝ) ≤ 1 / 4 * n := by
    rw [mul_one_div, div_le_one hq0] at hs
    rw [hq3]
    nlinarith [sq_nonneg q]
  obtain ⟨t, ht, e⟩ := h₁ n N (fun _ => k) (fun _ => hk) haN hNb h32 (by simpa using hkn)
  simp only [univ_unique, Fin.default_eq_zero, sum_singleton, prod_singleton] at ht e
  rw [mean_treeCount_eq_tupleMean hk, e]
  have h2 := abs_exponent_add_le (hc1.trans hc2) hn0 hk0.le
  set ε : ℝ := |2 * (N / n : ℝ) - 1| with hε
  have hε0 : 0 ≤ ε := abs_nonneg _
  -- every term of the exponent is bounded
  have t1 : (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2) ≤ D ^ 3 / 6 := by
    calc (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2) ≤ (D * q ^ 2) ^ 3 / (6 * (n : ℝ) ^ 2) := by gcongr
      _ = D ^ 3 / 6 := by rw [hq3]; field_simp
  have t2 : (2 * (N / n : ℝ) - 1) ^ 2 * k ≤ 4 * K ^ 2 * D := by
    rw [← sq_abs, ← hε]
    calc ε ^ 2 * k ≤ (2 * K * (1 / q)) ^ 2 * (D * q ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have t3 : 2 * ε * ((k : ℝ) ^ 2 / n) ≤ 4 * K * D ^ 2 := by
    calc 2 * ε * ((k : ℝ) ^ 2 / n) ≤ 2 * (2 * K * (1 / q)) * ((D * q ^ 2) ^ 2 / n) := by gcongr
      _ = _ := by rw [hq3]; field_simp; ring
  have t4 : 3 * ε * ((k : ℝ) ^ 3 / (n : ℝ) ^ 2) ≤ 6 * K * D ^ 3 := by
    calc 3 * ε * ((k : ℝ) ^ 3 / (n : ℝ) ^ 2)
        ≤ 3 * (2 * K * (1 / q)) * ((D * q ^ 2) ^ 3 / (n : ℝ) ^ 2) := by gcongr
      _ = 6 * K * D ^ 3 * (1 / q) := by rw [hq3]; field_simp; ring
      _ ≤ 6 * K * D ^ 3 * 1 := by gcongr; rw [div_le_one hq0]; exact hq1
      _ = _ := by ring
  have t5 : |t| ≤ C * (D + D ^ 4) := by
    refine ht.trans ?_
    gcongr
    · calc (k : ℝ) / n ≤ D * q ^ 2 / n := by gcongr
        _ = D * (1 / q) := by rw [hq3]; field_simp
        _ ≤ D * 1 := by gcongr; rw [div_le_one hq0]; exact hq1
        _ = D := mul_one D
    · calc (k : ℝ) ^ 4 / (n : ℝ) ^ 3 ≤ (D * q ^ 2) ^ 4 / (n : ℝ) ^ 3 := by gcongr
        _ = D ^ 4 * (1 / q) := by rw [hq3]; field_simp
        _ ≤ D ^ 4 * 1 := by gcongr; rw [div_le_one hq0]; exact hq1
        _ = D ^ 4 := mul_one _
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) haN
  have h3 : n / 2 ≤ (n : ℝ) / (2 * (N / n)) :=
    div_le_div_of_nonneg_left hn0.le (by positivity) (by linarith)
  have h4 := le_treeWeight hk
  have h5 := (abs_le.1 h2).1
  have h6 := (abs_le.1 t5).1
  calc Real.exp (-1) * Real.exp (-E) * (1 / 2) * (n / (k : ℝ) ^ (5 / 2 : ℝ))
      = n / 2 * (Real.exp (-1) / (k : ℝ) ^ (5 / 2 : ℝ)) * Real.exp (-E) := by ring
    _ ≤ _ := by
      refine mul_le_mul (mul_le_mul h3 h4 (by positivity) (by positivity))
        (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (mul_nonneg (by positivity) (treeWeight_nonneg k))
      rw [hE]
      linarith

/-- The mean number of isolated trees of order at least `h` is of the order of magnitude
`n / h^{3/2}`, for `h = O(n^{2/3})` and `N = n/2 + O(n^{2/3})`. -/
theorem le_mean_treeCountFrom_critical {K : ℝ} (hK : 0 ≤ K) {D : ℝ} (hD : 0 ≤ D) : ∃ A : ℝ,
    0 < A ∧ ∃ n₀ : ℕ, ∀ n N h : ℕ, n₀ ≤ n → 1 ≤ h →
      |(N : ℝ) - n / 2| ≤ K * (n : ℝ) ^ (2 / 3 : ℝ) → (h : ℝ) ≤ D * (n : ℝ) ^ (2 / 3 : ℝ) →
        A * (n / (h : ℝ) ^ (3 / 2 : ℝ)) ≤ mean n N fun G => (treeCountFrom h G : ℝ) := by
  obtain ⟨A, hA, n₁, h₁⟩ := le_mean_treeCount_critical hK (D := 2 * D) (by positivity)
  have hlim : Tendsto (fun n : ℕ => 2 * D * (n : ℝ) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop).const_mul (2 * D)
    rwa [mul_zero] at this
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds one_pos))
  refine ⟨A / (2 : ℝ) ^ (5 / 2 : ℝ), by positivity, max n₁ (max n₂ 1), fun n N h hn hh hN hhD => ?_⟩
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hs := hn₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have h2n : 2 * h ≤ n := by
    have e2 : (n : ℝ) ^ (-(1 / 3) : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) / n := by
      rw [show (-(1 / 3) : ℝ) = 2 / 3 - 1 by norm_num, Real.rpow_sub hn0, Real.rpow_one]
    rw [e2, ← mul_div_assoc, div_le_one hn0] at hs
    have : (2 : ℝ) * h ≤ n := by linarith
    exact_mod_cast this
  have e1 : mean n N (fun G => (treeCountFrom h G : ℝ)) =
      ∑ k ∈ Icc (max h 1) n, mean n N fun G => (treeCount k G : ℝ) := by
    rw [← mean_sum]
    exact mean_congr fun G _ => by rw [treeCountFrom_eq]; push_cast; rfl
  rw [e1, max_eq_left hh]
  have e3 : (h : ℝ) * (n / (2 * h : ℝ) ^ (5 / 2 : ℝ)) =
      1 / (2 : ℝ) ^ (5 / 2 : ℝ) * (n / (h : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hh0.le, show (h : ℝ) ^ (5 / 2 : ℝ) = h * (h : ℝ) ^ (3 / 2 : ℝ)
      by rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hh0, Real.rpow_one]]
    field_simp
  calc A / (2 : ℝ) ^ (5 / 2 : ℝ) * (n / (h : ℝ) ^ (3 / 2 : ℝ))
      = h * (A * (n / (2 * h : ℝ) ^ (5 / 2 : ℝ))) := by
        rw [mul_left_comm, e3]; ring
    _ ≤ ((Icc h (2 * h)).card : ℝ) * (A * (n / (2 * h : ℝ) ^ (5 / 2 : ℝ))) := by
        gcongr
        rw [Nat.card_Icc]; omega
    _ = ∑ k ∈ Icc h (2 * h), A * (n / (2 * h : ℝ) ^ (5 / 2 : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Icc h (2 * h), mean n N fun G => (treeCount k G : ℝ) := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hh.trans hk1
        have hk2' : (k : ℝ) ≤ 2 * h := by exact_mod_cast hk2
        refine le_trans ?_ (h₁ n N k ((le_max_left _ _).trans hn) (hh.trans hk1) hN (by linarith))
        gcongr
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h2n)
        fun k _ _ => mean_nonneg fun _ _ => Nat.cast_nonneg _

end Erdos1960
