module

public import Erdos1960.Model.Exploration
public import Erdos1960.Section5.ShortCycles
public import Erdos1960.Section5.Theorem5a
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Section 5: the mean number of the short cycles at `N ~ n/2`

For `N = n/2 + O(n^{2/3})` the mean number of the cycles of order `k` is `1/2k` up to a relative
error of the order `k n^{-1/3}`. So the mean number of the cycles of order at most `n^{1/3} / ω` is
near `(1/2) log (n^{1/3}) = (1/6) log n`, and the cycles between `n^{1/3} / ω` and `ω n^{1/3}` give
a contribution of smaller order than `log n` when `ω` tends to infinity slowly. -/

@[expose] public section

namespace Erdos1960.ShortCycles

open Finset Filter Topology Asymptotics

/-- The sum of `1/k` over `a < k ≤ b` is at most `1 + log b - log (a + 1)`. -/
theorem sum_Ioc_inv_le {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Ioc a b, (k : ℝ)⁻¹ ≤ 1 + Real.log b - Real.log (a + 1) := by
  have h1 : ∀ m : ℕ, ((harmonic m : ℚ) : ℝ) = ∑ k ∈ Ioc 0 m, (k : ℝ)⁻¹ := by
    intro m
    rw [harmonic_eq_sum_Icc]
    push_cast
    exact sum_congr (by ext k; simp only [mem_Icc, mem_Ioc]; omega) fun _ _ => rfl
  have h2 := sum_Ioc_consecutive (fun k : ℕ => (k : ℝ)⁻¹) (Nat.zero_le a) hab
  have h3 := harmonic_le_one_add_log b
  have h4 := log_add_one_le_harmonic a
  rw [h1] at h3 h4
  push_cast at h4
  linarith

/-- The sum of `1/2k` over `3 ≤ k ≤ m` differs from `(1/2) log m` by a bounded number. -/
theorem abs_sum_inv_sub_log_le {m : ℕ} (hm : 2 ≤ m) :
    |∑ k ∈ Icc 3 m, 1 / (2 * k : ℝ) - 1 / 2 * Real.log m| ≤ 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 : ((harmonic m : ℚ) : ℝ) = 3 / 2 + ∑ k ∈ Icc 3 m, (k : ℝ)⁻¹ := by
    induction m, hm using Nat.le_induction with
    | base => norm_num [harmonic, sum_range_succ]
    | succ m hm ih =>
      rw [harmonic_succ, ← insert_Icc_right_eq_Icc_add_one (by omega : 3 ≤ m + 1),
        sum_insert (by simp)]
      push_cast
      rw [ih (by exact_mod_cast (by omega : 0 < m))]
      ring
  have h2 : ∑ k ∈ Icc 3 m, 1 / (2 * k : ℝ) = 1 / 2 * ∑ k ∈ Icc 3 m, (k : ℝ)⁻¹ := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [one_div, mul_inv]; ring
  have h3 := harmonic_le_one_add_log m
  have h4 := log_add_one_le_harmonic m
  have h5 : Real.log m ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_le_log hm0 (by push_cast; linarith)
  rw [h1] at h3 h4
  rw [h2, abs_le]
  constructor <;> linarith

variable {n N : ℕ}

/-- The mean number of the cycles of order `k` is at most `(2N/(n-1))^k / 2k`. -/
theorem mean_cycleCount_le {k : ℕ} (hk : 3 ≤ k) (h : N ≤ n.choose 2) :
    mean n N (fun G => (cycleCount k G : ℝ)) ≤
      1 / (2 * k) * (n * ((N : ℝ) / n.choose 2)) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [mean_cycleCount hk h]
  have h1 : (k : ℝ) * (n.choose k * (k - 1).factorial) ≤ (n : ℝ) ^ k := by
    have h2 : k * (n.choose k * (k - 1).factorial) = n.descFactorial k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, ← Nat.mul_factorial_pred (by omega : k ≠ 0)]
      ring
    exact_mod_cast h2.le.trans (Nat.descFactorial_le_pow n k)
  have h2 : (n.choose k * (k - 1).factorial : ℝ) ≤ 1 / k * (n : ℝ) ^ k := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hk0, mul_comm]
    exact h1
  calc 1 / 2 * (n.choose k : ℝ) * (k - 1).factorial * edgeProb n N k
      = 1 / 2 * (n.choose k * (k - 1).factorial) * edgeProb n N k := by ring
    _ ≤ 1 / 2 * (1 / k * (n : ℝ) ^ k) * ((N : ℝ) / n.choose 2) ^ k := by
        refine mul_le_mul (by gcongr) (edgeProb_le h k) (edgeProb_nonneg _ _ _) (by positivity)
    _ = _ := by rw [mul_pow]; field_simp

/-- In the window `|N - n/2| ≤ a n^{2/3}` the mean number of the cycles of order at most `m`, with
`m ≤ n^{1/3}`, differs from `(1/2) log m` by a bounded number. -/
theorem abs_mean_short_sub_log_le {a : ℝ} (ha : 0 ≤ a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ N m : ℕ, N ≤ n.choose 2 → |(N : ℝ) - n / 2| ≤ a * (n : ℝ) ^ (2 / 3 : ℝ) → 2 ≤ m →
      (m : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) →
        |mean n N (fun G => ((∑ k ∈ Icc 3 m, cycleCount k G : ℕ) : ℝ)) - 1 / 2 * Real.log m| ≤
          C := by
  obtain ⟨C₀, hC₀⟩ := equation5_3 (a := 1 / 4) (by norm_num)
  refine ⟨(|C₀| + 2 * a) * Real.exp (2 * a) + 1, by positivity, ?_⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, 4 * a ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlarge, eventually_ge_atTop 1] with n hla hn1 N m hNM hN hm hmr
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (n : ℝ) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_rpow hn1' (by norm_num)
  have hr0 : 0 < r := by linarith
  have hr3 : r ^ 3 = n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hr2 : (n : ℝ) ^ (2 / 3 : ℝ) = r ^ 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  rw [← hr] at hla hmr
  rw [hr2] at hN
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * N / n := ⟨_, rfl⟩
  have ht1 : |t - 1| ≤ 2 * a / r := by
    have h1 : t - 1 = 2 / n * (N - n / 2) := by rw [ht]; field_simp
    rw [h1, abs_mul, abs_of_pos (by positivity)]
    calc 2 / (n : ℝ) * |(N : ℝ) - n / 2| ≤ 2 / n * (a * r ^ 2) := by gcongr
      _ = 2 * a / r := by rw [← hr3]; field_simp
  have hNn : (1 / 4 : ℝ) ≤ (N : ℝ) / n := by
    have h1 : 2 * a / r ≤ 1 / 2 := by rw [div_le_iff₀ hr0]; linarith
    have h2 := (abs_le.1 (ht1.trans h1)).1
    have h3 : t = 2 * (N / n) := by rw [ht]; ring
    linarith
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have htexp : max |t| |(1 : ℝ)| ≤ Real.exp (2 * a / r) := by
    have h1 := Real.add_one_le_exp (2 * a / r)
    have h2 := (abs_le.1 ht1).2
    have h3 : 0 ≤ 2 * a / r := by positivity
    rw [abs_of_nonneg ht0, abs_one]
    exact max_le (by linarith) (by linarith)
  -- one order
  have hterm : ∀ k ∈ Icc 3 m, |mean n N (fun G => (cycleCount k G : ℝ)) - 1 / (2 * k : ℝ)| ≤
      (|C₀| + 2 * a) * Real.exp (2 * a) / r := by
    intro k hk
    obtain ⟨hk3, hkm⟩ := mem_Icc.1 hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hk0 : (0 : ℝ) < k := by linarith
    have hkr : (k : ℝ) ≤ r := le_trans (by exact_mod_cast hkm) hmr
    have hkn : k ≤ n := by
      have h1 : r ≤ n := by
        rw [← hr3]
        calc r = r ^ 1 := (pow_one r).symm
          _ ≤ r ^ 3 := pow_le_pow_right₀ hr1 (by norm_num)
      exact_mod_cast hkr.trans h1
    have hpow : ∀ j ≤ k, max |t| |(1 : ℝ)| ^ j ≤ Real.exp (2 * a) := by
      intro j hj
      calc max |t| |(1 : ℝ)| ^ j ≤ Real.exp (2 * a / r) ^ j := by gcongr
        _ = Real.exp (j * (2 * a / r)) := by rw [← Real.exp_natCast_mul]
        _ ≤ Real.exp (2 * a) := by
            refine Real.exp_le_exp.2 ?_
            have hjr : (j : ℝ) ≤ r := le_trans (by exact_mod_cast hj) hkr
            calc (j : ℝ) * (2 * a / r) ≤ r * (2 * a / r) := by gcongr
              _ = 2 * a := by field_simp
    have htk : t ^ k ≤ Real.exp (2 * a) := by
      refine le_trans ?_ (hpow k le_rfl)
      gcongr
      exact (le_abs_self t).trans (le_max_left _ _)
    have h1 : |t ^ k - 1| ≤ 2 * a / r * k * Real.exp (2 * a) := by
      have := abs_pow_sub_pow_le (a := t) (b := 1) (n := k)
      rw [one_pow] at this
      refine this.trans ?_
      gcongr
      exact hpow _ (Nat.sub_le _ _)
    have h2 := hC₀ n N k hk3 hkn hNM hNn
    rw [← ht] at h2
    have h3 : C₀ * ((k : ℝ) ^ 2 / n) * (t ^ k / (2 * k)) ≤ |C₀| * Real.exp (2 * a) / r := by
      have h4 : (k : ℝ) ^ 2 / n * (1 / (2 * k)) ≤ 1 / r := by
        have h5 : (k : ℝ) ^ 2 / n * (1 / (2 * k)) = k / (2 * n) := by field_simp
        rw [h5, div_le_div_iff₀ (by positivity) hr0, ← hr3]
        have : (k : ℝ) * r ≤ r * r := by gcongr
        have h6 : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ hr1 (by norm_num)
        nlinarith
      calc C₀ * ((k : ℝ) ^ 2 / n) * (t ^ k / (2 * k))
          ≤ |C₀| * ((k : ℝ) ^ 2 / n) * (Real.exp (2 * a) / (2 * k)) := by
            gcongr
            exact le_abs_self _
        _ = |C₀| * Real.exp (2 * a) * ((k : ℝ) ^ 2 / n * (1 / (2 * k))) := by ring
        _ ≤ |C₀| * Real.exp (2 * a) * (1 / r) := by gcongr
        _ = _ := by ring
    have h4 : |t ^ k / (2 * k) - 1 / (2 * k)| ≤ 2 * a * Real.exp (2 * a) / r := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * k)]
      calc |t ^ k - 1| / (2 * k) ≤ 2 * a / r * k * Real.exp (2 * a) / (2 * k) := by gcongr
        _ = a * Real.exp (2 * a) / r := by field_simp
        _ ≤ _ := by
            gcongr
            linarith
    calc |mean n N (fun G => (cycleCount k G : ℝ)) - 1 / (2 * k : ℝ)|
        ≤ |mean n N (fun G => (cycleCount k G : ℝ)) - t ^ k / (2 * k)| +
          |t ^ k / (2 * k) - 1 / (2 * k)| := abs_sub_le _ _ _
      _ ≤ |C₀| * Real.exp (2 * a) / r + 2 * a * Real.exp (2 * a) / r :=
          add_le_add (h2.trans h3) h4
      _ = _ := by ring
  have hsum : mean n N (fun G => ((∑ k ∈ Icc 3 m, cycleCount k G : ℕ) : ℝ)) =
      ∑ k ∈ Icc 3 m, mean n N fun G => (cycleCount k G : ℝ) := by
    push_cast
    exact mean_sum _ _
  have h1 : |mean n N (fun G => ((∑ k ∈ Icc 3 m, cycleCount k G : ℕ) : ℝ)) -
      ∑ k ∈ Icc 3 m, 1 / (2 * k : ℝ)| ≤ (|C₀| + 2 * a) * Real.exp (2 * a) := by
    rw [hsum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have h2 : ((#(Icc 3 m) : ℕ) : ℝ) ≤ r := by
      refine le_trans ?_ hmr
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : m + 1 - 3 ≤ m)
    calc ((#(Icc 3 m) : ℕ) : ℝ) * ((|C₀| + 2 * a) * Real.exp (2 * a) / r)
        ≤ r * ((|C₀| + 2 * a) * Real.exp (2 * a) / r) := by gcongr
      _ = _ := by field_simp
  exact (abs_sub_le _ _ _).trans (add_le_add h1 (abs_sum_inv_sub_log_le hm))

/-- In the window `N ≤ n/2 + a n^{2/3}` the mean number of the cycles of order `m < k ≤ ω n^{1/3}`,
with `m + 1 ≥ n^{1/3} / ω`, is at most `e^{B ω} (1 + 2 log ω) / 2`, with `B = 2 + 4 |a|`. -/
theorem mean_middle_le {a w : ℝ} (hn : 2 ≤ n) (h : N ≤ n.choose 2)
    (hN : (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ)) (hw : 1 ≤ w) {m m' : ℕ} (hm : 2 ≤ m)
    (hmm : m ≤ m') (hm1 : (n : ℝ) ^ (1 / 3 : ℝ) / w ≤ m + 1)
    (hm2 : (m' : ℝ) ≤ w * (n : ℝ) ^ (1 / 3 : ℝ)) :
    mean n N (fun G => ((∑ k ∈ Ioc m m', cycleCount k G : ℕ) : ℝ)) ≤
      Real.exp ((2 + 4 * |a|) * w) * (1 + 2 * Real.log w) / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (n : ℝ) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.rpow_pos_of_pos hn0 _
  have hB := mul_div_choose_two_le_exp hn hN
  rw [← hr] at hB hm1 hm2
  have hw0 : 0 < w := by linarith
  have hm'0 : (0 : ℝ) < m' := by exact_mod_cast (by omega : 0 < m')
  have hsum : mean n N (fun G => ((∑ k ∈ Ioc m m', cycleCount k G : ℕ) : ℝ)) =
      ∑ k ∈ Ioc m m', mean n N fun G => (cycleCount k G : ℝ) := by
    push_cast
    exact mean_sum _ _
  have hlog : ∑ k ∈ Ioc m m', (k : ℝ)⁻¹ ≤ 1 + 2 * Real.log w := by
    refine (sum_Ioc_inv_le hmm).trans ?_
    have h1 : Real.log m' ≤ Real.log w + Real.log r := by
      rw [← Real.log_mul hw0.ne' hr0.ne']
      exact Real.log_le_log hm'0 hm2
    have h2 : Real.log r - Real.log w ≤ Real.log (m + 1) := by
      rw [← Real.log_div hr0.ne' hw0.ne']
      exact Real.log_le_log (by positivity) hm1
    linarith
  rw [hsum]
  calc ∑ k ∈ Ioc m m', mean n N (fun G => (cycleCount k G : ℝ))
      ≤ ∑ k ∈ Ioc m m', Real.exp ((2 + 4 * |a|) * w) / 2 * (k : ℝ)⁻¹ := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨hk1, hk2⟩ := mem_Ioc.1 hk
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hkw : (k : ℝ) ≤ w * r := le_trans (by exact_mod_cast hk2) hm2
        refine (mean_cycleCount_le (by omega) h).trans ?_
        calc 1 / (2 * k : ℝ) * (n * ((N : ℝ) / n.choose 2)) ^ k
            ≤ 1 / (2 * k : ℝ) * Real.exp ((2 + 4 * |a|) / r) ^ k := by gcongr
          _ = 1 / (2 * k : ℝ) * Real.exp (k * ((2 + 4 * |a|) / r)) := by
              rw [← Real.exp_natCast_mul]
          _ ≤ 1 / (2 * k : ℝ) * Real.exp ((2 + 4 * |a|) * w) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
              calc (k : ℝ) * ((2 + 4 * |a|) / r) ≤ w * r * ((2 + 4 * |a|) / r) := by gcongr
                _ = _ := by field_simp
          _ = _ := by rw [one_div, mul_inv]; ring
    _ = Real.exp ((2 + 4 * |a|) * w) / 2 * ∑ k ∈ Ioc m m', (k : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ Real.exp ((2 + 4 * |a|) * w) / 2 * (1 + 2 * Real.log w) := by gcongr
    _ = _ := by ring

/-- In the window `N ≤ n/2 + a n^{2/3}` a cycle of order at most `m ≤ n^{1/3} / ω` has in the mean
at most `e^B / ω³` ears of length at most `m`, with `B = 2 + 4 |a|`. -/
theorem ear_bound {a w : ℝ} (hn : 2 ≤ n)
    (hN : (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ)) (hw : 1 ≤ w) {m : ℕ}
    (hm : (m : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) / w) :
    (m : ℝ) ^ 2 / n * ∑ l ∈ Icc 1 m, (n * ((N : ℝ) / n.choose 2)) ^ l ≤
      Real.exp (2 + 4 * |a|) / w ^ 3 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (n : ℝ) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.rpow_pos_of_pos hn0 _
  have hr3 : r ^ 3 = n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hB := mul_div_choose_two_le_exp hn hN
  rw [← hr] at hB hm
  have hw0 : 0 < w := by linarith
  have hmr : (m : ℝ) ≤ r := hm.trans (div_le_self hr0.le hw)
  have h1 : ∑ l ∈ Icc 1 m, (n * ((N : ℝ) / n.choose 2)) ^ l ≤ m * Real.exp (2 + 4 * |a|) := by
    calc ∑ l ∈ Icc 1 m, (n * ((N : ℝ) / n.choose 2)) ^ l
        ≤ ∑ l ∈ Icc 1 m, Real.exp (2 + 4 * |a|) := by
          refine sum_le_sum fun l hl => ?_
          have hlr : (l : ℝ) ≤ r := le_trans (by exact_mod_cast (mem_Icc.1 hl).2) hmr
          calc (n * ((N : ℝ) / n.choose 2)) ^ l ≤ Real.exp ((2 + 4 * |a|) / r) ^ l := by gcongr
            _ = Real.exp (l * ((2 + 4 * |a|) / r)) := by rw [← Real.exp_natCast_mul]
            _ ≤ _ := by
                refine Real.exp_le_exp.2 ?_
                calc (l : ℝ) * ((2 + 4 * |a|) / r) ≤ r * ((2 + 4 * |a|) / r) := by gcongr
                  _ = _ := by field_simp
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  calc (m : ℝ) ^ 2 / n * ∑ l ∈ Icc 1 m, (n * ((N : ℝ) / n.choose 2)) ^ l
      ≤ (m : ℝ) ^ 2 / n * (m * Real.exp (2 + 4 * |a|)) := by gcongr
    _ = (m : ℝ) ^ 3 / n * Real.exp (2 + 4 * |a|) := by ring
    _ ≤ (r / w) ^ 3 / n * Real.exp (2 + 4 * |a|) := by gcongr
    _ = _ := by rw [← hr3]; field_simp

end Erdos1960.ShortCycles
