module

public import Erdos1960.Section2.Bounds
public import Erdos1960.Section2.Lemma1
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SumIntegralComparisons

/-! # Section 7: the mean values that both parts of the section use

The mean number of `r`-tuples of isolated trees with `v` points together, as a main term and an
exponential with an explicit error, the weights `k^{k-2} e^{-k} / k!` by the formula of Stirling,
and the sums `∑ k^{-5/2}`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset

open Real (logFalling)

/-- The logarithm of `1 - x`, up to the terms of the fourth order. -/
theorem abs_log_one_sub_add_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    |Real.log (1 - x) + (x + x ^ 2 / 2 + x ^ 3 / 3)| ≤ 2 * x ^ 4 := by
  have h := Real.abs_log_sub_add_sum_range_le (abs_lt.2 ⟨by linarith, by linarith⟩ : |x| < 1) 3
  norm_num [sum_range_succ] at h
  rw [abs_of_nonneg h0] at h
  have h3 : x ^ 4 / (1 - x) ≤ 2 * x ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg h0 4]
  refine le_trans (le_of_eq ?_) (h.trans h3)
  congr 1
  ring

/-- The errors of the exponent that do not come from a logarithm, bounded by a multiple of `v/n`
and of `v⁴/n³`. -/
private theorem abs_remainder_le {a n N v e r : ℝ} (ha : 0 < a) (hn0 : 0 < n)
    (hN0 : 0 < N) (hv0 : 0 ≤ v) (he0 : 0 ≤ e) (hr0 : 0 ≤ r) (her : e = v - r) (haN : a * n ≤ N)
    (hx1 : v / n ≤ 1 / 2) :
    |(v ^ 2 - e ^ 2) / (2 * N) + (v ^ 3 - e ^ 3) / (6 * N ^ 2) -
      (2 * r * (v / n) + r * (v / n) ^ 2) + 2 / 3 * e * (v / n) ^ 3| ≤
      (2 * r / a + r / a ^ 2 + 3 * r + 1) * (v / n + v ^ 4 / n ^ 3) := by
  have hev : e ≤ v := by linarith
  set x : ℝ := v / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hx4 : v ^ 4 / n ^ 3 = n * x ^ 4 := by rw [hx]; field_simp
  have hvx : v = n * x := by rw [hx]; field_simp
  have hy0 : 0 ≤ n * x ^ 4 := by positivity
  rw [hx4]
  have hiN : v / N ≤ x / a := by
    rw [div_le_div_iff₀ hN0 ha, hvx]
    nlinarith [mul_le_mul_of_nonneg_left haN hx0]
  have hvN : v / N ≤ 1 / a := hiN.trans (by gcongr; linarith)
  have p5 : |(v ^ 2 - e ^ 2) / (2 * N)| ≤ 2 * r / a * x := by
    rw [abs_of_nonneg (div_nonneg (by nlinarith) (by positivity))]
    calc (v ^ 2 - e ^ 2) / (2 * N) ≤ (2 * r * v) / (2 * N) := by
          gcongr; rw [her]; nlinarith
      _ = r * (v / N) := by field_simp
      _ ≤ r * (x / a) := by gcongr
      _ ≤ 2 * r / a * x := by
          have : 0 ≤ r / a * x := by positivity
          calc r * (x / a) = r / a * x := by ring
            _ ≤ 2 * (r / a * x) := by linarith
            _ = _ := by ring
  have p6 : |(v ^ 3 - e ^ 3) / (6 * N ^ 2)| ≤ r / a ^ 2 * x := by
    have hcube : v ^ 3 - e ^ 3 ≤ 3 * r * v ^ 2 := by
      have : v ^ 3 - e ^ 3 = r * (v ^ 2 + v * e + e ^ 2) := by rw [her]; ring
      rw [this]
      have : v ^ 2 + v * e + e ^ 2 ≤ 3 * v ^ 2 := by nlinarith
      nlinarith
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.2 (by gcongr)) (by positivity))]
    calc (v ^ 3 - e ^ 3) / (6 * N ^ 2)
        ≤ (3 * r * v ^ 2) / (6 * N ^ 2) := by gcongr
      _ = r / 2 * (v / N) * (v / N) := by field_simp; ring
      _ ≤ r / 2 * (1 / a) * (x / a) := by gcongr
      _ ≤ r / a ^ 2 * x := by
          have : 0 ≤ r / a ^ 2 * x := by positivity
          calc r / 2 * (1 / a) * (x / a) = (r / a ^ 2 * x) / 2 := by field_simp
            _ ≤ _ := by linarith
  have p7 : |2 * r * x + r * x ^ 2| ≤ 3 * r * x := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg hr0 (mul_nonneg hx0 (by linarith : 0 ≤ 1 - x))]
  have p8 : |2 / 3 * e * x ^ 3| ≤ 1 * (n * x ^ 4) := by
    rw [abs_of_nonneg (by positivity)]
    calc 2 / 3 * e * x ^ 3 ≤ 1 * v * x ^ 3 := by gcongr; norm_num
      _ = 1 * (n * x ^ 4) := by rw [hvx]; ring
  refine ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add p5 p6)) p7)) p8)).trans ?_
  have m3 : 0 ≤ 2 * r / a := by positivity
  have m4 : 0 ≤ r / a ^ 2 := by positivity
  nlinarith [mul_nonneg m3 hy0, mul_nonneg m4 hy0, mul_nonneg hr0 hy0]

/-- The errors of the logarithms and of the probability `isoProb`, bounded by a multiple of `v/n`
and of `v⁴/n³`. -/
private theorem abs_errors_le {a n N v e b t s1 s2 s3 : ℝ} (ha : 0 < a) (hn0 : 0 < n)
    (hN0 : 0 < N) (hv0 : 0 ≤ v) (he0 : 0 ≤ e) (hev : e ≤ v) (heN : e ≤ N) (haN : a * n ≤ N)
    (hb : 0 ≤ b) (hNb : N ≤ b * n)
    (ht : |t| ≤ 2 * e / n + 3 * N * v / n ^ 2 + 8 * e * N / n ^ 2 + 128 * N ^ 2 * v / n ^ 3)
    (h1 : |s1| ≤ 2 * (v / n) + v ^ 4 / n ^ 3) (h2 : |s2| ≤ 2 * (e / N) + e ^ 4 / N ^ 3)
    (h3 : |s3| ≤ 2 * (v / n) ^ 4) :
    |s1 + s2 + 2 * (N - e) * s3 + t| ≤
      (4 + 2 / a + 1 / a ^ 3 + 15 * b + 128 * b ^ 2) * (v / n + v ^ 4 / n ^ 3) := by
  set x : ℝ := v / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hx4 : v ^ 4 / n ^ 3 = n * x ^ 4 := by rw [hx]; field_simp
  have hvx : v = n * x := by rw [hx]; field_simp
  have hy0 : 0 ≤ n * x ^ 4 := by positivity
  rw [hx4] at h1 ⊢
  have hiN : v / N ≤ x / a := by
    rw [div_le_div_iff₀ hN0 ha, hvx]
    nlinarith [mul_le_mul_of_nonneg_left haN hx0]
  have p2 : |s2| ≤ 2 / a * x + 1 / a ^ 3 * (n * x ^ 4) := by
    refine h2.trans (add_le_add ?_ ?_)
    · calc 2 * (e / N) ≤ 2 * (v / N) := by gcongr
        _ ≤ 2 * (x / a) := by gcongr
        _ = 2 / a * x := by ring
    · calc e ^ 4 / N ^ 3 ≤ v ^ 4 / (a * n) ^ 3 := by gcongr
        _ = 1 / a ^ 3 * (n * x ^ 4) := by rw [hvx]; field_simp
  have p3 : |2 * (N - e) * s3| ≤ 4 * b * (n * x ^ 4) := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * (N - e))]
    calc 2 * (N - e) * |s3| ≤ 2 * (b * n) * (2 * x ^ 4) :=
          mul_le_mul (by linarith) h3 (abs_nonneg _) (by positivity)
      _ = 4 * b * (n * x ^ 4) := by ring
  have p4 : |t| ≤ (2 + 11 * b + 128 * b ^ 2) * x := by
    refine ht.trans ?_
    have q1 : 2 * e / n ≤ 2 * x := by
      rw [hx, mul_div_assoc]; gcongr
    have q2 : 3 * N * v / n ^ 2 ≤ 3 * b * x := by
      calc 3 * N * v / n ^ 2 ≤ 3 * (b * n) * v / n ^ 2 := by gcongr
        _ = 3 * b * x := by rw [hx]; field_simp
    have q3 : 8 * e * N / n ^ 2 ≤ 8 * b * x := by
      calc 8 * e * N / n ^ 2 ≤ 8 * v * (b * n) / n ^ 2 := by gcongr
        _ = 8 * b * x := by rw [hx]; field_simp
    have q4 : 128 * N ^ 2 * v / n ^ 3 ≤ 128 * b ^ 2 * x := by
      calc 128 * N ^ 2 * v / n ^ 3 ≤ 128 * (b * n) ^ 2 * v / n ^ 3 := by gcongr
        _ = 128 * b ^ 2 * x := by rw [hx]; field_simp
    linarith
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h1 p2)) p3)) p4)).trans ?_
  have m1 : 0 ≤ 2 / a := by positivity
  have m2 : 0 ≤ 1 / a ^ 3 := by positivity
  have m5 : 0 ≤ b ^ 2 := by positivity
  nlinarith [mul_nonneg m1 hy0, mul_nonneg m2 hx0, mul_nonneg hb hx0, mul_nonneg m5 hy0,
    mul_nonneg hb hy0]

/-- The numbers `n^{1/3}` and `n^{2/3}` as powers of one number. -/
theorem exists_cube_root {n : ℝ} (hn : 0 < n) :
    ∃ q : ℝ, 0 < q ∧ n ^ (1 / 3 : ℝ) = q ∧ n ^ (2 / 3 : ℝ) = q ^ 2 ∧ n = q ^ 3 := by
  refine ⟨n ^ (1 / 3 : ℝ), by positivity, rfl, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num

/-- The limit of a product whose exponential factor is known up to a small error. -/
theorem tendsto_mul_exp_of_exists {u p L b : ℕ → ℝ} {p₀ l : ℝ}
    (h : ∀ᶠ n in atTop, ∃ x, |x - L n| ≤ b n ∧ u n = p n * Real.exp x)
    (hb : Tendsto b atTop (𝓝 0)) (hL : Tendsto L atTop (𝓝 l)) (hp : Tendsto p atTop (𝓝 p₀)) :
    Tendsto u atTop (𝓝 (p₀ * Real.exp l)) := by
  obtain ⟨x, hx⟩ := h.choice
  have h1 : Tendsto (fun n => x n - L n) atTop (𝓝 0) :=
    squeeze_zero_norm' (hx.mono fun n hn => hn.1) hb
  have h2 : Tendsto x atTop (𝓝 l) := by simpa using h1.add hL
  exact (hp.mul ((Real.continuous_exp.tendsto l).comp h2)).congr'
    (hx.mono fun n hn => hn.2.symm)

/-- The number of the `v`-tuples of points times the probability that given trees, `r` in number and
with `v` points together, are isolated, when `N` is of the order of magnitude `n`. For
`c = N / n` it is `n^r (2c)^{v-r} e^{-2cv}` times the exponential of
`(3/2 - 1/2c - c) v²/n + (5/6 - 1/6c² - 2c/3) v³/n²`, up to an error in the exponent. -/
theorem descFactorial_mul_isoProb_eq {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (b : ℝ) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n N v : ℕ, r ≤ v → 1 ≤ v → a * n ≤ N → (N : ℝ) ≤ b * n →
      32 * N ≤ n ^ 2 → 2 * (v : ℝ) ≤ a * n → ∃ θ : ℝ,
        |θ| ≤ C * ((v : ℝ) / n + (v : ℝ) ^ 4 / (n : ℝ) ^ 3) ∧
        n.descFactorial v * isoProb n N v (v - r) =
          (n : ℝ) ^ r * (2 * (N / n)) ^ (v - r) * Real.exp (-(2 * (N / n)) * v +
            (3 / 2 - 1 / (2 * (N / n)) - N / n) * ((v : ℝ) ^ 2 / n) +
            (5 / 6 - 1 / (6 * (N / n : ℝ) ^ 2) - 2 * (N / n) / 3) *
              ((v : ℝ) ^ 3 / (n : ℝ) ^ 2) + θ) := by
  have hb : 0 ≤ |b| := abs_nonneg b
  refine ⟨(4 + 2 / a + 1 / a ^ 3 + 15 * |b| + 128 * |b| ^ 2) +
    (2 * r / a + r / a ^ 2 + 3 * r + 1), by positivity, ?_⟩
  intro n N v hrv hv haN hNb h32 h2v
  have hv0 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) n.cast_nonneg
    rw [this] at h2v; linarith
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) haN
  have hvn : 2 * (v : ℝ) ≤ n := h2v.trans (by nlinarith)
  have hvn' : 2 * v ≤ n := by exact_mod_cast hvn
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  obtain ⟨e, he⟩ : ∃ e, e = v - r := ⟨_, rfl⟩
  have her : (e : ℝ) = v - r := by rw [he, Nat.cast_sub hrv]
  have hev : (e : ℝ) ≤ v := by linarith
  have he0 : (0 : ℝ) ≤ e := e.cast_nonneg
  have heN : 2 * (e : ℝ) ≤ N := by linarith
  have heN' : e ≤ N := by
    have : (e : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hNb' : (N : ℝ) ≤ |b| * n := hNb.trans (by gcongr; exact le_abs_self b)
  -- the four approximations
  obtain ⟨t, ht, hiso⟩ := isoProb_eq (n := n) (N := N) (v := v) (e := e) hvn' heN' h32
  have h1 := Real.abs_logFalling_add_add_le (a := n) hn0 (b := v) (by linarith)
  have h2 := Real.abs_logFalling_add_add_le (a := N) hN0 (b := e) (by linarith)
  have hx1 : (v : ℝ) / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
  have h3 := abs_log_one_sub_add_le (by positivity : (0 : ℝ) ≤ v / n) hx1
  have h4 := abs_errors_le ha hn0 hN0 (by linarith) he0 hev (by linarith) haN hb hNb' ht h1 h2 h3
  have h5 := abs_remainder_le ha hn0 hN0 (by linarith : (0 : ℝ) ≤ v) he0 hr0 her haN hx1
  rw [← he]
  refine ⟨_, (abs_add_le _ _).trans ((add_le_add h4 h5).trans_eq (by ring)), ?_⟩
  rw [hiso, Real.cast_descFactorial_eq_exp (by omega : v ≤ n)]
  have hpow : (n : ℝ) ^ v * (2 * N / (n : ℝ) ^ 2) ^ e = (n : ℝ) ^ r * (2 * (N / n)) ^ e := by
    have : v = r + e := by omega
    rw [show (2 * N / (n : ℝ) ^ 2) = (2 * (N / n)) / n by field_simp, div_pow]
    conv_lhs => rw [this, pow_add]
    field_simp
  calc (n : ℝ) ^ v * Real.exp (logFalling n v) * ((2 * N / (n : ℝ) ^ 2) ^ e *
        Real.exp (logFalling N e + 2 * (N - e) * Real.log (1 - v / n) + t))
      = ((n : ℝ) ^ v * (2 * N / (n : ℝ) ^ 2) ^ e) * Real.exp (logFalling n v +
          (logFalling N e + 2 * (N - e) * Real.log (1 - v / n) + t)) := by
        rw [Real.exp_add (logFalling n v)]; ring
    _ = _ := by
      rw [hpow]
      congr 2
      have : (r : ℝ) = v - e := by rw [her]; ring
      rw [this]
      generalize logFalling (n : ℝ) v = L1
      generalize logFalling (N : ℝ) e = L2
      generalize Real.log (1 - (v : ℝ) / n) = L3
      field_simp
      ring

/-! ### The weights of the trees -/

/-- `k^{k-2} e^{-k} / k!`: the number of trees with `k` labelled points divided by `k! e^k`. -/
noncomputable def treeWeight (k : ℕ) : ℝ :=
  (k : ℝ) ^ (k - 2) * Real.exp (-(k : ℝ)) / k.factorial

theorem treeWeight_nonneg (k : ℕ) : 0 ≤ treeWeight k := by
  unfold treeWeight; positivity

/-- The weight in terms of the quotient of the formula of Stirling. -/
theorem treeWeight_eq {k : ℕ} (hk : 1 ≤ k) :
    treeWeight k = 1 / (√2 * Stirling.stirlingSeq k) / (k : ℝ) ^ (5 / 2 : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : ((k : ℝ) ^ (k - 2)) * (k : ℝ) ^ 2 = (k : ℝ) ^ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      norm_num
    · rw [← pow_add]; congr 1; omega
  have h2 : (k : ℝ) ^ (5 / 2 : ℝ) = (k : ℝ) ^ 2 * √k := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hk0, Real.sqrt_eq_rpow]
    norm_num
  have h3 : (k : ℝ) ^ k ≠ 0 := by positivity
  rw [treeWeight, Stirling.stirlingSeq, h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    div_pow, ← Real.exp_natCast_mul, mul_one, Real.exp_neg, eq_div_iff (by positivity)]
  have h4 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  rw [h1]

theorem treeWeight_le {k : ℕ} (hk : 1 ≤ k) : treeWeight k ≤ 1 / (k : ℝ) ^ (5 / 2 : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := Stirling.sqrt_pi_le_stirlingSeq (by omega : k ≠ 0)
  have h2 : (1 : ℝ) ≤ √Real.pi := Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
  have h3 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  rw [treeWeight_eq hk]
  gcongr
  rw [div_le_one (by nlinarith)]
  nlinarith

/-- A lower bound of the weights, of the same order. -/
theorem le_treeWeight {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-1) / (k : ℝ) ^ (5 / 2 : ℝ) ≤ treeWeight k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : Stirling.stirlingSeq k ≤ Real.exp 1 / √2 := by
    rw [← Stirling.stirlingSeq_one]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  have h2 : 0 < Stirling.stirlingSeq k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact Stirling.stirlingSeq'_pos m
  rw [treeWeight_eq hk, Real.exp_neg, ← one_div]
  gcongr
  calc √2 * Stirling.stirlingSeq k ≤ √2 * (Real.exp 1 / √2) := by gcongr
    _ = Real.exp 1 := by field_simp

/-- `k^{k-2} e^{-k} / k! ~ k^{-5/2} / √(2π)`. -/
theorem tendsto_treeWeight_mul :
    Tendsto (fun k : ℕ => treeWeight k * (k : ℝ) ^ (5 / 2 : ℝ)) atTop
      (𝓝 (1 / √(2 * Real.pi))) := by
  have h : Tendsto (fun k : ℕ => 1 / (√2 * Stirling.stirlingSeq k)) atTop
      (𝓝 (1 / (√2 * √Real.pi))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul Stirling.tendsto_stirlingSeq_sqrt_pi)
      (by positivity)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [treeWeight_eq hk]
  field_simp

/-! ### The sums over the orders -/

/-- `∑_{k ≥ h} k^{-(p+1)} = O(h^{-p})`. -/
theorem sum_rpow_neg_le {p : ℝ} (hp : 0 < p) {h : ℕ} (hh : 1 ≤ h) (s : Finset ℕ)
    (hs : ∀ k ∈ s, h ≤ k) :
    ∑ k ∈ s, 1 / (k : ℝ) ^ (p + 1) ≤ (1 + 1 / p) * (1 / (h : ℝ) ^ p) := by
  have hh0 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set b : ℕ := max h (s.sup id) with hb
  have hhb : h ≤ b := le_max_left _ _
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(p + 1))) (Set.Icc h b) := fun x hx y _ hxy =>
    Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have h1 := AntitoneOn.sum_le_integral_Ico hhb hanti
  have h0 : (0 : ℝ) ∉ Set.uIcc (h : ℝ) b := by
    rw [Set.uIcc_of_le (by exact_mod_cast hhb)]
    exact fun h' => by linarith [h'.1]
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)] at h1
  have hhp : 0 < (h : ℝ) ^ (-p) := Real.rpow_pos_of_pos (by linarith) _
  have h2 : ((b : ℝ) ^ (-(p + 1) + 1) - (h : ℝ) ^ (-(p + 1) + 1)) / (-(p + 1) + 1) ≤
      1 / p * (h : ℝ) ^ (-p) := by
    have hbp : 0 ≤ (b : ℝ) ^ (-p) := Real.rpow_nonneg b.cast_nonneg _
    rw [show -(p + 1) + 1 = -p by ring, div_neg, ← neg_div, one_div_mul_eq_div]
    gcongr
    linarith
  have e1 : ∀ k : ℕ, 1 / (k : ℝ) ^ (p + 1) = (k : ℝ) ^ (-(p + 1)) := fun k => by
    rw [Real.rpow_neg k.cast_nonneg, one_div]
  have h3 : (h : ℝ) ^ (-(p + 1)) ≤ (h : ℝ) ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_le hh0 (by linarith)
  calc ∑ k ∈ s, 1 / (k : ℝ) ^ (p + 1) ≤ ∑ k ∈ Ico h (b + 1), (k : ℝ) ^ (-(p + 1)) := by
        rw [sum_congr rfl fun k _ => e1 k]
        refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ =>
          Real.rpow_nonneg k.cast_nonneg _
        have := le_sup (f := id) hk
        simp only [id] at this
        exact mem_Ico.2 ⟨hs k hk, by omega⟩
    _ = (h : ℝ) ^ (-(p + 1)) + ∑ k ∈ Ico h b, ((k + 1 : ℕ) : ℝ) ^ (-(p + 1)) := by
        rw [sum_eq_sum_Ico_succ_bot (by omega), sum_Ico_add' (fun k : ℕ => (k : ℝ) ^ (-(p + 1)))]
    _ ≤ (h : ℝ) ^ (-p) + 1 / p * (h : ℝ) ^ (-p) := add_le_add h3 (h1.trans h2)
    _ = (1 + 1 / p) * (1 / (h : ℝ) ^ p) := by
        rw [Real.rpow_neg h.cast_nonneg]; ring

/-! ### The greatest tree -/

/-- An isolated tree has at most `n` points. -/
theorem le_of_treeCount_pos {n k : ℕ} {G : SimpleGraph (Fin n)} (h : 0 < treeCount k G) :
    k ≤ n := by
  obtain ⟨C, hC⟩ := (Set.ncard_pos (Set.toFinite _)).1 h
  rw [← hC.1]
  calc C.supp.ncard ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem le_greatestTree {n k : ℕ} {G : SimpleGraph (Fin n)} (h : 0 < treeCount k G) :
    k ≤ greatestTree G :=
  le_csSup ⟨n, fun _ hk => le_of_treeCount_pos hk⟩ h

/-- The greatest tree has at least `z` points when there is an isolated tree of an order of at least
`z`. -/
theorem le_greatestTree_iff {n : ℕ} {G : SimpleGraph (Fin n)} {z : ℝ} (hz : 0 < z) :
    z ≤ greatestTree G ↔ ∃ k ∈ (Icc 1 n).filter (fun k : ℕ => z ≤ k), 0 < treeCount k G := by
  constructor
  · intro h
    have h0 : 0 < greatestTree G := by
      have : (0 : ℝ) < greatestTree G := hz.trans_le h
      exact_mod_cast this
    have hne : {k | 0 < treeCount k G}.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [greatestTree, hne, csSup_empty] at h0
      exact lt_irrefl _ h0
    have hmem : 0 < treeCount (greatestTree G) G :=
      Nat.sSup_mem hne ⟨n, fun _ hk => le_of_treeCount_pos hk⟩
    exact ⟨greatestTree G, mem_filter.2 ⟨mem_Icc.2 ⟨h0, le_of_treeCount_pos hmem⟩, h⟩, hmem⟩
  · rintro ⟨k, hk, hpos⟩
    exact (mem_filter.1 hk).2.trans (by exact_mod_cast le_greatestTree hpos)

/-- When there is an isolated tree of order at least `h`, the greatest one has at least `h`
points. -/
theorem le_greatestTree_of_treeCountFrom_ne_zero {n h : ℕ} {G : SimpleGraph (Fin n)}
    (hG : treeCountFrom h G ≠ 0) : h ≤ greatestTree G := by
  rw [treeCountFrom_eq] at hG
  obtain ⟨k, hk, hpos⟩ := exists_ne_zero_of_sum_ne_zero hG
  exact ((le_max_left _ _).trans (mem_Icc.1 hk).1).trans (le_greatestTree (Nat.pos_of_ne_zero hpos))

/-- When the points that do not belong to trees are fewer than the points of the greatest tree, the
greatest tree is the greatest component. -/
theorem greatestTree_eq_greatestComponent_of_lt {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : n < treePoints G + greatestTree G) : greatestTree G = greatestComponent G := by
  refine le_antisymm ?_ (ciSup_le' fun C => ?_)
  · refine csSup_le' fun k hk => ?_
    obtain ⟨C, hC⟩ := (Set.ncard_pos (Set.toFinite _)).1 hk
    rw [← hC.1]
    exact le_ciSup (f := fun C : G.ConnectedComponent => C.supp.ncard)
      (Set.finite_range _).bddAbove C
  · by_cases hC : (G.induce C.supp).IsTree
    · exact le_greatestTree ((Set.ncard_pos (Set.toFinite _)).2 ⟨C, rfl, hC⟩)
    · have h1 : Disjoint C.supp
          {v : Fin n | (G.induce (G.connectedComponentMk v).supp).IsTree} := by
        refine Set.disjoint_left.2 fun v hv hv' => hC ?_
        rw [Set.mem_ofPred_eq, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hv] at hv'
        exact hv'
      have h2 := Set.ncard_union_eq h1
      have h3 : (C.supp ∪ {v : Fin n | (G.induce (G.connectedComponentMk v).supp).IsTree}).ncard ≤
          n := (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
      rw [treePoints] at h
      omega

end Erdos1960
