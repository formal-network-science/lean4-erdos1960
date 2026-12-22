module

public import Erdos1960.Section7.Critical
public import Erdos1960.Section7.CriticalMoment
public import Erdos1960.Section7.LimitLaw
public import Erdos1960.Section7.Theorem7a
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Section 7: the greatest tree when `N ~ n/2`

The greatest isolated tree has a number of points of the order of magnitude `n^{2/3}`. The number of
isolated trees of order at least `μ n^{2/3}` has a limit distribution, given by its binomial
moments. It is not a Poisson distribution, because the presence of one tree of this size changes the
probability of another one. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics MeasureTheory

variable {N : ℕ → ℕ}

/-- **(7.13)** (`eq:7.13:equality`), the equality. The exact mean value of the number of isolated
trees of order `k`. -/
theorem equation7_13_eq {n N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N + 1) :
    mean n N (fun G => (treeCount k G : ℝ)) =
      n.choose k * (k : ℝ) ^ (k - 2) * ((n - k).choose 2).choose (N + 1 - k) /
        (n.choose 2).choose N := by
  rw [mean_treeCount hk, isoProb, ite_eq_left (by omega : k - 1 ≤ N),
    show N - (k - 1) = N + 1 - k by omega, mul_div_assoc]

/-- **(7.13)** (`eq:7.13`). `M(τ_k) ~ (n k^{k-2} e^{-k} / k!) e^{-k³/6n²}` for `N ~ n/2` and
`k = o(n^{3/4})`. With `ε = 2N/n - 1`, it is assumed that `ε (ε - k/n) k` tends to `0`, which the
formula needs; the paper assumes only `N ~ n/2`. -/
theorem equation7_13 {k : ℕ → ℕ} (hk1 : ∀ᶠ n in atTop, 1 ≤ k n)
    (hk : (fun n => (k n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ))
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2)))
    (h : Tendsto (fun n => (2 * N n / n - 1 : ℝ) * (2 * N n / n - 1 - k n / n) * k n) atTop (𝓝 0)) :
    (fun n => mean n (N n) fun G => (treeCount (k n) G : ℝ)) ~[atTop] fun n =>
      n * (k n : ℝ) ^ (k n - 2) * Real.exp (-(k n : ℝ)) / (k n).factorial *
        Real.exp (-(k n : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2)) := by
  obtain ⟨C, hC, h₁⟩ := tupleMean_eq (a := 1 / 4) (by norm_num) (by norm_num) 1 1 le_rfl
  have hn0 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n := by
    filter_upwards [eventually_gt_atTop 0] with n hn using by exact_mod_cast hn
  have hc2 : Tendsto (fun n => 2 * ((N n : ℝ) / n)) atTop (𝓝 1) := by
    have := hN.const_mul 2
    norm_num at this
    exact this
  -- `k⁴/n³` and `k/n` tend to `0`
  have hk4 : Tendsto (fun n => (k n : ℝ) ^ 4 / (n : ℝ) ^ 3) atTop (𝓝 0) := by
    have h2 := (hk.tendsto_div_nhds_zero).pow 4
    rw [zero_pow (by norm_num)] at h2
    refine h2.congr' ?_
    filter_upwards [hn0] with n hn
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)), ← Real.rpow_mul hn.le]
    norm_num
  have hk1' : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 0) := by
    have h2 : (fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      calc (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
        _ = n := Real.rpow_one _
    exact (hk.trans_isBigO h2).tendsto_div_nhds_zero
  -- the bound of the exponent
  have hbound : Tendsto (fun n => 10 * |(2 * ((N n : ℝ) / n) - 1) *
      (2 * ((N n : ℝ) / n) - 1 - k n / n) * k n| + 30 * ((k n : ℝ) ^ 4 / (n : ℝ) ^ 3) +
        C * ((k n : ℝ) / n + (k n : ℝ) ^ 4 / (n : ℝ) ^ 3)) atTop (𝓝 0) := by
    have h2 := (((h.abs).const_mul 10).add (hk4.const_mul 30)).add ((hk1'.add hk4).const_mul C)
    rw [abs_zero, show (10 : ℝ) * 0 + 30 * 0 + C * (0 + 0) = 0 by ring] at h2
    simpa only [mul_div_assoc] using h2
  set M : ℕ → ℝ := fun n => mean n (N n) fun G => (treeCount (k n) G : ℝ) with hM
  set R : ℕ → ℝ := fun n => n * (k n : ℝ) ^ (k n - 2) * Real.exp (-(k n : ℝ)) /
    (k n).factorial * Real.exp (-(k n : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2)) with hR
  have hRw : ∀ n, R n = n * treeWeight (k n) * Real.exp (-(k n : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2)) :=
    fun n => by rw [hR, treeWeight]; ring
  have hRpos : ∀ᶠ n in atTop, 0 < R n := by
    filter_upwards [hn0, hk1] with n hn hkn
    have := (by positivity : (0 : ℝ) < Real.exp (-1) / (k n : ℝ) ^ (5 / 2 : ℝ)).trans_le
      (le_treeWeight hkn)
    rw [hRw]
    positivity
  -- the logarithm of the quotient
  have key : ∀ᶠ n in atTop, ∃ x : ℝ, |x| ≤ 10 * |(2 * ((N n : ℝ) / n) - 1) *
      (2 * ((N n : ℝ) / n) - 1 - k n / n) * k n| + 30 * ((k n : ℝ) ^ 4 / (n : ℝ) ^ 3) +
        C * ((k n : ℝ) / n + (k n : ℝ) ^ 4 / (n : ℝ) ^ 3) ∧
      M n = 1 / (2 * ((N n : ℝ) / n)) * Real.exp x * R n := by
    filter_upwards [hn0, hk1, eventually_ge_atTop 32,
      hc2.eventually (Icc_mem_nhds (by norm_num : (17 / 18 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 19 / 18)),
      hk1'.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with n hn hkn hn32 hc hkn'
    have hn32' : (32 : ℝ) ≤ n := by exact_mod_cast hn32
    have hNn : (N n : ℝ) ≤ n := by
      have : (N n : ℝ) / n ≤ 1 := by linarith [hc.2]
      rwa [div_le_one hn] at this
    have haN : 1 / 4 * (n : ℝ) ≤ N n := by
      have : 1 / 4 ≤ (N n / n : ℝ) := by linarith [hc.1]
      rwa [le_div_iff₀ hn] at this
    have h32 : 32 * N n ≤ n ^ 2 := by
      have : N n ≤ n := by exact_mod_cast hNn
      nlinarith
    rw [div_le_iff₀ hn] at hkn'
    obtain ⟨t, ht, e⟩ := h₁ n (N n) (fun _ => k n) (fun _ => hkn) haN (by linarith) h32
      (by simp; linarith)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Finset.prod_singleton] at ht e
    have h2 := abs_exponent_add_le_of_lt (c := N n / n) (n := n) (v := k n)
      (abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩) hn (k n).cast_nonneg (by linarith)
    refine ⟨_, (abs_add_le _ _).trans (add_le_add h2 ht), ?_⟩
    rw [hM, hRw]
    simp only
    rw [mean_treeCount_eq_tupleMean hkn, e]
    rw [show ∀ x y z w : ℝ, 1 / x * Real.exp y * (z * w * Real.exp (-(k n : ℝ) ^ 3 /
      (6 * (n : ℝ) ^ 2))) = z / x * w * Real.exp (y + -(k n : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2)) from
        fun x y z w => by rw [Real.exp_add]; ring]
    congr 2
    ring
  have hexp : Tendsto (fun n => M n / R n * (2 * ((N n : ℝ) / n))) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n => Real.log (M n / R n * (2 * ((N n : ℝ) / n)))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hbound
      filter_upwards [key, hRpos, hc2.eventually (lt_mem_nhds one_pos)] with n ⟨x, hx, e⟩ hRn hcn
      have : M n / R n * (2 * ((N n : ℝ) / n)) = Real.exp x := by
        rw [e]
        generalize 2 * ((N n : ℝ) / n) = y at hcn ⊢
        field_simp
      rw [this, Real.log_exp]
      exact hx
    have h3 := (Real.continuous_exp.tendsto 0).comp h2
    rw [Real.exp_zero] at h3
    refine h3.congr' ?_
    filter_upwards [key, hRpos, hc2.eventually (lt_mem_nhds one_pos)] with n ⟨x, hx, e⟩ hRn hcn
    have : M n / R n * (2 * ((N n : ℝ) / n)) = Real.exp x := by
      rw [e]
      generalize 2 * ((N n : ℝ) / n) = y at hcn ⊢
      field_simp
    simp only [Function.comp_apply, this, Real.log_exp]
  refine (isEquivalent_iff_tendsto_one ?_).2 ?_
  · filter_upwards [hRpos] with n hn using hn.ne'
  · have h2 := hexp.div hc2 one_ne_zero
    rw [div_one] at h2
    refine h2.congr' ?_
    filter_upwards [hc2.eventually (lt_mem_nhds one_pos)] with n hcn
    rw [Pi.div_apply, Pi.div_apply, mul_div_cancel_right₀ _ hcn.ne']

/-- **(7.14)** (`eq:7.14:sum`), the sum.

Departure from the paper: the paper derives it from (7.13), which holds only for `k = o(n^{3/4})`,
and for `N ~ n/2` only when `N` is near enough to `n/2` (`equation7_13`), while the sum contains all
the orders up to `n`. Here every term is bounded by
`M(τ_k) = O(n k^{-5/2})` (`mean_treeCount_le`), and the sum of `n k^{-5/2}` over
`k ≥ n^{2/3} ω_n` is `O(ω_n^{-3/2})`. -/
theorem equation7_14_sum (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    (fun n : ℕ => ∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) * ω n ≤ k),
      mean n (N n) fun G => (treeCount k G : ℝ)) =O[atTop] fun n => 1 / √(ω n) := by
  obtain ⟨C, hC, h1⟩ := mean_treeCount_le
  refine IsBigO.of_bound (C * (5 / 3)) ?_
  filter_upwards [eventually_ge_atTop 3, hω.eventually_ge_atTop 1,
    hN.eventually (ge_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hω1 hNn
  have hn0 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hω0 : 0 < ω n := by linarith
  have hNc : N n ≤ n.choose 2 := by
    rw [div_le_one (by linarith)] at hNn
    have : (N n : ℝ) ≤ n.choose 2 := by rw [Nat.cast_choose_two]; nlinarith
    exact_mod_cast this
  set u : ℝ := (n : ℝ) ^ (2 / 3 : ℝ) * ω n with hu
  have hu1 : 1 ≤ u := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by linarith) (by norm_num)) hω1
  set s := (Finset.Icc 1 n).filter (fun k : ℕ => u ≤ k) with hs
  have hceil : u ≤ ⌈u⌉₊ := Nat.le_ceil u
  have hh : 1 ≤ ⌈u⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have h2 := sum_rpow_neg_le (p := 3 / 2) (by norm_num) hh s
    fun k hk => Nat.ceil_le.2 (Finset.mem_filter.1 hk).2
  have hupow : u ^ (3 / 2 : ℝ) = n * ω n ^ (3 / 2 : ℝ) := by
    rw [hu, Real.mul_rpow (by positivity) hω0.le, ← Real.rpow_mul (by linarith)]; norm_num
  have hsum0 : 0 ≤ ∑ k ∈ s, mean n (N n) fun G => (treeCount k G : ℝ) :=
    Finset.sum_nonneg fun k _ => mean_nonneg fun _ _ => Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hsum0, Real.norm_of_nonneg (by positivity)]
  calc ∑ k ∈ s, mean n (N n) (fun G => (treeCount k G : ℝ))
      ≤ ∑ k ∈ s, C * n * (1 / (k : ℝ) ^ (3 / 2 + 1 : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => (h1 n (N n) k
          (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1 hNc).trans (le_of_eq ?_)
        rw [show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num]
        ring
    _ = C * n * ∑ k ∈ s, 1 / (k : ℝ) ^ (3 / 2 + 1 : ℝ) := by rw [Finset.mul_sum]
    _ ≤ C * n * ((1 + 1 / (3 / 2)) * (1 / (⌈u⌉₊ : ℝ) ^ (3 / 2 : ℝ))) := by gcongr
    _ ≤ C * n * ((1 + 1 / (3 / 2)) * (1 / u ^ (3 / 2 : ℝ))) := by gcongr
    _ = C * (5 / 3) * (1 / ω n ^ (3 / 2 : ℝ)) := by rw [hupow]; field_simp; norm_num
    _ ≤ C * (5 / 3) * (1 / √(ω n)) := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
          (Real.rpow_le_rpow_of_exponent_le hω1 (by norm_num))) (by positivity)

/-- **(7.14)** (`eq:7.14`), the probability. -/
theorem equation7_14 (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    (fun n => prob n (N n) fun G => (n : ℝ) ^ (2 / 3 : ℝ) * ω n ≤ greatestTree G) =O[atTop]
      fun n => 1 / √(ω n) := by
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) (equation7_14_sum hN hω)
  filter_upwards [eventually_gt_atTop 0, hω.eventually_gt_atTop 0] with n hn hω0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := equation7_4 (n := n) (N := N n) ((n : ℝ) ^ (2 / 3 : ℝ) * ω n) (by positivity)
  rw [one_mul, Real.norm_of_nonneg (prob_nonneg _), Real.norm_of_nonneg ((prob_nonneg _).trans h)]
  exact h

/-- **Theorem 7c** (`thm:7c:upper`), (7.11). If `N ~ n/2`, and `Δ_{n,N}` denotes the number of
points of the greatest isolated tree, then for any sequence `ω_n` tending to infinity the
probability of `Δ_{n,N} ≥ n^{2/3} ω_n` tends to `0`. -/
theorem theorem7c_upper (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => (n : ℝ) ^ (2 / 3 : ℝ) * ω n ≤ greatestTree G) atTop
      (𝓝 0) := by
  refine (equation7_14 hN hω).trans_tendsto ?_
  simp_rw [one_div]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hω)

/-- The order `h = ⌈n^{2/3} / ω⌉` against `n^{2/3} / ω`, for `1 ≤ ω ≤ n^{2/3}`. -/
private theorem order_bounds {n : ℕ} {w : ℝ} (hn : 1 ≤ n) (hw1 : 1 ≤ w)
    (hw2 : w ≤ (n : ℝ) ^ (2 / 3 : ℝ)) :
    1 ≤ ⌈(n : ℝ) ^ (2 / 3 : ℝ) / w⌉₊ ∧
      (⌈(n : ℝ) ^ (2 / 3 : ℝ) / w⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) ∧
      w ^ (3 / 2 : ℝ) / 2 ^ (3 / 2 : ℝ) ≤
        n / (⌈(n : ℝ) ^ (2 / 3 : ℝ) / w⌉₊ : ℝ) ^ (3 / 2 : ℝ) ∧
      n / (⌈(n : ℝ) ^ (2 / 3 : ℝ) / w⌉₊ : ℝ) ^ (3 / 2 : ℝ) ≤ w ^ (3 / 2 : ℝ) ∧
      (n : ℝ) ^ (2 / 3 : ℝ) / ⌈(n : ℝ) ^ (2 / 3 : ℝ) / w⌉₊ ≤ w ^ (3 / 2 : ℝ) ∧
      n / (⌈(n : ℝ) ^ (2 / 3 : ℝ) / w⌉₊ : ℝ) ^ 2 ≤ w ^ (3 / 2 : ℝ) := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw0 : 0 < w := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = (n : ℝ) ^ (2 / 3 : ℝ) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hmn : m ^ (3 / 2 : ℝ) = n := by rw [hm, ← Real.rpow_mul (by linarith)]; norm_num
  rw [← hm] at hw2 ⊢
  obtain ⟨u, hu⟩ : ∃ u, u = m / w := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu, one_le_div hw0]; exact hw2
  have hum : u ≤ m := by rw [hu]; exact div_le_self hm0.le hw1
  rw [← hu]
  obtain ⟨h, hh⟩ : ∃ h, h = ⌈u⌉₊ := ⟨_, rfl⟩
  have h1 : u ≤ h := by rw [hh]; exact Nat.le_ceil u
  have h2 : (h : ℝ) ≤ 2 * u := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ u)
    rw [← hh] at this; linarith
  rw [← hh]
  have hu0 : 0 < u := by linarith
  have hh0 : (0 : ℝ) < h := by linarith
  have e1 : (n : ℝ) / u ^ (3 / 2 : ℝ) = w ^ (3 / 2 : ℝ) := by
    rw [hu, Real.div_rpow hm0.le hw0.le, hmn]; field_simp
  have e2 : w = w ^ (1 : ℝ) := (Real.rpow_one w).symm
  refine ⟨by rw [hh]; exact Nat.one_le_ceil_iff.2 hu0, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [← e1, div_div, ← Real.mul_rpow hu0.le (by norm_num)]
    gcongr
    linarith
  · rw [← e1]; gcongr
  · calc m / (h : ℝ) ≤ m / u := by gcongr
      _ = w := by rw [hu]; field_simp
      _ = w ^ (1 : ℝ) := e2
      _ ≤ w ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hw1 (by norm_num)
  · have e3 : (u : ℝ) ^ 2 = u ^ (3 / 2 : ℝ) * u ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hu0, ← Real.rpow_natCast]; norm_num
    calc (n : ℝ) / (h : ℝ) ^ 2 ≤ n / u ^ 2 := by gcongr
      _ = n / u ^ (3 / 2 : ℝ) / u ^ (1 / 2 : ℝ) := by rw [e3, div_div]
      _ ≤ n / u ^ (3 / 2 : ℝ) := by
          refine div_le_self (by positivity) (Real.one_le_rpow hu1 (by norm_num))
      _ = _ := e1

/-- **Section 7** (`thm:7c:moments`). The mean value and the variance of the number of isolated
trees of order at least `n^{2/3} / ω_n`, for `ω_n ≤ n^{2/3}`. The paper states the two bounds
without a proof. The covariances of the numbers of trees of two orders are estimated from an upper
bound of the quotient of the mean number of pairs and the product of the two mean numbers
(`variance_treeCountFrom_le`). -/
theorem mean_variance_treeCountFrom
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) (hω' : ∀ᶠ n in atTop, ω n ≤ (n : ℝ) ^ (2 / 3 : ℝ)) :
    (∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, A * ω n ^ (3 / 2 : ℝ) ≤
        mean n (N n) fun G => (treeCountFrom ⌈(n : ℝ) ^ (2 / 3 : ℝ) / ω n⌉₊ G : ℝ)) ∧
      (fun n => variance n (N n) fun G =>
        (treeCountFrom ⌈(n : ℝ) ^ (2 / 3 : ℝ) / ω n⌉₊ G : ℝ)) =O[atTop]
          fun n => ω n ^ (3 / 2 : ℝ) := by
  obtain ⟨K, hK, hK'⟩ := hN.exists_nonneg
  rw [isBigOWith_iff] at hK'
  have hKN : ∀ᶠ n : ℕ in atTop, |(N n : ℝ) - n / 2| ≤ K * (n : ℝ) ^ (2 / 3 : ℝ) := by
    filter_upwards [hK'] with n hn
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
  constructor
  · obtain ⟨A, hA, n₀, h⟩ := le_mean_treeCountFrom_critical hK (D := 2) (by norm_num)
    refine ⟨A / 2 ^ (3 / 2 : ℝ), by positivity, ?_⟩
    filter_upwards [hKN, hω', hω.eventually_ge_atTop 1, eventually_ge_atTop (max n₀ 1)]
      with n h1 h2 h3 h4
    obtain ⟨b1, b2, b3, -⟩ := order_bounds ((le_max_right _ _).trans h4) h3 h2
    refine le_trans ?_ (h n (N n) _ ((le_max_left _ _).trans h4) b1 h1 b2)
    rw [div_mul_eq_mul_div, mul_div_assoc]
    gcongr
  · obtain ⟨C, hC, n₀, h⟩ := variance_treeCountFrom_le hK
    refine IsBigO.of_bound (C * 3) ?_
    filter_upwards [hKN, hω', hω.eventually_ge_atTop 1, eventually_ge_atTop (max n₀ 1)]
      with n h1 h2 h3 h4
    obtain ⟨b1, -, -, b4, b5, b6⟩ := order_bounds ((le_max_right _ _).trans h4) h3 h2
    have hω0 : 0 ≤ ω n := by linarith
    rw [Real.norm_of_nonneg (variance_nonneg _), Real.norm_of_nonneg (by positivity)]
    refine (h n (N n) _ ((le_max_left _ _).trans h4) b1 h1).trans ?_
    rw [mul_assoc]
    gcongr
    linarith

/-- **Theorem 7c** (`thm:7c:lower`), (7.12). If `N = n/2 + O(n^{2/3})`, then for any sequence `ω_n`
tending to infinity the probability of `Δ_{n,N} ≥ n^{2/3} / ω_n` tends to `1`. The paper assumes
only `N ~ n/2`. -/
theorem theorem7c_lower
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => (n : ℝ) ^ (2 / 3 : ℝ) / ω n ≤ greatestTree G) atTop
      (𝓝 1) := by
  -- the assertion for `min ω_n n^{2/3}` is stronger
  have hn23 : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  set w : ℕ → ℝ := fun n => min (ω n) ((n : ℝ) ^ (2 / 3 : ℝ)) with hw
  have hw1 : Tendsto w atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [hω.eventually_ge_atTop b, hn23.eventually_ge_atTop b] with n h1 h2
    exact le_min h1 h2
  obtain ⟨⟨A, hA, hmean⟩, hvar⟩ := mean_variance_treeCountFrom hN hw1
    (Eventually.of_forall fun n => min_le_right _ _)
  obtain ⟨C, hC, hvar'⟩ := hvar.exists_nonneg
  rw [isBigOWith_iff] at hvar'
  obtain ⟨K, hK, hK'⟩ := hN.exists_nonneg
  rw [isBigOWith_iff] at hK'
  obtain ⟨n₀, hn₀⟩ := eventually_window K (η := 1) one_pos
  have hlim : Tendsto (fun n => C / A ^ 2 * (w n ^ (3 / 2 : ℝ))⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop
      (by norm_num : (0 : ℝ) < 3 / 2)).comp hw1)).const_mul (C / A ^ 2)
    rwa [mul_zero] at this
  -- the inequality of Chebyshev
  have hP : ∀ᶠ n in atTop, 1 - C / A ^ 2 * (w n ^ (3 / 2 : ℝ))⁻¹ ≤
      prob n (N n) fun G => (n : ℝ) ^ (2 / 3 : ℝ) / ω n ≤ greatestTree G := by
    filter_upwards [hmean, hvar', hK', hw1.eventually_ge_atTop 1, eventually_ge_atTop n₀]
      with n h1 h2 h3 h4 h5
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h3
    obtain ⟨hn1, -, -, hNc, -⟩ := hn₀ n (N n) h5 h3
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hw0 : 0 < w n := by linarith
    set W : ℝ := w n ^ (3 / 2 : ℝ) with hW
    have hW0 : 0 < W := by positivity
    rw [Real.norm_of_nonneg (variance_nonneg _), Real.norm_of_nonneg hW0.le] at h2
    set h := ⌈(n : ℝ) ^ (2 / 3 : ℝ) / w n⌉₊ with hh
    have hM : 0 < mean n (N n) fun G => (treeCountFrom h G : ℝ) := lt_of_lt_of_le (by positivity) h1
    have h6 := prob_eq_zero_le (n := n) (N := N n) (fun G => treeCountFrom h G) hM
    have h7 : prob n (N n) (fun G => ¬ (n : ℝ) ^ (2 / 3 : ℝ) / ω n ≤ greatestTree G) ≤
        prob n (N n) fun G => treeCountFrom h G = 0 := by
      refine prob_mono fun G _ hG => ?_
      by_contra h0
      refine hG ?_
      have h8 : (h : ℝ) ≤ greatestTree G := by
        exact_mod_cast le_greatestTree_of_treeCountFrom_ne_zero h0
      refine le_trans ?_ ((Nat.le_ceil _).trans h8)
      have : w n ≤ ω n := min_le_left _ _
      gcongr
    rw [prob_not hNc] at h7
    have h9 : variance n (N n) (fun G => (treeCountFrom h G : ℝ)) /
        mean n (N n) (fun G => (treeCountFrom h G : ℝ)) ^ 2 ≤ C / A ^ 2 * W⁻¹ := by
      calc _ ≤ C * W / (A * W) ^ 2 := by gcongr
        _ = _ := by field_simp
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds hP
    (Eventually.of_forall fun n => prob_le_one _)
  simpa using hlim.const_sub 1

/-- **(7.16)** (`eq:7.16`). The limit of the mean value of the number of isolated trees of order at
least `μ n^{2/3}` is `(1 / 3√(12π)) ∫ e^{-x} x^{-3/2} dx`, over `x ≥ μ³/6`. The paper prints it
without the factor `1/3`. -/
theorem criticalMoment_one {μ : ℝ} (hμ : 0 < μ) :
    criticalMoment 1 μ = 1 / (3 * √(12 * Real.pi)) *
      ∫ y in Set.Ici (μ ^ 3 / 6), Real.exp (-y) / y ^ (3 / 2 : ℝ) := by
  rw [criticalMoment_one_eq, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  -- the substitution `u = x³ / 6`
  set g : ℝ → ℝ := fun u => Real.exp (-u) / u ^ (3 / 2 : ℝ) with hg
  have h6 : (0 : ℝ) < 6 ^ (3 / 2 : ℝ) := by positivity
  have hpow : ∀ x : ℝ, 0 < x → g (x ^ 3 / 6) * (x ^ 2 / 2) =
      6 ^ (3 / 2 : ℝ) / 2 * (x ^ (-(5 / 2) : ℝ) * Real.exp (-x ^ 3 / 6)) := fun x hx => by
    have e1 : (x ^ 3 / 6) ^ (3 / 2 : ℝ) = x ^ 2 * x ^ (5 / 2 : ℝ) / 6 ^ (3 / 2 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast x 3,
        ← Real.rpow_mul hx.le, ← Real.rpow_natCast x 2, ← Real.rpow_add hx]
      norm_num
    rw [hg]
    simp only
    rw [e1, Real.rpow_neg hx.le, show -(x ^ 3 / 6) = -x ^ 3 / 6 by ring]
    have : x ^ (5 / 2 : ℝ) ≠ 0 := by positivity
    field_simp
  have hgi : IntegrableOn g (Set.Ici (μ ^ 3 / 6)) := by
    have hμ3 : 0 < μ ^ 3 / 6 := by positivity
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num) hμ3)
      (Measurable.aestronglyMeasurable (by rw [hg]; fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := hμ3.trans hx
    rw [hg, Real.norm_of_nonneg (by positivity), Real.rpow_neg hx0.le, div_eq_mul_inv]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [Real.exp_le_one_iff]; linarith
  have himg : (fun x : ℝ => x ^ 3 / 6) '' Set.Ici μ ⊆ Set.Ici (μ ^ 3 / 6) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : μ ≤ x := hx
    show μ ^ 3 / 6 ≤ x ^ 3 / 6
    gcongr
  have hsub : ∫ x in Set.Ioi μ, g (x ^ 3 / 6) * (x ^ 2 / 2) =
      ∫ u in Set.Ioi (μ ^ 3 / 6), g u := integral_comp_mul_deriv_Ioi (f := fun x : ℝ => x ^ 3 / 6)
    (f' := fun x : ℝ => x ^ 2 / 2) (g := g) (a := μ) (by fun_prop)
    ((tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num))
    (fun x _ => by
      have := ((hasDerivAt_pow 3 x).div_const 6).hasDerivWithinAt (s := Set.Ioi x)
      convert this using 1
      norm_num; ring)
    (by
      refine ContinuousOn.mono (s := Set.Ici (μ ^ 3 / 6)) ?_
        ((Set.image_mono Set.Ioi_subset_Ici_self).trans himg)
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
      exact ((Real.continuous_exp.comp continuous_neg).continuousAt.div
        (Real.continuousAt_rpow_const _ _ (Or.inl hu0.ne')) (by positivity)).continuousWithinAt)
    (hgi.mono_set himg)
    (by
      have h1 : IntegrableOn (fun x : ℝ => 6 ^ (3 / 2 : ℝ) / 2 *
          (x ^ (-(5 / 2) : ℝ) * Real.exp (-x ^ 3 / 6))) (Set.Ici μ) := by
        refine Integrable.const_mul ?_ _
        rw [← IntegrableOn, integrableOn_Ici_iff_integrableOn_Ioi]
        refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -(5 / 2)) (by norm_num) hμ)
          (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
        have hx0 : 0 < x := hμ.trans hx
        rw [Real.norm_of_nonneg (by positivity)]
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [Real.exp_le_one_iff]
        have : 0 ≤ x ^ 3 := by positivity
        linarith
      exact h1.congr_fun (fun x hx => (hpow x (hμ.trans_le hx)).symm) measurableSet_Ici)
  rw [← hsub, setIntegral_congr_fun measurableSet_Ioi fun x hx => hpow x (hμ.trans hx),
    integral_const_mul]
  have e2 : ∀ x : ℝ, x ^ (-(5 / 2) : ℝ) / √(2 * Real.pi) * Real.exp (-x ^ 3 / 6) =
      1 / √(2 * Real.pi) * (x ^ (-(5 / 2) : ℝ) * Real.exp (-x ^ 3 / 6)) := fun x => by ring
  simp_rw [e2]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  have e3 : (6 : ℝ) ^ (3 / 2 : ℝ) = 6 * √6 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have e4 : √(12 * Real.pi) = √6 * √(2 * Real.pi) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  rw [e3, e4]
  field_simp
  norm_num

/-- **Theorem 7d** (`thm:7d`). Let `τ(μ)` denote the number of isolated trees of order at least
`μ n^{2/3}` contained in `Γ_{n,N(n)}`, where `μ > 0` and `N(n) = n/2 + o(n^{2/3})`. The distribution
of `τ(μ)` tends to the law with the binomial moments
`(1/r!) ∫ ∏ (x_i^{-5/2} / √(2π)) exp(-(x_1 + … + x_r)³ / 6)`. The paper assumes only `N ~ n/2`, and
asserts a Poisson distribution, which this law is not.

Departure from the paper: the paper refers to Lemma 1, where the binomial moments converge to those
of a Poisson law uniformly in `r`. Here each of them converges, by dominated convergence of the sums
over the orders of `r` trees, and the limits decrease fast enough to determine the limit law
(`tendsto_prob_of_binomialMoments`). -/
theorem theorem7d {μ : ℝ} (hμ : 0 < μ)
    (hN : (fun n => (N n : ℝ) - n / 2) =o[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => treeCountFrom ⌈μ * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ G = j) atTop
      (𝓝 (criticalLaw μ j)) :=
  tendsto_prob_of_binomialMoments
    (fun n G => treeCountFrom ⌈μ * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ G) (b := fun r => criticalMoment r μ)
    (fun r => tendsto_mean_choose_treeCountFrom_aux hμ hN r) j
    (summable_choose_mul_criticalMoment hμ j)

/-- **Theorem 7d** (`thm:7d:moments`). The binomial moments of `τ(μ)`. -/
theorem tendsto_mean_choose_treeCountFrom {μ : ℝ} (hμ : 0 < μ)
    (hN : (fun n => (N n : ℝ) - n / 2) =o[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) (r : ℕ) :
    Tendsto (fun n => mean n (N n) fun G =>
      ((treeCountFrom ⌈μ * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ G).choose r : ℝ)) atTop
      (𝓝 (criticalMoment r μ)) :=
  tendsto_mean_choose_treeCountFrom_aux hμ hN r

/-- **Theorem 7d** (`thm:7d:not-poisson`). The limit distribution of `τ(μ)` is not a Poisson
distribution. The binomial moments `b_r = a^r / r!` of a Poisson law have `2 b_2 = b_1²`, and here
`2 b_2 < b_1²`, because `(x_1 + x_2)³ > x_1³ + x_2³`. -/
theorem criticalLaw_not_poisson {μ : ℝ} (hμ : 0 < μ) :
    ¬ ∃ a : ℝ, ∀ j : ℕ, criticalLaw μ j = a ^ j * Real.exp (-a) / j.factorial := by
  rintro ⟨a, ha⟩
  have h1 := criticalMoment_eq_of_poisson hμ ha 1
  have h2 := criticalMoment_eq_of_poisson hμ ha 2
  have h3 := two_mul_criticalMoment_two_lt hμ
  rw [h1, h2, Nat.factorial_two, Nat.factorial_one, Nat.cast_ofNat, Nat.cast_one] at h3
  have h4 : (a ^ 1 / 1) ^ 2 = 2 * (a ^ 2 / 2) := by ring
  linarith

end Erdos1960
