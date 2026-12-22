module

public import Erdos1960.Section8.DiagonalTerms
public import Erdos1960.Section8.FirstMoment

/-! # Section 8: the sums of (8.3) and of (8.4)

For `N = (n + λ√n)/2 + o(√n)`, the sums of (8.3) and of (8.4) have a difference that tends to `0`:
the terms of the orders `k ~ y√n` have a quotient that tends to `1`, and the others are negligible.
The sum of (8.4) tends to an integral over `y = k / √n`, which is `ϱ`. -/

@[expose] public section

namespace Erdos1960.Diagonal

open Filter Topology Finset MeasureTheory
open Real (logFalling)

/-! ### Bounds for every order -/

/-- The terms of (8.3) are not negative. -/
theorem chordTerm_nonneg (n N d k : ℕ) : 0 ≤ chordTerm n N d k := by
  unfold chordTerm
  split_ifs <;> positivity

/-- The term of the order `k` is at most `n (n - 1) ⋯ (n - k + 1) / 2k · k^{2d} p^{k+d}`, where
`p = N / binom(n, 2)`: the condition that no other diagonal belongs to the graph is left out, and
there are at most `k^{2d}` choices of the `d` diagonals. -/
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

/-- `n (n - 1) ⋯ (n - k + 1) ≤ n^k e^{1/2 - k²/2n}`. -/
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

/-- The terms of (8.4), multiplied by `√n`, as a function of `k / √n`. -/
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

/-- The terms of (8.4), multiplied by `√n`, have a bound that decreases exponentially with
`k / √n`. -/
theorem exists_sqrt_mul_expTerm_le {d : ℕ} (hd : 1 ≤ d) (l : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 0 < n → ∀ k : ℕ,
      |√(n : ℝ) * expTerm d l n k| ≤ B * Real.exp (-(k / √(n : ℝ))) := by
  obtain ⟨B, hB, hB'⟩ := exists_pow_mul_exp_le (2 * d - 1) |l|
  refine ⟨B, hB, fun n hn k => ?_⟩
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

/-! ### The orders `k ~ y√n` -/

/-- The limit of the terms of (8.4) for `k ~ y√n`, multiplied by `√n`. -/
noncomputable def expDensity (d : ℕ) (l y : ℝ) : ℝ :=
  1 / (2 ^ (d + 1) * d.factorial) * (y ^ (2 * d - 1) * Real.exp (l * y - 2 * y ^ 2))

/-- The orders `k = ⌈y√n⌉` are `~ y√n`, and lie between `4` and `n` from some `n` on. -/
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

/-- The terms of (8.4) for the orders `k = ⌈y√n⌉`. -/
theorem tendsto_sqrt_mul_expTerm {d : ℕ} (hd : 1 ≤ d) (l : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ => √(n : ℝ) * expTerm d l n ⌈y * √(n : ℝ)⌉₊) atTop
      (𝓝 (expDensity d l y)) := by
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨h1, -⟩ := ceil_sqrt hy
  have h2 : Tendsto (fun n : ℕ => (1 + l / √(n : ℝ)) ^ ⌈y * √(n : ℝ)⌉₊) atTop
      (𝓝 (Real.exp (y * l))) := by
    refine tendsto_one_add_pow_exp (hr.const_div_atTop l) ((h1.mul_const l).congr fun n => ?_)
    ring
  have h3 := (((h1.pow (2 * d - 1)).mul h2).mul ((Real.continuous_exp.tendsto _).comp
    ((h1.pow 2).const_mul 2).neg)).const_mul (1 / (2 ^ (d + 1) * (d.factorial : ℝ)))
  have h4 : 1 / (2 ^ (d + 1) * (d.factorial : ℝ)) * (y ^ (2 * d - 1) * Real.exp (y * l) *
      Real.exp (-(2 * y ^ 2))) = expDensity d l y := by
    rw [expDensity, sub_eq_add_neg, Real.exp_add, mul_comm l y]; ring
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn0
  rw [sqrt_mul_expTerm hd l hn0]
  rfl

/-- The terms of (8.3) and of (8.4) for the orders `k = ⌈y√n⌉` have a difference of smaller order
than `1/√n`, because their quotient tends to `1`. -/
theorem tendsto_sqrt_mul_sub_expTerm {N : ℕ → ℕ} {l : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2))) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ => √(n : ℝ) * (chordTerm n (N n) d ⌈y * √(n : ℝ)⌉₊ -
      expTerm d l n ⌈y * √(n : ℝ)⌉₊)) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨h1, h2⟩ := ceil_sqrt hy
  have hk : Tendsto (fun n : ℕ => ⌈y * √(n : ℝ)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (hr.const_mul_atTop hy)
  have h3 := (tendsto_chordTerm_div_expTerm hd hN hk (h1.eventually_le_const (lt_add_one y)))
  have h4 := (tendsto_sqrt_mul_expTerm hd l hy).mul (h3.sub_const 1)
  rw [sub_self, mul_zero] at h4
  refine h4.congr' ?_
  have hw : Tendsto (fun n : ℕ => 1 + l / √(n : ℝ)) atTop (𝓝 1) := by
    simpa using (hr.const_div_atTop l).const_add 1
  filter_upwards [h2, eventually_gt_atTop 0, hw.eventually_const_lt one_pos] with n hn hn0 hw
  have h5 : expTerm d l n ⌈y * √(n : ℝ)⌉₊ ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn0
    have : (0 : ℝ) < ⌈y * √(n : ℝ)⌉₊ := by exact_mod_cast (by omega : 0 < ⌈y * √(n : ℝ)⌉₊)
    have := pow_pos hw ⌈y * √(n : ℝ)⌉₊
    rw [expTerm]
    positivity
  rw [mul_assoc, mul_sub, mul_div_cancel₀ _ h5, mul_one]

/-! ### The sums of the terms -/

/-- The integral of (8.2) converges. -/
theorem integrableOn_diagonal (m : ℕ) (l : ℝ) :
    IntegrableOn (fun y : ℝ => y ^ m * Real.exp (l * y / 2 - y ^ 2 / 2)) (Set.Ioi 0) := by
  obtain ⟨B, -, hB⟩ := exists_pow_mul_exp_le m (l / 2)
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul B)
    (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_))
  have hy : 0 < y := hy
  rw [Real.norm_of_nonneg (by positivity), show l * y / 2 = l / 2 * y by ring]
  exact hB y hy.le

/-- The integral of the limits of the terms of (8.4) is `ϱ`, by the substitution `y = z / 2`. -/
theorem integral_expDensity {d : ℕ} (hd : 1 ≤ d) (l : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), expDensity d l y = diagonalMean d l := by
  have h1 := integral_comp_mul_left_Ioi
    (fun z : ℝ => z ^ (2 * d - 1) * Real.exp (l * z / 2 - z ^ 2 / 2)) 0 (two_pos)
  rw [mul_zero, smul_eq_mul] at h1
  have h2 : ∀ y : ℝ, expDensity d l y = 1 / (2 ^ (d + 1) * d.factorial) / 2 ^ (2 * d - 1) *
      ((2 * y) ^ (2 * d - 1) * Real.exp (l * (2 * y) / 2 - (2 * y) ^ 2 / 2)) := by
    intro y
    rw [expDensity, mul_pow, show l * (2 * y) / 2 - (2 * y) ^ 2 / 2 = l * y - 2 * y ^ 2 by ring]
    field_simp
  simp_rw [h2]
  rw [integral_const_mul, h1, diagonalMean, ← mul_assoc]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have h3 : (8 : ℝ) ^ (m + 1) = 2 ^ (3 * (m + 1)) := by rw [pow_mul]; norm_num
  rw [h3, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  field_simp
  ring

/-- A sum over `4 ≤ k ≤ n` as a sum over `1 ≤ k ≤ n`. -/
theorem sum_Icc_ite (F : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Icc 1 n, (if 4 ≤ k ∧ k ≤ n then F k else 0) = ∑ k ∈ Icc 4 n, F k := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [mem_filter, mem_Icc]
  omega

/-- The sums of (8.3) and of (8.4) have a difference that tends to `0`. The terms of the orders
`k ~ y√n` have a quotient that tends to `1`, and the terms of both sums, multiplied by `√n`, have a
bound that decreases exponentially with `k / √n`, so that the terms of the orders that are not
of the order of magnitude of `√n` are negligible. -/
theorem tendsto_sum_chordTerm_sub {N : ℕ → ℕ} {l : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hN : Tendsto (fun n => ((N n : ℝ) - n / 2) / √n) atTop (𝓝 (l / 2))) :
    Tendsto (fun n => ∑ k ∈ Icc 4 n, chordTerm n (N n) d k - ∑ k ∈ Icc 4 n, expTerm d l n k) atTop
      (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨B, hB, hB'⟩ := exists_sqrt_mul_chordTerm_le hd hN
  obtain ⟨C, hC, hC'⟩ := exists_sqrt_mul_expTerm_le hd l
  simp_rw [← sum_sub_distrib, ← sum_Icc_ite]
  have key := tendsto_sum_of_scaling (f := fun _ => 0) (B := B + C) (F := fun n k =>
    if 4 ≤ k ∧ k ≤ n then chordTerm n (N n) d k - expTerm d l n k else 0) hr
    (fun n k h => ite_eq_right fun h' => by omega) ?_ fun y hy => ?_
  · simpa only [integral_zero] using key
  · filter_upwards [hB', eventually_gt_atTop 0] with n hn hn0 k hk
    split_ifs with h
    · rw [mul_sub, add_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ (hC' n hn0 k))
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (chordTerm_nonneg _ _ _ _))]
      exact hn k (by omega) h.2
    · rw [mul_zero, abs_zero]; positivity
  · refine (tendsto_sqrt_mul_sub_expTerm hd hN hy).congr' ?_
    filter_upwards [(ceil_sqrt hy).2] with n hn
    rw [ite_eq_left hn]

/-- The limit of the sum in (8.4) is the integral of the limits of its terms, which is `ϱ`. -/
theorem tendsto_sum_expTerm {d : ℕ} (hd : 1 ≤ d) (l : ℝ) :
    Tendsto (fun n => ∑ k ∈ Icc 4 n, expTerm d l n k) atTop (𝓝 (diagonalMean d l)) := by
  have hr : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨B, hB, hB'⟩ := exists_sqrt_mul_expTerm_le hd l
  rw [← integral_expDensity hd l]
  simp_rw [← sum_Icc_ite]
  refine tendsto_sum_of_scaling (B := B) hr (fun n k h => ite_eq_right fun h' => by omega) ?_
    fun y hy => ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn k hk
    split_ifs with h
    · exact hB' n hn k
    · rw [mul_zero, abs_zero]; positivity
  · refine (tendsto_sqrt_mul_expTerm hd l hy).congr' ?_
    filter_upwards [(ceil_sqrt hy).2] with n hn
    rw [ite_eq_left hn]

end Erdos1960.Diagonal
