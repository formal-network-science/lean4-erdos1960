module

public import Erdos1960.Defs
public import GraphEnumeration.TreeFunction.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Section 4: the series of `x(c)`

The terms `k^{k-1} (2c e^{-2c})^k / k!` of the series (4.5) are at most `k^{-3/2} (2c e^{1-2c})^k`,
by Stirling's formula, and `2c e^{1-2c}` is at most `1`, with equality only for `c = 1/2`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset

/-- `k^k / k! ≤ e^k / √k`, by Stirling's formula. -/
theorem pow_self_div_factorial_le {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k / √k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := Stirling.le_factorial_stirling k
  have h2 : √(k : ℝ) * (k / Real.exp 1) ^ k ≤ k.factorial := by
    refine le_trans ?_ h1
    gcongr
    nlinarith [Real.two_le_pi]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (k : ℝ) ^ k * √k = Real.exp 1 ^ k * (√(k : ℝ) * (k / Real.exp 1) ^ k) := by
        rw [div_pow]; field_simp
    _ ≤ _ := by gcongr

/-- `u e^{-u} ≤ e^{-1}`. -/
theorem mul_exp_neg_le (u : ℝ) : u * Real.exp (-u) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (u - 1)
  calc u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) := by gcongr; linarith
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- `u e^{-u} < e^{-1}` for `u ≠ 1`. -/
theorem mul_exp_neg_lt {u : ℝ} (hu : u ≠ 1) : u * Real.exp (-u) < Real.exp (-1) := by
  have h := Real.add_one_lt_exp (sub_ne_zero.2 hu)
  calc u * Real.exp (-u) < Real.exp (u - 1) * Real.exp (-u) := by gcongr; linarith
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- In an interval that does not contain `1`, the function `u e^{1-u}` is at most a constant less
than `1`. -/
theorem exists_mul_exp_neg_le {a b : ℝ} (hab : b < 1 ∨ 1 < a) : ∃ ϱ : ℝ, 0 < ϱ ∧ ϱ < 1 ∧
    ∀ u : ℝ, 0 ≤ u → a ≤ u → u ≤ b → u * Real.exp (-u) ≤ ϱ * Real.exp (-1) := by
  have key : ∀ v : ℝ, 0 < v → v ≠ 1 → 0 < v * Real.exp (1 - v) ∧ v * Real.exp (1 - v) < 1 := by
    intro v hv0 hv
    refine ⟨by positivity, ?_⟩
    have h := mul_lt_mul_of_pos_right (mul_exp_neg_lt hv) (Real.exp_pos 1)
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add] at h
    simpa [add_comm, sub_eq_add_neg] using h
  have hexp : ∀ v : ℝ, v * Real.exp (1 - v) * Real.exp (-1) = v * Real.exp (-v) := by
    intro v; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rcases hab with hb | ha
  · obtain ⟨v, hv⟩ : ∃ v, v = max b (1 / 2) := ⟨_, rfl⟩
    have hv1 : v < 1 := by rw [hv]; exact max_lt hb (by norm_num)
    have hv0 : 0 < v := by rw [hv]; exact lt_max_of_lt_right (by norm_num)
    refine ⟨v * Real.exp (1 - v), (key v hv0 hv1.ne).1, (key v hv0 hv1.ne).2, ?_⟩
    intro u hu0 _ hub
    rw [hexp]
    have huv : u ≤ v := hub.trans (hv ▸ le_max_left _ _)
    exact Real.strictMonoOn_mul_exp_neg.monotoneOn ⟨hu0, huv.trans hv1.le⟩ ⟨hv0.le, hv1.le⟩ huv
  · refine ⟨a * Real.exp (1 - a), (key a (by linarith) ha.ne').1,
      (key a (by linarith) ha.ne').2, ?_⟩
    intro u _ hau _
    rw [hexp]
    exact Real.strictAntiOn_mul_exp_neg.antitoneOn (Set.mem_Ici.2 ha.le)
      (Set.mem_Ici.2 (ha.le.trans hau)) hau

/-- The terms of the series of `x(c)`. -/
theorem treeSeries_term_le {k : ℕ} (hk : 1 ≤ k) {y ϱ : ℝ} (hy : 0 ≤ y)
    (hyϱ : y ≤ ϱ * Real.exp (-1)) :
    (k : ℝ) ^ (k - 1) / k.factorial * y ^ k ≤ ϱ ^ k / (k * √k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (k : ℝ) ^ (k - 1) / k.factorial = (k : ℝ) ^ k / k.factorial / k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]; field_simp
  have hϱ : 0 ≤ ϱ := by
    by_contra h
    have : ϱ * Real.exp (-1) < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (Real.exp_pos _)
    linarith
  rw [h1]
  calc (k : ℝ) ^ k / k.factorial / k * y ^ k
      ≤ Real.exp 1 ^ k / √k / k * (ϱ * Real.exp (-1)) ^ k :=
        mul_le_mul (div_le_div_of_nonneg_right (pow_self_div_factorial_le hk) hk0.le)
          (pow_le_pow_left₀ hy hyϱ k) (by positivity) (by positivity)
    _ = (Real.exp 1 * Real.exp (-1)) ^ k * ϱ ^ k / (k * √k) := by
        rw [mul_pow, mul_pow]; field_simp
    _ = _ := by rw [← Real.exp_add]; simp

/-- The sums over `1 ≤ k ≤ n` start at `k = 1`. -/
theorem sum_Icc_one_eq (f : ℕ → ℝ) (n : ℕ) : ∑ k ∈ Icc 1 n, f k = ∑ k ∈ range n, f (k + 1) := by
  rw [range_eq_Ico, sum_Ico_add' f 0 n 1]
  rfl

/-- `∑_{k > n} k^{-3/2} ≤ 2 n^{-1/2}`. -/
theorem sum_inv_mul_sqrt_le {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∑ i ∈ range m, 1 / (((i + n + 1 : ℕ) : ℝ) * √((i + n + 1 : ℕ) : ℝ)) ≤ 2 / √n := by
  have h : ∑ i ∈ range m, 1 / (((i + n + 1 : ℕ) : ℝ) * √((i + n + 1 : ℕ) : ℝ)) ≤
      2 / √n - 2 / √((m + n : ℕ) : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      refine (add_le_add_left ih _).trans ?_
      have hmn : 0 < m + n := by omega
      have hs : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by exact_mod_cast hmn
      set s := √((m + n : ℕ) : ℝ) with hsdef
      set t := √((m + n + 1 : ℕ) : ℝ) with htdef
      have hs0 : 0 < s := Real.sqrt_pos.2 hs
      have hst : s ≤ t := Real.sqrt_le_sqrt (by push_cast; linarith)
      have ht0 : 0 < t := hs0.trans_le hst
      have hs2 : s ^ 2 = ((m + n : ℕ) : ℝ) := Real.sq_sqrt hs.le
      have ht2 : t ^ 2 = ((m + n + 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have h1 : t ^ 2 = s ^ 2 + 1 := by rw [ht2, hs2]; push_cast; ring
      rw [show m + 1 + n = m + n + 1 by ring, ← htdef, ← ht2]
      have h2 : 1 / (t ^ 2 * t) ≤ 2 / s - 2 / t := by
        rw [div_sub_div _ _ hs0.ne' ht0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : (t - s) * (t + s) = 1 := by ring_nf; linarith
        have h4 : 1 ≤ 2 * t * (t - s) := by nlinarith
        nlinarith [mul_pos ht0 ht0, mul_pos hs0 ht0]
      linarith
  refine h.trans ?_
  have : 0 ≤ 2 / √((m + n : ℕ) : ℝ) := by positivity
  linarith

/-- The terms of the series of `x(c)`, for `k = i + 1`. -/
theorem treeSeries_summable {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ Real.exp (-1)) :
    Summable fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ i / (i + 1).factorial * y ^ (i + 1) := by
  obtain ⟨u, hu, h⟩ := Real.bijOn_mul_exp_neg.surjOn (Set.mem_Icc.2 ⟨hy, hy1⟩)
  have := (Real.hasSum_treeFunction hu.1 hu.2).summable
  simp only at h
  rwa [h] at this

/-- The rest of the series after `n` terms, for `y ≤ ϱ / e`. -/
theorem treeSeries_tail_le {y ϱ : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ Real.exp (-1))
    (hyϱ : y ≤ ϱ * Real.exp (-1)) {n : ℕ} {B : ℝ}
    (hB : ∀ m, ∑ i ∈ range m, ϱ ^ (i + n + 1) /
      (((i + n + 1 : ℕ) : ℝ) * √((i + n + 1 : ℕ) : ℝ)) ≤ B) :
    (∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ i / (i + 1).factorial * y ^ (i + 1)) -
      ∑ k ∈ Icc 1 n, (k : ℝ) ^ (k - 1) / k.factorial * y ^ k ≤ B := by
  rw [sum_Icc_one_eq, sub_le_iff_le_add', ← (treeSeries_summable hy hy1).sum_add_tsum_nat_add n]
  simp only [Nat.add_sub_cancel]
  gcongr
  refine Real.tsum_le_of_sum_range_le (fun i => by positivity) fun m => ?_
  refine le_trans (sum_le_sum fun i _ => ?_) (hB m)
  have := treeSeries_term_le (k := i + n + 1) (by omega) hy hyϱ
  rwa [Nat.add_sub_cancel] at this

end Erdos1960
