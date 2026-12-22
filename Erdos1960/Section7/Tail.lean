module

public import Erdos1960.Section7.Uniform
public import Mathlib.Algebra.Order.Field.GeomSum

/-! # Section 7: the mean number of isolated trees of large order, for `c ≠ 1/2`

The sum of the mean numbers of isolated trees of the orders `k ≥ z` is at most a multiple of
`n z^{-5/2} e^{-αz}`, which gives (7.5). -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset

/-- A geometric series over orders of at least `z`. -/
theorem sum_exp_neg_le {m x z : ℝ} (hm : 0 < m) (hx : m ≤ x) (s : Finset ℕ)
    (hs : ∀ k ∈ s, z ≤ k) :
    ∑ k ∈ s, Real.exp (-(x * k)) ≤ Real.exp (-(x * z)) * (1 - Real.exp (-m))⁻¹ := by
  have hx0 : 0 < x := hm.trans_le hx
  have h1 : s ⊆ Ico ⌈z⌉₊ (s.sup id + 1) := fun k hk =>
    mem_Ico.2 ⟨Nat.ceil_le.2 (hs k hk), Nat.lt_succ_of_le (le_sup (f := id) hk)⟩
  have hr : Real.exp (-x) < 1 := by simpa using hx0
  have hm1 : Real.exp (-m) < 1 := by simpa using hm
  have hpow : ∀ k : ℕ, Real.exp (-(x * k)) = Real.exp (-x) ^ k := fun k => by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  calc ∑ k ∈ s, Real.exp (-(x * k)) = ∑ k ∈ s, Real.exp (-x) ^ k :=
        sum_congr rfl fun k _ => hpow k
    _ ≤ ∑ k ∈ Ico ⌈z⌉₊ (s.sup id + 1), Real.exp (-x) ^ k :=
        sum_le_sum_of_subset_of_nonneg h1 fun k _ _ => by positivity
    _ ≤ Real.exp (-x) ^ ⌈z⌉₊ / (1 - Real.exp (-x)) :=
        geom_sum_Ico_le_of_lt_one (Real.exp_pos _).le hr
    _ ≤ Real.exp (-(x * z)) * (1 - Real.exp (-m))⁻¹ := by
        rw [div_eq_mul_inv, ← hpow]
        have h2 : z ≤ ⌈z⌉₊ := Nat.le_ceil z
        have h3 : 0 < 1 - Real.exp (-m) := by linarith
        have h4 : 1 - Real.exp (-m) ≤ 1 - Real.exp (-x) := by
          have := Real.exp_le_exp.2 (neg_le_neg hx)
          linarith
        have h5 : Real.exp (-(x * ⌈z⌉₊)) ≤ Real.exp (-(x * z)) :=
          Real.exp_le_exp.2 (neg_le_neg (by gcongr))
        exact mul_le_mul h5 (inv_anti₀ h3 h4) (inv_nonneg.2 (h3.trans_le h4).le)
          (Real.exp_pos _).le

/-- The sum of the mean numbers of isolated trees of the orders `k ≥ z`, for `N / n` in an interval
without the point `1/2`. For `1/2 < N/n < 1` it is assumed that `z = O(√n)`. -/
theorem sum_mean_treeCount_le {a b K : ℝ} (ha : 0 < a) (hab : b < 1 / 2 ∨ 1 / 2 < a)
    (hK : 0 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ n N : ℕ, N ≤ n.choose 2 → a * n ≤ N → (N : ℝ) ≤ b * n →
      ∀ z : ℝ, 1 ≤ z → (b < 1 / 2 ∨ 1 ≤ a ∨ z ≤ K * √n) → ∀ s : Finset ℕ, (∀ k ∈ s, z ≤ k) →
        ∑ k ∈ s, mean n N (fun G => (treeCount k G : ℝ)) ≤
          C * (n * Real.exp (-(alpha (N / n) * z)) / z ^ (5 / 2 : ℝ)) := by
  obtain ⟨m, A, hm, hA, hmA⟩ := exists_alpha_bounds ha hab
  obtain ⟨C₂, ϱ, hC₂, hϱ, hϱ1, h₂⟩ := mean_treeCount_le_pow hab
  have hs0 : 0 < -Real.log ϱ := neg_pos.2 (Real.log_neg hϱ hϱ1)
  set x : ℝ := -Real.log ϱ with hx
  have hϱx : ϱ = Real.exp (-x) := by rw [hx, neg_neg, Real.exp_log hϱ]
  set K₁ : ℝ := A * K / x with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  obtain ⟨C₁, hC₁, h₁⟩ := mean_treeCount_le_rate ha hab (sq_nonneg K₁)
  have hm1 : 0 < 1 - Real.exp (-m) := by
    have : Real.exp (-m) < 1 := by simpa using hm
    linarith
  have hx1 : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < 1 := by simpa using hs0
    linarith
  refine ⟨C₁ * (1 - Real.exp (-m))⁻¹ + C₂ * (1 - Real.exp (-x))⁻¹, by positivity,
    fun n N hNc haN hNb z hz h s hs => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h3 : ∀ k ∈ s, mean 0 N (fun G => (treeCount k G : ℝ)) ≤ 0 := fun k hk => by
      have hk1 : 1 ≤ k := by exact_mod_cast hz.trans (hs k hk)
      simpa using h₂ 0 N k hk1 hNc haN hNb
    refine (sum_nonpos h3).trans ?_
    simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hα := hmA (N / n) (by rwa [le_div_iff₀ hn0]) (by rwa [div_le_iff₀ hn0])
  have hz0 : 0 < z := by linarith
  set α : ℝ := alpha (N / n) with hαdef
  -- the bound with the exact rate
  have key₁ : ∀ t ⊆ s, (∀ k ∈ t, 2 * N ≤ n ∨ n ≤ N ∨ (k : ℝ) ^ 2 ≤ K₁ ^ 2 * n) →
      ∑ k ∈ t, mean n N (fun G => (treeCount k G : ℝ)) ≤
        C₁ * (1 - Real.exp (-m))⁻¹ * (n * Real.exp (-(α * z)) / z ^ (5 / 2 : ℝ)) := by
    intro t ht h3
    calc ∑ k ∈ t, mean n N (fun G => (treeCount k G : ℝ))
        ≤ ∑ k ∈ t, C₁ * (n / z ^ (5 / 2 : ℝ)) * Real.exp (-(α * k)) := by
          refine sum_le_sum fun k hk => ?_
          have hzk := hs k (ht hk)
          refine (h₁ n N k (by exact_mod_cast hz.trans hzk) hNc haN hNb (h3 k hk)).trans ?_
          gcongr
      _ ≤ C₁ * (n / z ^ (5 / 2 : ℝ)) * (Real.exp (-(α * z)) * (1 - Real.exp (-m))⁻¹) := by
          rw [← mul_sum]
          gcongr
          exact sum_exp_neg_le hm hα.1 t fun k hk => hs k (ht hk)
      _ = _ := by ring
  have hpos : 0 ≤ n * Real.exp (-(α * z)) / z ^ (5 / 2 : ℝ) := by positivity
  have hC₂0 : 0 ≤ C₂ * (1 - Real.exp (-x))⁻¹ := by positivity
  rcases h with h | h | h
  · refine (key₁ s subset_rfl fun k _ => Or.inl ?_).trans ?_
    · have : 2 * (N : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    · rw [add_mul]
      exact le_add_of_nonneg_right (mul_nonneg hC₂0 hpos)
  · refine (key₁ s subset_rfl fun k _ => Or.inr (Or.inl ?_)).trans ?_
    · have : (n : ℝ) ≤ N := by nlinarith
      exact_mod_cast this
    · rw [add_mul]
      exact le_add_of_nonneg_right (mul_nonneg hC₂0 hpos)
  · rw [← sum_filter_add_sum_filter_not s (fun k : ℕ => (k : ℝ) ^ 2 ≤ K₁ ^ 2 * n), add_mul]
    refine add_le_add (key₁ _ (filter_subset _ _) fun k hk =>
      Or.inr (Or.inr (mem_filter.1 hk).2)) ?_
    have h4 : ∀ k ∈ s.filter (fun k : ℕ => ¬ (k : ℝ) ^ 2 ≤ K₁ ^ 2 * n), K₁ * √n ≤ k := by
      intro k hk
      refine le_of_not_ge fun h5 => (mem_filter.1 hk).2 ?_
      calc (k : ℝ) ^ 2 ≤ (K₁ * √n) ^ 2 := by gcongr
        _ = K₁ ^ 2 * n := by rw [mul_pow, Real.sq_sqrt hn0.le]
    calc ∑ k ∈ s.filter (fun k : ℕ => ¬ (k : ℝ) ^ 2 ≤ K₁ ^ 2 * n),
          mean n N (fun G => (treeCount k G : ℝ))
        ≤ ∑ k ∈ s.filter (fun k : ℕ => ¬ (k : ℝ) ^ 2 ≤ K₁ ^ 2 * n),
            C₂ * (n / z ^ (5 / 2 : ℝ)) * Real.exp (-(x * k)) := by
          refine sum_le_sum fun k hk => ?_
          have hzk := hs k (mem_filter.1 hk).1
          refine (h₂ n N k (by exact_mod_cast hz.trans hzk) hNc haN hNb).trans ?_
          have h5 : ϱ ^ k = Real.exp (-(x * k)) := by
            rw [hϱx, ← Real.exp_natCast_mul]; congr 1; ring
          rw [h5]
          gcongr
      _ ≤ C₂ * (n / z ^ (5 / 2 : ℝ)) *
            (Real.exp (-(x * (K₁ * √n))) * (1 - Real.exp (-x))⁻¹) := by
          rw [← mul_sum]
          gcongr
          exact sum_exp_neg_le hs0 le_rfl _ h4
      _ ≤ C₂ * (n / z ^ (5 / 2 : ℝ)) * (Real.exp (-(α * z)) * (1 - Real.exp (-x))⁻¹) := by
          have h5 : α * z ≤ x * (K₁ * √n) := by
            calc α * z ≤ A * (K * √n) := by
                  have := hα.2
                  gcongr
              _ = _ := by rw [hK₁]; field_simp
          gcongr
      _ = _ := by ring

end Erdos1960
