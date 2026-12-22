module

public import Erdos1960.Section7.Common
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 7: tuples of isolated trees of given orders

The mean number of the `r`-tuples of different isolated trees whose orders are given numbers
`κ_1, …, κ_r`: its recursion, by which the first tree is removed, a bound that is uniform in the
orders, and its asymptotic value when `N` is of the order of magnitude `n`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset

variable {n N r : ℕ}

/-- The mean number of the `r`-tuples of different isolated trees, the `i`-th one of order
`κ_i`. -/
noncomputable def tupleMean (n N : ℕ) (κ : Fin r → ℕ) : ℝ :=
  n.descFactorial (∑ i, κ i) * (∏ i, (κ i : ℝ) ^ (κ i - 2) / (κ i).factorial) *
    isoProb n N (∑ i, κ i) (∑ i, (κ i - 1))

theorem tupleMean_nonneg (κ : Fin r → ℕ) : 0 ≤ tupleMean n N κ := by
  unfold tupleMean
  have := isoProb_nonneg n N (∑ i, κ i) (∑ i, (κ i - 1))
  positivity

/-- The mean number of isolated trees of order `k` is the case of one tree. -/
theorem mean_treeCount_eq_tupleMean {k : ℕ} (hk : 1 ≤ k) :
    mean n N (fun G => (treeCount k G : ℝ)) = tupleMean n N fun _ : Fin 1 => k := by
  rw [mean_treeCount hk, tupleMean]
  simp only [univ_unique, Fin.default_eq_zero, sum_singleton, prod_singleton]
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem isoProb_eq_zero_of_lt {v e : ℕ} (h : N < e) : isoProb n N v e = 0 := by
  rw [isoProb, ite_eq_right (not_le.2 h)]

theorem isoProb_eq_zero_of_choose_lt {v e : ℕ} (h : n.choose 2 < N) : isoProb n N v e = 0 := by
  rw [isoProb, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, div_zero, ite_self]

/-- A graph on `v` points without cycles has fewer edges than there are pairs of points that meet
the `v` points. -/
theorem choose_two_sub_add_le {m v e : ℕ} (hv : v ≤ m) (he : e ≤ v - 1) :
    (m - v).choose 2 + e ≤ m.choose 2 := by
  obtain ⟨w, rfl⟩ : ∃ w, m = w + v := ⟨m - v, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 : ((w + v).choose 2 : ℝ) = (w.choose 2 : ℝ) + w * v + (v.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]; push_cast; ring
  have h2 : (w + v).choose 2 = w.choose 2 + w * v + v.choose 2 := by exact_mod_cast h1
  have h3 : v - 1 ≤ v.choose 2 := by
    rcases Nat.lt_or_ge v 2 with h | h
    · omega
    · obtain ⟨u, rfl⟩ : ∃ u, v = u + 2 := ⟨v - 2, by omega⟩
      have : (u + 1 : ℕ) + 1 ≤ (u + 2).choose 2 + 1 := by
        rw [Nat.choose_succ_succ' (u + 1) 1, Nat.choose_one_right]; omega
      omega
  rw [h2]
  have := Nat.zero_le (w * v)
  omega

/-- When the first tree is isolated, the others are isolated trees of the random graph on the other
points. -/
theorem tupleMean_succ (h : N ≤ n.choose 2) (κ : Fin (r + 1) → ℕ) (hκ : ∀ i, 1 ≤ κ i) :
    tupleMean n N κ = mean n N (fun G => (treeCount (κ 0) G : ℝ)) *
      tupleMean (n - κ 0) (N - (κ 0 - 1)) fun i => κ i.succ := by
  rw [mean_treeCount_eq_tupleMean (hκ 0)]
  simp only [tupleMean, univ_unique, Fin.default_eq_zero, sum_singleton, prod_singleton,
    Fin.sum_univ_succ, Fin.prod_univ_succ]
  set V := ∑ i : Fin r, κ i.succ with hV
  set E := ∑ i : Fin r, (κ i.succ - 1) with hE
  have hEV : E ≤ V - 1 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [hE]
    · have : E + r = V := by
        rw [hE, hV]
        calc ∑ i : Fin r, (κ i.succ - 1) + r = ∑ i : Fin r, ((κ i.succ - 1) + 1) := by
              rw [sum_add_distrib]; simp
          _ = _ := sum_congr rfl fun i _ => Nat.sub_add_cancel (hκ _)
      omega
  have hd := Nat.descFactorial_mul_descFactorial (n := n) (Nat.le_add_right (κ 0) V)
  rw [Nat.add_sub_cancel_left] at hd
  rcases Nat.lt_or_ge N (κ 0 - 1) with h1 | h1
  · rw [isoProb_eq_zero_of_lt h1, isoProb_eq_zero_of_lt (by omega)]; ring
  rcases Nat.lt_or_ge (n - κ 0) V with h2 | h2
  · rw [← hd, Nat.descFactorial_eq_zero_iff_lt.2 h2]; push_cast; ring
  · have he' : (n - (κ 0 + V)).choose 2 + E ≤ (n - κ 0).choose 2 := by
      rw [← Nat.sub_sub]; exact choose_two_sub_add_le h2 hEV
    rw [isoProb_add h1 h he', ← hd]
    push_cast
    ring

/-- The mean number of the pairs of different isolated trees is the case of two trees. -/
theorem pairMean_eq_tupleMean {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (h : N ≤ n.choose 2) :
    pairMean n N j k = tupleMean n N ![j, k] := by
  rw [tupleMean_succ h _ (by intro i; fin_cases i <;> simpa)]
  have h1 : (fun i : Fin 1 => (![j, k] : Fin 2 → ℕ) i.succ) = fun _ => k := by
    funext i; fin_cases i; rfl
  simp only [Matrix.cons_val_zero, h1]
  rw [← mean_treeCount_eq_tupleMean hk]
  rcases Nat.lt_or_ge (N + 1) j with hjN | hjN
  · -- there is no tree of order `j`
    have h2 : mean n N (fun G => (treeCount j G : ℝ)) = 0 := by
      rw [mean_treeCount hj, isoProb_eq_zero_of_lt (by omega), mul_zero]
    have h3 : ∀ G ∈ graphs n N, (treeCount j G : ℝ) = 0 := by
      have h4 : (∑ G ∈ graphs n N, (treeCount j G : ℝ)) = 0 := by
        have h5 : (#(graphs n N) : ℝ) ≠ 0 := by exact_mod_cast (card_graphs_pos h).ne'
        rw [mean, div_eq_zero_iff] at h2
        exact h2.resolve_right h5
      exact (sum_eq_zero_iff_of_nonneg fun _ _ => Nat.cast_nonneg _).1 h4
    rw [h2, zero_mul, pairMean, ← mean_const h 0]
    refine mean_congr fun G hG => ?_
    have h4 := h3 G hG
    split_ifs with hjk
    · subst hjk; rw [h4]; simp
    · rw [h4, mean_const h]; simp
  · exact pairMean_eq hj hk h hjN

/-- The mean number of the tuples of isolated trees, with a bound that is uniform in all the
parameters. -/
theorem tupleMean_le : ∃ C : ℝ, 0 < C ∧ ∀ (r n N : ℕ) (κ : Fin r → ℕ), (∀ i, 1 ≤ κ i) →
    N ≤ n.choose 2 → tupleMean n N κ ≤ ∏ i, C * (n / (κ i : ℝ) ^ (5 / 2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := mean_treeCount_le
  refine ⟨C, hC, fun r => ?_⟩
  induction r with
  | zero =>
    intro n N κ _ hN
    have : (((n.choose 2).choose N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hN).ne'
    simp [tupleMean, isoProb, div_self this]
  | succ r ih =>
    intro n N κ hκ hN
    rw [tupleMean_succ hN κ hκ, Fin.prod_univ_succ]
    refine mul_le_mul (h n N _ (hκ 0) hN) ?_ (tupleMean_nonneg _) (by positivity)
    rcases Nat.lt_or_ge ((n - κ 0).choose 2) (N - (κ 0 - 1)) with h1 | h1
    · rw [tupleMean, isoProb_eq_zero_of_choose_lt h1, mul_zero]
      positivity
    · refine (ih _ _ _ (fun i => hκ _) h1).trans ?_
      gcongr with i
      exact Nat.sub_le _ _

/-- The mean number of the tuples of isolated trees, when `N` is of the order of magnitude `n`: the
product of the mean numbers `(n/2c) (κ^{κ-2} e^{-κ} / κ!) e^{-ακ}`, for `c = N/n` and `α = α(c)`,
and the exponential of `(3/2 - 1/2c - c) v²/n + (5/6 - 1/6c² - 2c/3) v³/n²`, up to an error in the
exponent, where `v` is the number of all the points of the trees. -/
theorem tupleMean_eq {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (b : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n N : ℕ) (κ : Fin r → ℕ), (∀ i, 1 ≤ κ i) → a * n ≤ N → (N : ℝ) ≤ b * n →
      32 * N ≤ n ^ 2 → 2 * (∑ i, (κ i : ℝ)) ≤ a * n → ∃ θ : ℝ,
        |θ| ≤ C * ((∑ i, (κ i : ℝ)) / n + (∑ i, (κ i : ℝ)) ^ 4 / (n : ℝ) ^ 3) ∧
        tupleMean n N κ = (∏ i, n / (2 * (N / n)) * treeWeight (κ i)) *
          Real.exp (-(alpha (N / n) * ∑ i, (κ i : ℝ)) +
            (3 / 2 - 1 / (2 * (N / n)) - N / n) * ((∑ i, (κ i : ℝ)) ^ 2 / n) +
            (5 / 6 - 1 / (6 * (N / n : ℝ) ^ 2) - 2 * (N / n) / 3) *
              ((∑ i, (κ i : ℝ)) ^ 3 / (n : ℝ) ^ 2) + θ) := by
  obtain ⟨C, hC, h⟩ := descFactorial_mul_isoProb_eq ha ha1 b r
  refine ⟨C, hC, fun n N κ hκ haN hNb h32 h2v => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ∑ i, κ i := ⟨_, rfl⟩
  have hvc : (v : ℝ) = ∑ i, (κ i : ℝ) := by rw [hv]; push_cast; rfl
  have hE : ∑ i, (κ i - 1) = v - r := by
    have : ∑ i, (κ i - 1) + r = v := by
      rw [hv]
      calc ∑ i, (κ i - 1) + r = ∑ i, ((κ i - 1) + 1) := by rw [sum_add_distrib]; simp
        _ = _ := sum_congr rfl fun i _ => Nat.sub_add_cancel (hκ i)
    omega
  have hrv : r ≤ v := by
    rw [hv]
    calc r = ∑ _i : Fin r, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => hκ i
  rw [← hvc] at h2v ⊢
  obtain ⟨θ, hθ, h1⟩ := h n N v hrv (hr.trans hrv) haN hNb h32 h2v
  refine ⟨θ, hθ, ?_⟩
  have hv0 : (1 : ℝ) ≤ v := by exact_mod_cast hr.trans hrv
  have hn0 : (0 : ℝ) < n := by
    by_contra h'
    have : (n : ℝ) = 0 := le_antisymm (not_lt.1 h') n.cast_nonneg
    rw [this] at h2v; linarith
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) haN
  set y : ℝ := 2 * (N / n) with hy
  have hy0 : 0 < y := by positivity
  have hw : ∏ i, (κ i : ℝ) ^ (κ i - 2) / (κ i).factorial =
      (∏ i, treeWeight (κ i)) * Real.exp v := by
    rw [hvc, Real.exp_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [treeWeight, Real.exp_neg]
    field_simp
  have hyv : y ^ (v - r) = Real.exp (v * Real.log y) / y ^ r := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hy0, Real.rpow_natCast, eq_div_iff (by positivity),
      ← pow_add, Nat.sub_add_cancel hrv]
  rw [tupleMean, ← hv, hE, hw, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  calc (n.descFactorial v : ℝ) * ((∏ i, treeWeight (κ i)) * Real.exp v) * isoProb n N v (v - r)
      = (n.descFactorial v * isoProb n N v (v - r)) * ((∏ i, treeWeight (κ i)) * Real.exp v) := by
        ring
    _ = (n / y) ^ r * (∏ i, treeWeight (κ i)) * (Real.exp v * Real.exp (v * Real.log y) *
        Real.exp (-y * v + (3 / 2 - 1 / y - N / n) * ((v : ℝ) ^ 2 / n) +
          (5 / 6 - 1 / (6 * (N / n : ℝ) ^ 2) - y / 3) * ((v : ℝ) ^ 3 / (n : ℝ) ^ 2) + θ)) := by
        rw [h1, hyv, div_pow]; ring_nf
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, alpha, ← hy]
        congr 2
        ring

end Erdos1960
