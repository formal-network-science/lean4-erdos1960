module

public import Erdos1960.Model.Asymptotic
public import Erdos1960.Section2.Bounds
public import Erdos1960.Section3.Moments

/-! # Section 3: bounds for the mean numbers of components with one cycle, of every order

The formulas (3.11) to (3.13) are for components of a fixed order. The sections on the points that
belong to such components add the mean values for all orders `k` up to `n`: they need bounds that
are uniform in `k`.

They follow from the bounds for trees. The mean number of components with `k` points and `k` edges
in `Γ_{n,N}` and the mean number of isolated trees of order `k` in `Γ_{n,N-1}` contain the same
number of choices for the edges that join the other points, and their quotient is
`(Θ_k / k^{k-2}) N / (binom(n, 2) - N + 1)`. -/

@[expose] public section

namespace Erdos1960

open Filter
open External.Renyi1959Connected

/-- `Θ_k = O(k^{k - 1/2})`. -/
theorem theta_le : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
    (theta k : ℝ) ≤ C * (k : ℝ) ^ (k - 1 / 2 : ℝ) := by
  have h := theta_isEquivalent.isBigO
  obtain ⟨C, hC0, hC⟩ := h.exists_pos
  obtain ⟨K, hK⟩ := eventually_atTop.1 hC.bound
  -- the finitely many small values of `k`
  let D : ℝ := ∑ k ∈ Finset.range K, (theta k : ℝ)
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨C * √(Real.pi / 8) + D, by positivity, fun k hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ (k - 1 / 2 : ℝ) := Real.one_le_rpow hk1 (by linarith)
  have h0 : (0 : ℝ) < (k : ℝ) ^ (k - 1 / 2 : ℝ) := by linarith
  rw [add_mul]
  rcases lt_or_ge k K with h2 | h2
  · have h3 : (theta k : ℝ) ≤ D := Finset.single_le_sum (f := fun k => (theta k : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.2 h2)
    have h4 : D ≤ D * (k : ℝ) ^ (k - 1 / 2 : ℝ) := le_mul_of_one_le_right hD h1
    have h5 : 0 ≤ C * √(Real.pi / 8) * (k : ℝ) ^ (k - 1 / 2 : ℝ) := by positivity
    linarith
  · have h3 := hK k h2
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at h3
    have h5 : 0 ≤ D * (k : ℝ) ^ (k - 1 / 2 : ℝ) := by positivity
    linarith

/-- The probability that a given graph with `k` points and `k` edges is isolated in `Γ_{n,N}`, by
the probability that a given tree of order `k` is isolated in `Γ_{n,N-1}`. -/
theorem isoProb_eq_tree {n N k : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) (h : N ≤ n.choose 2) :
    isoProb n N k k = (N : ℝ) / (n.choose 2 - N + 1) * isoProb n (N - 1) k (k - 1) := by
  unfold isoProb
  by_cases hkN : k ≤ N
  · rw [ite_eq_left hkN, ite_eq_left (by omega : k - 1 ≤ N - 1),
      show N - 1 - (k - 1) = N - k by omega]
    have h1 : ((n.choose 2).choose N : ℝ) * N =
        (n.choose 2).choose (N - 1) * (n.choose 2 - N + 1) := by
      have h2 := Nat.choose_succ_right_eq (n.choose 2) (N - 1)
      rw [Nat.sub_add_cancel hN] at h2
      have h3 : ((n.choose 2 - (N - 1) : ℕ) : ℝ) = n.choose 2 - N + 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hN]; push_cast; ring
      rw [← h3]
      exact_mod_cast h2
    have h4 : (0 : ℝ) < (n.choose 2).choose N := by exact_mod_cast Nat.choose_pos h
    have h5 : (0 : ℝ) < (n.choose 2).choose (N - 1) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have h6 : (0 : ℝ) < (n.choose 2 : ℝ) - N + 1 := by
      have : (N : ℝ) ≤ n.choose 2 := by exact_mod_cast h
      linarith
    rw [div_mul_div_comm, div_eq_div_iff h4.ne' (by positivity)]
    linear_combination (-(((n - k).choose 2).choose (N - k) : ℝ)) * h1
  · rw [ite_eq_right hkN, ite_eq_right (by omega), mul_zero]

/-- The mean number of components with `k` points and `k` edges in `Γ_{n,N}`, by the mean number of
isolated trees of order `k` in `Γ_{n,N-1}`. -/
theorem mean_componentCount_le_tree (b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n N k : ℕ, 3 ≤ k → 1 ≤ N →
    N ≤ n.choose 2 → (N : ℝ) ≤ b * n → mean n N (fun G => (componentCount k k G : ℝ)) ≤
      C / n * (k : ℝ) ^ (3 / 2 : ℝ) * mean n (N - 1) (fun G => (treeCount k G : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := theta_le
  set B : ℝ := max b 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBb : b ≤ B := le_max_left _ _
  refine ⟨C * (B * (8 * B + 8) ^ 2), by positivity, fun n N k hk hN h hb => ?_⟩
  have hn1 : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    simp at h
    omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hNn : (N : ℝ) ≤ B * n := hb.trans (mul_le_mul_of_nonneg_right hBb hn0.le)
  have hNM : (N : ℝ) ≤ n.choose 2 := by exact_mod_cast h
  have hM : (0 : ℝ) < n.choose 2 - N + 1 := by linarith
  -- the quotient of the numbers of choices
  have h1 : (N : ℝ) / (n.choose 2 - N + 1) ≤ B * (8 * B + 8) ^ 2 / n := by
    rw [div_le_div_iff₀ hM hn0]
    have h2 : (N : ℝ) * n ≤ B * (n : ℝ) ^ 2 := by nlinarith
    rcases le_total (8 * B + 8) n with h3 | h3
    · have h4 : (n : ℝ) ^ 2 ≤ 8 * (n.choose 2 - N + 1) := by
        rw [Nat.cast_choose_two]; nlinarith
      have h5 : (8 : ℝ) ≤ (8 * B + 8) ^ 2 := by nlinarith
      calc (N : ℝ) * n ≤ B * (n : ℝ) ^ 2 := h2
        _ ≤ B * (8 * (n.choose 2 - N + 1)) := by gcongr
        _ ≤ B * ((8 * B + 8) ^ 2 * (n.choose 2 - N + 1)) := by gcongr
        _ = _ := by ring
    · have h4 : (n : ℝ) ^ 2 ≤ (8 * B + 8) ^ 2 := pow_le_pow_left₀ hn0.le h3 2
      calc (N : ℝ) * n ≤ B * (n : ℝ) ^ 2 := h2
        _ ≤ B * (8 * B + 8) ^ 2 := by gcongr
        _ ≤ B * (8 * B + 8) ^ 2 * (n.choose 2 - N + 1) :=
            le_mul_of_one_le_right (by positivity) (by linarith)
  -- the quotient of the numbers of labelled graphs
  have h2 : (theta k : ℝ) ≤ C * (k : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (k - 2) := by
    refine (hC k hk).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_natCast (k : ℝ) (k - 2), ← Real.rpow_add hk0,
      Nat.cast_sub (by omega : 2 ≤ k)]
    congr 2
    push_cast; ring
  rw [mean_componentCount hk h, show isolatedProb n N k = isoProb n N k k from rfl,
    isoProb_eq_tree (by omega) hN h, mean_treeCount (by omega : 1 ≤ k)]
  have h3 := isoProb_nonneg n (N - 1) k (k - 1)
  calc (n.choose k : ℝ) * theta k * ((N : ℝ) / (n.choose 2 - N + 1) * isoProb n (N - 1) k (k - 1))
      ≤ n.choose k * (C * (k : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (k - 2)) *
          (B * (8 * B + 8) ^ 2 / n * isoProb n (N - 1) k (k - 1)) := by gcongr
    _ = _ := by ring

/-- There is no component with `k ≥ 3` points and `k` edges when there is no edge. -/
theorem mean_componentCount_zero {n k : ℕ} (hk : 3 ≤ k) :
    mean n 0 (fun G => (componentCount k k G : ℝ)) = 0 := by
  rw [mean_componentCount hk (Nat.zero_le _), isolatedProb, ite_eq_right (by omega), mul_zero]

private theorem rpow_div_rpow {k : ℕ} (hk : 3 ≤ k) :
    (k : ℝ) ^ (3 / 2 : ℝ) / (k : ℝ) ^ (5 / 2 : ℝ) = 1 / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [← Real.rpow_sub hk0, show (3 / 2 - 5 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]

/-- `M(δ_k) = O(1/k)`, uniformly, when `N = O(n)`. -/
theorem mean_componentCount_le (b : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n N k : ℕ, 3 ≤ k → N ≤ n.choose 2 →
    (N : ℝ) ≤ b * n → mean n N (fun G => (componentCount k k G : ℝ)) ≤ C / k := by
  obtain ⟨C, hC0, hC⟩ := mean_componentCount_le_tree b
  obtain ⟨D, hD0, hD⟩ := mean_treeCount_le
  refine ⟨C * D, by positivity, fun n N k hk h hb => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [mean_componentCount_zero hk]; positivity
  have hn0 : (n : ℝ) ≠ 0 := by
    rintro h0
    have : n = 0 := by exact_mod_cast h0
    subst this
    simp at h
    omega
  calc mean n N (fun G => (componentCount k k G : ℝ))
      ≤ C / n * (k : ℝ) ^ (3 / 2 : ℝ) * (D * (n / (k : ℝ) ^ (5 / 2 : ℝ))) :=
        (hC n N k hk hN h hb).trans (mul_le_mul_of_nonneg_left
          (hD n (N - 1) k (by omega) (by omega)) (by positivity))
    _ = C * D * ((k : ℝ) ^ (3 / 2 : ℝ) / (k : ℝ) ^ (5 / 2 : ℝ)) := by field_simp
    _ = C * D / k := by rw [rpow_div_rpow hk]; ring

/-- When `N / n` stays away from `1/2`, the mean number of components with `k` points and `k` edges
decreases exponentially with `k`. -/
theorem mean_componentCount_le_pow {a b : ℝ} (hab : b < 1 / 2 ∨ 1 / 2 < a) :
    ∃ C ϱ : ℝ, 0 < C ∧ 0 < ϱ ∧ ϱ < 1 ∧ ∀ n N k : ℕ, 3 ≤ k → N ≤ n.choose 2 → a * n ≤ N →
      (N : ℝ) ≤ b * n → mean n N (fun G => (componentCount k k G : ℝ)) ≤ C / k * ϱ ^ k := by
  -- the interval for `(N - 1) / n`
  obtain ⟨a', haa, hab'⟩ : ∃ a' : ℝ, a' < a ∧ (b < 1 / 2 ∨ 1 / 2 < a') := by
    rcases hab with h | h
    · exact ⟨a - 1, by linarith, Or.inl h⟩
    · exact ⟨(a + 1 / 2) / 2, by linarith, Or.inr (by linarith)⟩
  obtain ⟨C, hC0, hC⟩ := mean_componentCount_le_tree b
  obtain ⟨D, ϱ, hD0, hϱ0, hϱ1, hD⟩ := mean_treeCount_le_pow hab'
  obtain ⟨E, hE0, hE⟩ := mean_componentCount_le b
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (1 / (a - a'))
  refine ⟨C * D + E / ϱ ^ n₀, ϱ, by positivity, hϱ0, hϱ1, fun n N k hk h ha hb => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have e1 : (C * D + E / ϱ ^ n₀) / k * ϱ ^ k = C * D / k * ϱ ^ k + E / k * (ϱ ^ k / ϱ ^ n₀) := by
    ring
  have h0 : 0 ≤ C * D / k * ϱ ^ k := by positivity
  have h0' : 0 ≤ E / k * (ϱ ^ k / ϱ ^ n₀) := by positivity
  rw [e1]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [mean_componentCount_zero hk]; positivity
  have hn1 : n ≠ 0 := by
    rintro rfl
    simp at h
    omega
  have hn0 : (0 : ℝ) < n := by positivity
  rcases le_total n₀ n with hn | hn
  · have h1 : a' * n ≤ (N - 1 : ℕ) := by
      have h2 : 1 / (a - a') ≤ (n : ℝ) := hn₀.trans (by exact_mod_cast hn)
      rw [div_le_iff₀ (by linarith)] at h2
      rw [Nat.cast_sub hN]
      push_cast
      linarith
    have h3 : ((N - 1 : ℕ) : ℝ) ≤ b * n := by
      refine le_trans ?_ hb
      exact_mod_cast Nat.sub_le _ _
    have h4 : mean n N (fun G => (componentCount k k G : ℝ)) ≤ C * D / k * ϱ ^ k :=
      calc mean n N (fun G => (componentCount k k G : ℝ))
          ≤ C / n * (k : ℝ) ^ (3 / 2 : ℝ) * (D * (n / (k : ℝ) ^ (5 / 2 : ℝ)) * ϱ ^ k) :=
            (hC n N k hk hN h hb).trans (mul_le_mul_of_nonneg_left
              (hD n (N - 1) k (by omega) (by omega) h1 h3) (by positivity))
        _ = C * D * ((k : ℝ) ^ (3 / 2 : ℝ) / (k : ℝ) ^ (5 / 2 : ℝ)) * ϱ ^ k := by field_simp
        _ = C * D / k * ϱ ^ k := by rw [rpow_div_rpow hk]; ring
    linarith
  · rcases lt_or_ge n k with hnk | hnk
    · rw [mean_componentCount hk h, Nat.choose_eq_zero_of_lt hnk]
      simp only [Nat.cast_zero, zero_mul]
      positivity
    · have h1 : 1 ≤ ϱ ^ k / ϱ ^ n₀ := by
        rw [one_le_div (by positivity)]
        exact pow_le_pow_of_le_one hϱ0.le hϱ1.le (hnk.trans hn)
      have h2 : E / k ≤ E / k * (ϱ ^ k / ϱ ^ n₀) := le_mul_of_one_le_right (by positivity) h1
      linarith [hE n N k hk h hb]

/-- For `N ≤ n/2 + O(n^{2/3})` the mean number of components with `k` points and `k` edges decreases
like `e^{-ck³/n²}` when `k` is of larger order than `n^{2/3}`. -/
theorem mean_componentCount_le_critical (a : ℝ) : ∃ C ϱ : ℝ, 0 < C ∧ 0 < ϱ ∧ ∀ n N k : ℕ, 3 ≤ k →
    N ≤ n.choose 2 → (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) →
      mean n N (fun G => (componentCount k k G : ℝ)) ≤
        C / k * Real.exp (-(ϱ * (k : ℝ) ^ 3 / (n : ℝ) ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := mean_componentCount_le_tree (1 / 2 + max a 0)
  obtain ⟨D, ϱ, hD0, hϱ0, hD⟩ := mean_treeCount_le_critical a
  refine ⟨C * D, ϱ, by positivity, hϱ0, fun n N k hk h hb => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [mean_componentCount_zero hk]; positivity
  have hn1 : n ≠ 0 := by
    rintro rfl
    simp at h
    omega
  have hn0 : (0 : ℝ) < n := by positivity
  have hb' : (N : ℝ) ≤ (1 / 2 + max a 0) * n := by
    have h1 : (n : ℝ) ^ (2 / 3 : ℝ) ≤ n := by
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn1
      simpa using Real.rpow_le_rpow_of_exponent_le h2 (show (2 / 3 : ℝ) ≤ 1 by norm_num)
    have h3 : a * (n : ℝ) ^ (2 / 3 : ℝ) ≤ max a 0 * n :=
      mul_le_mul (le_max_left _ _) h1 (by positivity) (le_max_right _ _)
    linarith
  have h3 : ((N - 1 : ℕ) : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) := by
    refine le_trans ?_ hb
    exact_mod_cast Nat.sub_le _ _
  calc mean n N (fun G => (componentCount k k G : ℝ))
      ≤ C / n * (k : ℝ) ^ (3 / 2 : ℝ) * (D * (n / (k : ℝ) ^ (5 / 2 : ℝ)) *
          Real.exp (-(ϱ * (k : ℝ) ^ 3 / (n : ℝ) ^ 2))) :=
        (hC n N k hk hN h hb').trans (mul_le_mul_of_nonneg_left
          (hD n (N - 1) k (by omega) (by omega) h3) (by positivity))
    _ = C * D * ((k : ℝ) ^ (3 / 2 : ℝ) / (k : ℝ) ^ (5 / 2 : ℝ)) *
          Real.exp (-(ϱ * (k : ℝ) ^ 3 / (n : ℝ) ^ 2)) := by field_simp
    _ = _ := by rw [rpow_div_rpow hk]; ring

end Erdos1960
