module

public import Erdos1960.Basic.TreeFunction
public import Erdos1960.Section2.Moments

/-! # Section 4: Theorem 4b

The mean number of points that belong to isolated trees, when `N ~ cn`: almost all points for
`c ≤ 1/2`, and the fraction `x(c) / 2c` for `c > 1/2`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

variable {c : ℝ} {N : ℕ → ℕ}

/-- **(4.4)** (`eq:4.4`). For `c ≠ 1/2`, `x(c)` is the only root satisfying `0 < x < 1` of the
equation `x e^{-x} = 2c e^{-2c}`. -/
theorem x_eq_root (hc : 0 < c) (hc' : c ≠ 1 / 2) :
    (0 < x c ∧ x c < 1 ∧ x c * Real.exp (-x c) = 2 * c * Real.exp (-2 * c)) ∧
      ∀ y : ℝ, 0 < y → y < 1 → y * Real.exp (-y) = 2 * c * Real.exp (-2 * c) → y = x c := by
  sorry

/-- **Section 4** (`eq:4.12:below`). `x(c) = 2c` for `0 ≤ c ≤ 1/2`. -/
theorem x_eq_two_mul (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) : x c = 2 * c := by
  sorry

/-- **(4.5)** (`eq:4.5`). The series of `x(c)` converges. -/
theorem hasSum_x (hc : 0 ≤ c) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ k / (k + 1).factorial *
      (2 * c * Real.exp (-2 * c)) ^ (k + 1)) (x c) := by
  sorry

/-- **(4.8)** (`eq:4.8`). `V_{n,N} = ∑ k τ_k`. -/
theorem equation4_8 {n : ℕ} (G : SimpleGraph (Fin n)) :
    treePoints G = ∑ k ∈ Icc 1 n, k * treeCount k G := by
  sorry

/-- **(4.9)** (`eq:4.9`). `M(V_{n,N}) = ∑ k M(τ_k)`. -/
theorem equation4_9 (n N : ℕ) : mean n N (fun G => (treePoints G : ℝ)) =
    ∑ k ∈ Icc 1 n, k * mean n N fun G => (treeCount k G : ℝ) := by
  sorry

/-- **(4.10)** (`eq:4.10`). -/
theorem equation4_10 {k : ℕ} (hk : 1 ≤ k) (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => 1 / (n : ℝ) * mean n (N n) fun G => (treeCount k G : ℝ)) atTop
      (𝓝 (1 / (2 * c) * ((k : ℝ) ^ (k - 2) / k.factorial * (2 * c * Real.exp (-2 * c)) ^ k))) := by
  sorry

/-- **(4.15)** (`eq:4.15`). For `N / n` in an interval above `1/2`, with a bound that depends only
on the interval. -/
theorem equation4_15 {a b : ℝ} (ha : 1 / 2 < a) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    a ≤ (N : ℝ) / n → (N : ℝ) / n ≤ b →
      |mean n N (fun G => (treePoints G : ℝ)) - (n : ℝ) ^ 2 / (2 * N) *
        ∑ k ∈ Icc 1 n, (k : ℝ) ^ (k - 1) / k.factorial *
          (2 * N / n * Real.exp (-(2 * N / n))) ^ k| ≤ C := by
  sorry

/-- The rest of the series of `x(c)` after `n` terms is `O(n^{-1/2})`, with a bound that does not
depend on `c`. -/
theorem tail_x_le : ∃ C : ℝ, ∀ c : ℝ, 0 ≤ c → ∀ n : ℕ, 0 < n →
    x c - ∑ k ∈ Icc 1 n, (k : ℝ) ^ (k - 1) / k.factorial * (2 * c * Real.exp (-2 * c)) ^ k ≤
      C / √n := by
  sorry

/-- **Section 4** (`s4:tail`), a step of the proof of (4.16). For `c` in an interval that
does not contain `1/2` the rest of the series of `x(c)` after `n` terms is `O(n^{-3/2})`. -/
theorem tail_x_isBigO {a b : ℝ} (ha : 0 ≤ a) (hab : b < 1 / 2 ∨ 1 / 2 < a) : ∃ C : ℝ, ∀ c : ℝ,
    a ≤ c → c ≤ b → ∀ n : ℕ, 0 < n →
      x c - ∑ k ∈ Icc 1 n, (k : ℝ) ^ (k - 1) / k.factorial * (2 * c * Real.exp (-2 * c)) ^ k ≤
        C / (n : ℝ) ^ (3 / 2 : ℝ) := by
  sorry

/-- **(4.16)** (`eq:4.16`). For `N / n` in an interval above `1/2`,
`M(V_{n,N}) = (n² / 2N) x(N / n) + O(1)`, with a bound that depends only on the interval. -/
theorem equation4_16 {a b : ℝ} (ha : 1 / 2 < a) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    a ≤ (N : ℝ) / n → (N : ℝ) / n ≤ b →
      |mean n N (fun G => (treePoints G : ℝ)) - (n : ℝ) ^ 2 / (2 * N) * x (N / n)| ≤ C := by
  sorry

/-- **(4.18)** (`eq:4.18`). For `N / n` below a number less than `1/2`,
`M(V_{n,N}) = n - O(1)`, with a bound that depends only on this number. -/
theorem equation4_18 {b : ℝ} (hb : b < 1 / 2) : ∃ C : ℝ, ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    (N : ℝ) / n ≤ b → (n : ℝ) - C ≤ mean n N fun G => (treePoints G : ℝ) := by
  sorry

/-- **Theorem 4b** (`thm:4b`). Let `V_{n,N}` denote the number of those points of `Γ_{n,N}` which
belong to an isolated tree. If `N(n) / n` tends to `c > 0`, then `M(V_{n,N(n)}) / n` tends to `1`
for `c ≤ 1/2`, and to `x(c) / 2c` for `c > 1/2`. -/
theorem theorem4b (hc : 0 < c) (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (mean n (N n) fun G => (treePoints G : ℝ)) / n) atTop
      (𝓝 (if c ≤ 1 / 2 then 1 else x c / (2 * c))) := by
  sorry

/-- **Section 4** (`s4:fraction`). The fraction `x(c) / 2c` of the points that belong to isolated
trees tends to `0` when `c` tends to infinity. -/
theorem tendsto_x_div : Tendsto (fun c : ℝ => x c / (2 * c)) atTop (𝓝 0) := by
  sorry

end Erdos1960
