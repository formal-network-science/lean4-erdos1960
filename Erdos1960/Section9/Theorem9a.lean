module

public import Erdos1960.Model.Evolution
public import Erdos1960.Section4.Theorem4d

/-! # Section 9: Theorem 9a

The points that belong to components of more than `A` points at some stage of the evolution are,
except a small proportion, in one component a little later. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset

/-- **Lemma 2** (`lem:2`). Let `a_1, …, a_r`, `r ≥ 2`, be positive numbers whose sum is `1`. If
`max a_j ≤ α`, then there can be found a value `k`, `1 ≤ k ≤ r - 1`, such that `a_1 + … + a_k` and
`a_{k+1} + … + a_r` lie between `(1 - α)/2` and `(1 + α)/2`. -/
theorem lemma2 {r : ℕ} (hr : 2 ≤ r) {a : ℕ → ℝ} (ha : ∀ j ∈ Icc 1 r, 0 < a j)
    (hsum : ∑ j ∈ Icc 1 r, a j = 1) {α : ℝ} (hα : ∀ j ∈ Icc 1 r, a j ≤ α) :
    ∃ k, 1 ≤ k ∧ k ≤ r - 1 ∧
      ((1 - α) / 2 ≤ ∑ j ∈ Icc 1 k, a j ∧ ∑ j ∈ Icc 1 k, a j ≤ (1 + α) / 2) ∧
      ((1 - α) / 2 ≤ ∑ j ∈ Icc (k + 1) r, a j ∧ ∑ j ∈ Icc (k + 1) r, a j ≤ (1 + α) / 2) := by
  sorry

/-- `𝓗_{n,N}(A)`: the set of those points of `G` which belong to components of size greater than
`A`. -/
def largePoints {V : Type*} (A : ℝ) (G : SimpleGraph V) : Set V :=
  {v | A < (G.connectedComponentMk v).supp.ncard}

/-- **(9.4)** (`eq:9.4`). `f(A, c) = 1 - (1 / 2c) ∑_{k ≤ A} (k^{k-1} / k!) (2c e^{-2c})^k`. -/
noncomputable def f (A c : ℝ) : ℝ :=
  1 - 1 / (2 * c) * ∑ k ∈ Icc 1 ⌊A⌋₊, (k : ℝ) ^ (k - 1) / k.factorial *
    (2 * c * Real.exp (-2 * c)) ^ k

/-- **(9.4)** (`eq:9.4:pos`). -/
theorem f_pos {A c : ℝ} (hc : 0 < c) : 0 < f A c := by
  sorry

/-- **(9.5)** (`eq:9.5`). If `N(n) ~ cn` with `c > 0`, then `H_{n,N(n)}(A)`, the number of points
which belong to components of size greater than `A`, satisfies `|H - n f(A, c)| < τ n f(A, c)` with
probability tending to `1`, for any `τ > 0`. -/
theorem equation9_5 {c : ℝ} (hc : 0 < c) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {A : ℝ} (hA : 0 ≤ A) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => prob n (N n) fun G =>
      |((largePoints A G).ncard : ℝ) - n * f A c| < τ * (n * f A c)) atTop (𝓝 1) := by
  sorry

/-- **(9.15a)** (`eq:9.15a`). `f(A, 1/2) ≥ 1 / (2√A)` for large `A`. -/
theorem equation9_15a : ∃ A₀ : ℝ, ∀ A ≥ A₀, 1 / (2 * √A) ≤ f A (1 / 2) := by
  sorry

/-- **Theorem 9a** (`thm:9a`). Let `N₁(n) ~ (c - ε) n` and `N₂(n) ~ cn`, where `ε > 0` and
`c - ε ≥ 1/2`. For any `δ` with `0 < δ < 1`, provided that `A ≥ 50 / (ε² δ²)`, with probability
tending to `1` more than `(1 - δ) H_{n,N₁(n)}(A)` of the points of `𝓗_{n,N₁(n)}(A)` are contained in
the same component of `Γ_{n,N₂(n)}`. -/
theorem theorem9a {c ε δ A : ℝ} (hε : 0 < ε) (hc : 1 / 2 ≤ c - ε) (hδ : 0 < δ) (hδ' : δ < 1)
    (hA : 50 / (ε ^ 2 * δ ^ 2) ≤ A) {N₁ N₂ : ℕ → ℕ}
    (h₁ : Tendsto (fun n => (N₁ n : ℝ) / n) atTop (𝓝 (c - ε)))
    (h₂ : Tendsto (fun n => (N₂ n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => probOrder n fun σ => ∃ C : (σ.graph (N₂ n)).ConnectedComponent,
      (1 - δ) * (largePoints A (σ.graph (N₁ n))).ncard <
        (largePoints A (σ.graph (N₁ n)) ∩ C.supp).ncard) atTop (𝓝 1) := by
  sorry

end Erdos1960
