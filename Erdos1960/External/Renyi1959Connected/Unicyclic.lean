module

public import Erdos1960.Basic.PoissonNormal
public import Erdos1960.Basic.UnicyclicGraphs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # The number of connected graphs with as many edges as points

A. Rényi, *On connected graphs, I*, Publ. Math. Inst. Hung. Acad. Sci. 4 (1959) 385-387 (the
paper's [15]), and T. L. Austin, R. E. Fagen, W. F. Penney, J. Riordan, *The number of components in
random linear graphs*, Ann. Math. Statist. 30 (1959) 747-754 (its [10]): the number `Θ_k` of the
connected graphs with `k` labelled points and `k` edges, and its asymptotic value. -/

@[expose] public section

namespace External.Renyi1959Connected

open Filter Asymptotics Finset Topology

/-- `Θ_k`: the number of connected graphs with `k` labelled points and `k` edges. -/
noncomputable def theta (k : ℕ) : ℕ :=
  {H : SimpleGraph (Fin k) | H.Connected ∧ H.edgeSet.ncard = k}.ncard

/-- **(3.10)** (`eq:3.10`), [10] and [15].
`Θ_k = ((k-1)! / 2) (1 + k + k²/2! + … + k^{k-3} / (k-3)!)`. The proof counts in two ways the pairs
of such a graph and an oriented edge `ab` of its only cycle: when the edge is removed, there remains
a tree in which `a` and `b` are joined by a path, and the trees with a path of given length between
two given points are counted by the labelled forests rooted at the points of the path. -/
theorem theta_eq {k : ℕ} (hk : 3 ≤ k) :
    (theta k : ℝ) = 1 / 2 * (k - 1).factorial *
      ∑ j ∈ range (k - 2), (k : ℝ) ^ j / j.factorial := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  simpa [theta] using SimpleGraph.ncard_connected_ncard_edgeSet_eq_card (Fin k)

/-- `e^{-k} k^k / k!` tends to `0`, by Stirling's formula. -/
private theorem tendsto_exp_neg_mul_pow_div_factorial :
    Tendsto (fun k : ℕ => Real.exp (-k) * ((k : ℝ) ^ k / k.factorial)) atTop (𝓝 0) := by
  have h1 := (Stirling.factorial_isEquivalent_stirling.inv).symm
  have h2 : Tendsto (fun k : ℕ => (√(2 * k * Real.pi))⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_mul_const Real.pi_pos
  refine ((IsEquivalent.refl (u := fun k : ℕ => Real.exp (-k) * (k : ℝ) ^ k)).mul h1).tendsto_nhds
    (h2.congr' ?_) |>.congr' (.of_forall fun k => ?_)
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [div_pow, ← Real.exp_natCast_mul, mul_one, Real.exp_neg]
    have := Real.exp_pos k
    have : √(2 * k * Real.pi) ≠ 0 := by positivity
    field_simp
  · simp only [Pi.mul_apply, Pi.inv_apply]
    rw [mul_assoc, div_eq_mul_inv]

/-- **(3.12)** (`eq:3.12`), [15]. `Θ_k ~ √(π/8) k^{k - 1/2}`. In (3.10) the sum, multiplied by
`e^{-k}`, tends to `1/2` by the normal approximation of the Poisson distribution, and `(k-1)!` is
given by Stirling's formula. -/
theorem theta_isEquivalent :
    (fun k => (theta k : ℝ)) ~[atTop] fun k : ℕ => √(Real.pi / 8) * (k : ℝ) ^ (k - 1 / 2 : ℝ) := by
  have hS := Stirling.factorial_isEquivalent_stirling
  -- the terms of the sum of (3.10) that are missing in the sum over `j < k`
  have hE : Tendsto (fun k : ℕ => Real.exp (-k) *
      ∑ j ∈ range (k - 2), (k : ℝ) ^ j / j.factorial) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun k : ℕ => Real.exp (-k) * ∑ j ∈ range k, (k : ℝ) ^ j / j.factorial -
        2 * (Real.exp (-k) * ((k : ℝ) ^ k / k.factorial))) atTop (𝓝 (1 / 2)) := by
      simpa using Real.tendsto_exp_neg_mul_sum_range.sub
        (tendsto_exp_neg_mul_pow_div_factorial.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 Real.tendsto_exp_neg_mul_sum_range ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have hle : ((m + 2 : ℕ) : ℝ) ^ m / m.factorial + ((m + 2 : ℕ) : ℝ) ^ (m + 1) /
          (m + 1).factorial ≤ 2 * (((m + 2 : ℕ) : ℝ) ^ (m + 2) / (m + 2).factorial) := by
        have h2 : ((m + 2 : ℕ) : ℝ) ^ (m + 1) / (m + 1).factorial =
            ((m + 2 : ℕ) : ℝ) ^ (m + 2) / (m + 2).factorial := by
          rw [Nat.factorial_succ (m + 1), pow_succ _ (m + 1)]
          push_cast
          field_simp
          ring
        have h3 : ((m + 2 : ℕ) : ℝ) ^ m / m.factorial ≤
            ((m + 2 : ℕ) : ℝ) ^ (m + 1) / (m + 1).factorial := by
          rw [Nat.factorial_succ m, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
          push_cast
          have : (0 : ℝ) ≤ ((m : ℝ) + 2) ^ m * m.factorial := by positivity
          nlinarith
        rw [← h2]
        linarith
      rw [Nat.add_sub_cancel, Finset.sum_range_succ, Finset.sum_range_succ]
      have h4 := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-((m + 2 : ℕ) : ℝ))).le
      linarith
    · filter_upwards with k
      gcongr
      exact Nat.sub_le k 2
  refine isEquivalent_of_tendsto_one ?_
  have hS' : Tendsto (fun k : ℕ => (k.factorial : ℝ) /
      (√(2 * k * Real.pi) * (k / Real.exp 1) ^ k)) atTop (𝓝 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).1 hS
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : (0 : ℝ) < k := Nat.cast_pos.2 hk
    positivity
  have hlim := (hS'.mul hE).mul_const 2
  rw [one_mul, one_div, inv_mul_cancel₀ (two_ne_zero)] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with k hk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have h1 : (k : ℝ) ^ (k - 1 / 2 : ℝ) = (k : ℝ) ^ k / √k := by
    rw [Real.rpow_sub hk0, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have h2 : √(2 * k * Real.pi) = 4 * √(Real.pi / 8) * √k := by
    rw [show 2 * (k : ℝ) * Real.pi = 4 ^ 2 * (Real.pi / 8) * k by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h3 : (k.factorial : ℝ) = k * (k - 1).factorial := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
  have h4 : √(k : ℝ) * √k = k := Real.mul_self_sqrt hk0.le
  have h5 : √(Real.pi / 8) ≠ 0 := by positivity
  have h6 : √(k : ℝ) ≠ 0 := by positivity
  rw [Pi.div_apply, theta_eq hk, h1, h2, h3, div_pow, ← Real.exp_natCast_mul, mul_one, Real.exp_neg]
  have h7 := (Real.exp_pos (k : ℝ)).ne'
  generalize ∑ j ∈ range (k - 2), (k : ℝ) ^ j / j.factorial = s
  field_simp
  linear_combination (-4 * s) * h4

end External.Renyi1959Connected
