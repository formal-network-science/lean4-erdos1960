module

public import Erdos1960.Basic.FallingFactorial
public import Erdos1960.Model.Isolated

/-! # The size of the probabilities `edgeProb` and `isoProb`

The probability that `Γ_{n,N}` contains given edges, and the probability that given subgraphs are
isolated, as a main term and an exponential with an explicit error. -/

@[expose] public section

namespace Erdos1960

open Real (logFalling)

variable {n N : ℕ}

/-- The probability that `Γ_{n,N}` contains `m` given edges. -/
theorem edgeProb_eq {m : ℕ} (hm : m ≤ N) (h : N ≤ n.choose 2) :
    edgeProb n N m = ((N : ℝ) / n.choose 2) ^ m *
      Real.exp (logFalling N m - logFalling (n.choose 2 : ℕ) m) := by
  sorry

/-- The probability that given subgraphs are isolated, with `v` points and `e` edges together. The
error is small when `v`, `e` and `N` are small against `n`, `n` and `n^{3/2}`. -/
theorem isoProb_eq {v e : ℕ} (hv : 2 * v ≤ n) (he : e ≤ N) (hN : 32 * N ≤ n ^ 2) : ∃ θ : ℝ,
    |θ| ≤ 2 * e / n + 3 * N * v / (n : ℝ) ^ 2 + 8 * e * N / (n : ℝ) ^ 2 +
      128 * (N : ℝ) ^ 2 * v / (n : ℝ) ^ 3 ∧
    isoProb n N v e = (2 * N / (n : ℝ) ^ 2) ^ e *
      Real.exp (logFalling N e + 2 * (N - e) * Real.log (1 - v / n) + θ) := by
  sorry

/-- An upper bound of the probability that given subgraphs are isolated, without conditions. -/
theorem isoProb_le {v e : ℕ} (he : e ≤ N) (h : N ≤ n.choose 2)
    (hve : (n - v).choose 2 + e ≤ n.choose 2) :
    isoProb n N v e ≤ (N.descFactorial e : ℝ) / (n.choose 2).descFactorial e *
      (((n - v).choose 2 : ℝ) / (n.choose 2 - e : ℕ)) ^ (N - e) := by
  sorry

/-- The probability that two groups of subgraphs are isolated: when the first ones are, the rest of
the random graph is a random graph on the other points. The edges of the second group join points of
that group (`he'`). -/
theorem isoProb_add {v e v' e' : ℕ} (he : e ≤ N) (h : N ≤ n.choose 2)
    (he' : (n - (v + v')).choose 2 + e' ≤ (n - v).choose 2) :
    isoProb n N (v + v') (e + e') = isoProb n N v e * isoProb (n - v) (N - e) v' e' := by
  sorry

end Erdos1960
