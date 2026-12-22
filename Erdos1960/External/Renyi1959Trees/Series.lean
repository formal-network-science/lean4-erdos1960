module

public import Erdos1960.Basic.TreeFunction

/-! # A series of A. Rényi

A. Rényi, *Some remarks on the theory of trees*, Publ. Math. Inst. Hung. Acad. Sci. 4 (1959) 73-85
(the paper's [14]): the sum of the series `∑ k^{k-2} y^k / k!`. -/

@[expose] public section

namespace External.Renyi1959Trees

/-- **(6.6)** (`eq:6.6`), [14]. `∑ k^{k-2} y^k / k! = x - x²/2`, where `y = x e^{-x}` and
`0 ≤ x ≤ 1`. -/
theorem hasSum_treeSeries {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (k + 1 - 2) / (k + 1).factorial *
      (x * Real.exp (-x)) ^ (k + 1)) (x - x ^ 2 / 2) := by
  sorry

end External.Renyi1959Trees
