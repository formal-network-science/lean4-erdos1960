module

public import GraphEnumeration.TreeFunction.Basic

/-! # A series of A. Rényi

A. Rényi, *Some remarks on the theory of trees*, Publ. Math. Inst. Hung. Acad. Sci. 4 (1959) 73-85
(the paper's [14]): the sum of the series `∑ k^{k-2} y^k / k!`. -/

@[expose] public section

namespace External.Renyi1959Trees

/-- **(6.6)** (`eq:6.6`), [14]. `∑ k^{k-2} y^k / k! = x - x²/2`, where `y = x e^{-x}` and
`0 ≤ x ≤ 1`. For small `x` the left side is expanded in powers of `x`: the coefficient of `x^n` is
`∑ (-1)^{n-k} C(n, k) k^{n-2} / n!`, which vanishes for `n ≥ 3` as the difference of order `n` of a
polynomial of degree `n - 2`. The identity extends to the interval by analytic continuation and
continuity. -/
theorem hasSum_treeSeries {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (k + 1 - 2) / (k + 1).factorial *
      (x * Real.exp (-x)) ^ (k + 1)) (x - x ^ 2 / 2) :=
  Real.hasSum_unrootedTreeFunction hx hx1

end External.Renyi1959Trees
