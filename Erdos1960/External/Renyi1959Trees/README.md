# Rényi 1959, trees

A. Rényi, *Some remarks on the theory of trees*, Publ. Math. Inst. Hung. Acad. Sci. 4 (1959), 73-85 (the
paper's [14]).

- **Statement**, [`Series.lean`](Series.lean), `External.Renyi1959Trees.hasSum_treeSeries`:
  `∑ k^{k-2} y^k / k! = x - x²/2` for `y = x e^{-x}` and `0 ≤ x ≤ 1`, the paper's (6.6).
- **Use in the paper**: the mean number of components in Section 6.
- **Argument**, not taken from the source: the sum is expanded in powers of `x` for small `x`. The coefficients are differences of
  polynomials of an order higher than the degree, and vanish. The identity extends to the interval by
  analytic continuation, and to `x = 1` by monotone convergence
  (`Real.hasSum_mul_mul_exp_neg_pow`, in [`TreeFunction.lean`](../../Basic/TreeFunction.lean)).
