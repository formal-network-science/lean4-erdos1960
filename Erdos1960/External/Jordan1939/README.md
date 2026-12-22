# Jordan 1939

Ch. Jordan, *Calculus of finite differences*, Budapest, 1939 (the paper's [16]).

[`Stirling.lean`](Stirling.lean) states, in the namespace `External.Jordan1939`, the properties of the
Stirling numbers of the second kind that Section 2 uses for the moments of the Poisson distribution:

| Paper | Lean | Statement | Used in the paper for |
| --- | --- | --- | --- |
| (2.24), [16] p. 176 | `sum_multinomial` | the sum of the multinomial coefficients with `j` positive parts | (2.26) |
| (2.25), [16] p. 168 | `pow_eq_sum_stirlingSecond` | a power as a combination of falling factorials | (2.26) |
| (2.27), [16] p. 202 | `hasSum_exp_exp_sub_one` | the generating function of the polynomials `∑ σ_r^{(j)} λ^j`, as a double series over `j` and `r ≥ j` and as a power series in `x` | (2.28) |
| (2.28) | `sum_stirlingSecond_eq_iteratedDeriv`, `hasSum_poisson_moment` | their values as derivatives and as moments of the Poisson distribution | (2.29), and with it Theorem 2b |

**Argument**: (2.25) from the recursion of Mathlib's `Nat.stirlingSecond`; (2.24) by sorting the
multinomial theorem for `j^r` by the set of the positive parts. For (2.27), the binomial theorem
writes `(e^x - 1)^j` as a combination of the functions `e^{ix}`, whose coefficients in the powers of
`x` are finite differences of powers at `0`, which are `j! σ_r^{(j)}` by (2.25)
(`fwdDiff_iter_pow_zero`); so `(e^x - 1)^j / j!` is the generating function of the `σ_r^{(j)}` with
a fixed `j`. Multiplied by `λ^j` and summed over `j` they give `e^{λ(e^x - 1)}`, and the double series
converges absolutely, so that the order of the summations may be changed.

Both equations of (2.28) follow from (2.27), as in the paper. The coefficients of the power series
are the derivatives of its sum at `0`, which is the first equation. The function
`e^{λ(e^x - 1)} = ∑ (λ^k / k!) e^{-λ} e^{kx}` has also the power series whose coefficients are the
moments of the Poisson distribution, and the coefficients are unique, which is the second.

These are standard arguments, written for this project; they are not taken from Jordan's book.
