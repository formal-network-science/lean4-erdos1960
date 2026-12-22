# Jordan 1939

Ch. Jordan, *Calculus of finite differences*, Budapest, 1939 (the paper's [16]).

[`Stirling.lean`](Stirling.lean) states, in the namespace `External.Jordan1939`, the properties of the
Stirling numbers of the second kind that Section 2 uses for the moments of the Poisson distribution:

| Paper | Lean | Statement |
| --- | --- | --- |
| (2.24) | `sum_multinomial` | the sum of the multinomial coefficients with `j` positive parts |
| (2.25) | `pow_eq_sum_stirlingSecond` | a power as a combination of falling factorials |
| (2.27) | `hasSum_exp_exp_sub_one` | the generating function of the polynomials `∑ σ_r^{(j)} λ^j` |
| (2.28) | `sum_stirlingSecond_eq_iteratedDeriv`, `hasSum_poisson_moment` | their values as derivatives and as moments of the Poisson distribution |

**Argument**: (2.25) from the recursion of Mathlib's `Nat.stirlingSecond`; (2.24) by sorting the
multinomial theorem for `j^r` by the set of the positive parts; (2.28) from (2.25) and the factorial
moments of the Poisson distribution; (2.27) from (2.28).
