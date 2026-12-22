module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Stirling numbers of the second kind

Ch. Jordan, *Calculus of finite differences*, second edition, Chelsea, New York, 1950: the formulas
for the Stirling numbers of the second kind that the paper takes from pages 168, 176 and 202, and
the moments of the Poisson law, which they give. -/

@[expose] public section

namespace External.Jordan1950

open Finset Nat

/-- **(2.24)** (`eq:2.24`), [16], p. 176. The sum of the multinomial coefficients with `j` positive
parts is `j!` times the Stirling number of the second kind. -/
theorem sum_multinomial (r j : ℕ) :
    ∑ h ∈ (piAntidiag (univ : Finset (Fin j)) r) with ∀ i, 1 ≤ h i, multinomial univ h =
      j ! * stirlingSecond r j := by
  sorry

/-- **(2.25)** (`eq:2.25`), [16], p. 168: the definition of the Stirling numbers of the second
kind. -/
theorem pow_eq_sum_stirlingSecond {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    x ^ r = ∑ j ∈ Icc 1 r, (stirlingSecond r j : ℝ) * (descPochhammer ℝ j).eval x := by
  sorry

/-- **(2.27)** (`eq:2.27`), [16], p. 202: the generating function of the polynomials
`∑ σ_r^{(j)} λ^j`. -/
theorem hasSum_exp_exp_sub_one (a x : ℝ) :
    HasSum (fun r : ℕ => x ^ (r + 1) / (r + 1)! *
      ∑ j ∈ Icc 1 (r + 1), (stirlingSecond (r + 1) j : ℝ) * a ^ j)
      (Real.exp (a * (Real.exp x - 1)) - 1) := by
  sorry

/-- **(2.28)** (`eq:2.28:deriv`), first equation. -/
theorem sum_stirlingSecond_eq_iteratedDeriv {r : ℕ} (hr : 1 ≤ r) (a : ℝ) :
    ∑ j ∈ Icc 1 r, (stirlingSecond r j : ℝ) * a ^ j =
      iteratedDeriv r (fun x => Real.exp (a * (Real.exp x - 1))) 0 := by
  sorry

/-- **(2.28)** (`eq:2.28:moment`), second equation: `∑ σ_r^{(j)} λ^j` is the `r`-th moment of the
Poisson law with mean value `λ`. -/
theorem hasSum_poisson_moment {r : ℕ} (hr : 1 ≤ r) (a : ℝ) :
    HasSum (fun k : ℕ => a ^ k / k ! * Real.exp (-a) * (k : ℝ) ^ r)
      (∑ j ∈ Icc 1 r, (stirlingSecond r j : ℝ) * a ^ j) := by
  sorry

end External.Jordan1950
