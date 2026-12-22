module

public import Erdos1960.Model.Prob
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Threshold functions

The definitions of the introduction: threshold functions, regular threshold functions with their
distribution function, sharp thresholds, and the relations between them. -/

@[expose] public section

namespace Erdos1960

open Filter Topology

/-- `(A₁(n), A₂(n))` is a pair of sharp threshold functions of the property `P`: both tend
monotonically to `+∞`, `A₂(n) / A₁(n)` tends to `0`, and (3) holds. -/
structure IsSharpThreshold (P : ∀ n, SimpleGraph (Fin n) → Prop) (A₁ A₂ : ℕ → ℝ) : Prop where
  /-- `A₁(n)` is monotone. -/
  monotone₁ : Monotone A₁
  /-- `A₂(n)` is monotone. -/
  monotone₂ : Monotone A₂
  /-- `A₁(n)` tends to `+∞`. -/
  tendsto₁ : Tendsto A₁ atTop atTop
  /-- `A₂(n)` tends to `+∞`. -/
  tendsto₂ : Tendsto A₂ atTop atTop
  /-- `A₂(n)` is of smaller order than `A₁(n)`. -/
  ratio : Tendsto (fun n => A₂ n / A₁ n) atTop (𝓝 0)
  /-- Far below `A₁(n)`, on the scale `A₂(n)`, the probability tends to `0`. -/
  zero : ∀ N : ℕ → ℕ, Admissible N → Tendsto (fun n => (N n - A₁ n) / A₂ n) atTop atBot →
    Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 0)
  /-- Far above `A₁(n)`, on the scale `A₂(n)`, the probability tends to `1`. -/
  one : ∀ N : ℕ → ℕ, Admissible N → Tendsto (fun n => (N n - A₁ n) / A₂ n) atTop atTop →
    Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 1)

/-- (2): `A(n)` is a regular threshold function of `P`, with the threshold distribution function
`F`, a probability distribution function on the positive numbers. -/
structure IsRegularThreshold (P : ∀ n, SimpleGraph (Fin n) → Prop) (A : ℕ → ℝ) (F : ℝ → ℝ) : Prop
    extends IsThreshold P A where
  /-- `F(x)` is not negative. -/
  nonneg : ∀ x, 0 < x → 0 ≤ F x
  /-- `F` is monotone. -/
  monotoneOn : MonotoneOn F (Set.Ioi 0)
  /-- `F(x)` tends to `1` when `x` tends to infinity. -/
  tendsto_one : Tendsto F atTop (𝓝 1)
  /-- The threshold distribution function gives the limit of the probability. -/
  limit : ∀ x, 0 < x → ContinuousAt F x → ∀ N : ℕ → ℕ, Admissible N →
    Tendsto (fun n => N n / A n) atTop (𝓝 x) → Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 (F x))

/-- (5): the pair `(A₁(n), A₂(n))` is a regular sharp threshold of `P`, with the sharp-threshold
distribution function `F`. -/
structure IsRegularSharpThreshold (P : ∀ n, SimpleGraph (Fin n) → Prop) (A₁ A₂ : ℕ → ℝ)
    (F : ℝ → ℝ) : Prop extends IsSharpThreshold P A₁ A₂ where
  /-- `F` is monotone. -/
  monotone : Monotone F
  /-- `F(y)` tends to `0` when `y` tends to `-∞`. -/
  tendsto_zero : Tendsto F atBot (𝓝 0)
  /-- `F(y)` tends to `1` when `y` tends to `+∞`. -/
  tendsto_one : Tendsto F atTop (𝓝 1)
  /-- The sharp-threshold distribution function gives the limit of the probability. -/
  limit : ∀ y, ContinuousAt F y → ∀ N : ℕ → ℕ, Admissible N →
    Tendsto (fun n => (N n - A₁ n) / A₂ n) atTop (𝓝 y) →
    Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 (F y))

variable {P : ∀ n, SimpleGraph (Fin n) → Prop} {A₁ A₂ : ℕ → ℝ}

/-- **(4)** (`eq:4`), first half: below a sharp threshold, by a factor less than `1`, the
probability tends to `0`. -/
theorem equation4_zero (h : IsSharpThreshold P A₁ A₂) {N : ℕ → ℕ} (hN : Admissible N)
    (hlim : limsup (fun n => ((N n / A₁ n : ℝ) : EReal)) atTop < 1) :
    Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 0) := by
  sorry

/-- **(4)** (`eq:4`), second half: above a sharp threshold, by a factor greater than `1`, the
probability tends to `1`. -/
theorem equation4_one (h : IsSharpThreshold P A₁ A₂) {N : ℕ → ℕ} (hN : Admissible N)
    (hlim : 1 < liminf (fun n => ((N n / A₁ n : ℝ) : EReal)) atTop) :
    Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 1) := by
  sorry

/-- **Introduction** (`eq:4:ordinary`). The first function of a pair of sharp threshold functions is
an ordinary threshold function. -/
theorem isThreshold_of_isSharpThreshold (h : IsSharpThreshold P A₁ A₂) : IsThreshold P A₁ := by
  sorry

/-- **Introduction** (`eq:4:degenerate`). The threshold distribution function of the first function
of a pair of sharp threshold functions is the degenerate one, `0` for `x ≤ 1` and `1` for `x > 1`,
and the convergence takes place for every `x ≠ 1`. -/
theorem isRegularThreshold_of_isSharpThreshold (h : IsSharpThreshold P A₁ A₂) :
    IsRegularThreshold P A₁ (fun x => if x ≤ 1 then 0 else 1) := by
  sorry

/-- **Introduction** (`eq:4:convergence`). The convergence to the degenerate distribution function
takes place for every `x ≠ 1`. -/
theorem tendsto_of_isSharpThreshold (h : IsSharpThreshold P A₁ A₂) {x : ℝ} (hx : 0 < x)
    (hx1 : x ≠ 1) {N : ℕ → ℕ} (hN : Admissible N)
    (hlim : Tendsto (fun n => N n / A₁ n) atTop (𝓝 x)) :
    Tendsto (fun n => prob n (N n) (P n)) atTop (𝓝 (if x ≤ 1 then 0 else 1)) := by
  sorry

end Erdos1960
