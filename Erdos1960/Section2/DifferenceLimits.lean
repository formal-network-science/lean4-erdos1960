module

public import Erdos1960.Section2.MomentRecursion
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.PowerSeries.Derivative

/-! # Section 2: the limits of the differences of the factorial moments

The quotient `F(j)` of the factorial moment of the order `j` of the number of isolated trees and of
`M^j` satisfies `F(j + 1) = F(j) (1 + w(j) / M)`, where `w(j)` is bounded, its first difference
tends to a number `α`, and each further difference is smaller by the factor `1 / M`. Then
`M^{d/2} Δ^d F` tends to `0` for odd `d`, and to `α^{d/2} d! / (2^{d/2} (d/2)!)` for even `d`. These
are the moments of the normal distribution with the variance `α` when `α ≥ 0`. The binomial
convolution of two such sequences adds the variances. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset
open scoped fwdDiff

/-! ### The moments of the normal distribution with the variance `α` -/

/-- The numbers `α^{d/2} d! / (2^{d/2} (d/2)!)` for even `d`, and `0` for odd `d`: the moments of
the normal distribution with the mean value `0` and the variance `α`, when `α ≥ 0`. The number `α`
may be negative here. -/
noncomputable def varianceMoment (α : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | d + 2 => (d + 1) * α * varianceMoment α d

/-- For the variance `L ≥ 0` these are the moments of the normal distribution, times `L^{r/2}`. -/
theorem varianceMoment_eq {L : ℝ} (hL : 0 ≤ L) (r : ℕ) :
    varianceMoment L r = √L ^ r * normalMoment r := by
  induction r using Nat.twoStepInduction with
  | zero => simp [varianceMoment, normalMoment_zero]
  | one => simp [varianceMoment, normalMoment_one]
  | more d ih _ =>
    rw [varianceMoment, ih, normalMoment_add_two, pow_add, Real.sq_sqrt hL]; ring

/-- The exponential generating function of the numbers `Erdos1960.varianceMoment`. -/
private noncomputable def momentSeries (α : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun d => varianceMoment α d / d.factorial

open PowerSeries in
/-- The generating function `f = e^{αx²/2}` satisfies `f' = α x f`. -/
private theorem derivative_momentSeries (α : ℝ) :
    d⁄dX (momentSeries α) = C α * X * momentSeries α := by
  ext d
  rw [coeff_derivative, momentSeries, coeff_mk, mul_assoc, coeff_C_mul]
  rcases d with _ | d
  · simp [varianceMoment]
  · rw [coeff_succ_X_mul, coeff_mk, varianceMoment, Nat.factorial_succ (d + 1),
      Nat.factorial_succ d]
    push_cast
    have : (d.factorial : ℝ) ≠ 0 := by positivity
    field_simp

open PowerSeries in
/-- The binomial convolution of the two sequences of moments adds the variances. -/
theorem sum_choose_mul_varianceMoment (α β : ℝ) (r : ℕ) :
    ∑ d ∈ range (r + 1), (r.choose d : ℝ) * varianceMoment α d * varianceMoment β (r - d) =
      varianceMoment (α + β) r := by
  set P : PowerSeries ℝ := momentSeries α * momentSeries β with hP
  have h1 : d⁄dX P = C (α + β) * X * P := by
    rw [hP, Derivation.leibniz, derivative_momentSeries, derivative_momentSeries, map_add]
    simp only [smul_eq_mul]
    ring
  have h2 : ∀ r, coeff r P * r.factorial = varianceMoment (α + β) r := by
    intro r
    induction r using Nat.twoStepInduction with
    | zero => simp [hP, momentSeries, varianceMoment]
    | one =>
      have h3 := congrArg (coeff 0) h1
      rw [coeff_derivative, mul_assoc, coeff_C_mul] at h3
      simp at h3
      simp [h3, varianceMoment]
    | more d ih _ =>
      have h3 := congrArg (coeff (d + 1)) h1
      rw [coeff_derivative, mul_assoc, coeff_C_mul, coeff_succ_X_mul] at h3
      rw [varianceMoment, ← ih, Nat.factorial_succ (d + 1), Nat.factorial_succ d]
      push_cast at h3 ⊢
      linear_combination ((d + 1) * d.factorial : ℝ) * h3
  rw [← h2, hP, coeff_mul, sum_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun d hd => ?_
  have hd : d ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hd)
  simp only [momentSeries, coeff_mk]
  have h3 : (r.factorial : ℝ) = r.choose d * d.factorial * (r - d).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hd).symm
  rw [h3]
  field_simp

/-! ### The differences of a product -/

/-- Leibniz's rule for the finite differences of a product. -/
theorem fwdDiff_iter_mul (f g : ℕ → ℝ) (n j : ℕ) :
    Δ_[1]^[n] (fun j => f j * g j) j =
      ∑ a ∈ range (n + 1), (n.choose a : ℝ) * (Δ_[1]^[a] f j * Δ_[1]^[n - a] g (j + a)) := by
  induction n generalizing f g j with
  | zero => simp
  | succ n ih =>
    have h1 : Δ_[1] (fun j => f j * g j) =
        (fun j => Δ_[1] f j * g (j + 1)) + fun j => f j * Δ_[1] g j := by
      funext j; simp only [fwdDiff, Pi.add_apply]; ring
    rw [Function.iterate_succ_apply, h1, fwdDiff_iter_add, Pi.add_apply,
      ih (Δ_[1] f) (fun j => g (j + 1)), ih f (Δ_[1] g),
      sum_choose_succ_mul (fun a b => Δ_[1]^[a] f j * Δ_[1]^[b] g (j + a)) n, add_comm]
    congr 1
    · refine sum_congr rfl fun a ha => ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.1 (mem_range.1 ha)), Function.iterate_succ_apply]
    · refine sum_congr rfl fun a _ => ?_
      rw [fwdDiff_iter_comp_add, ← Function.iterate_succ_apply, add_assoc]

/-! ### The limits -/

variable {ι : Type*} {l : Filter ι} {M : ι → ℝ} {w F : ι → ℕ → ℝ} {α : ℝ}

/-- When `F(0) = 1` and `F(j + 1) = F(j) (1 + w(j) / M)`, with `M → ∞`, bounded `w(j)`, the limit
`α` of the first difference of `w`, and the bounds `M^{-m}` for its differences of the order
`m + 1`, the numbers `M^{d/2} Δ^d F(j)` have the limits `Erdos1960.varianceMoment`. In Leibniz's
rule for the difference of the order `d` of `F w / M` only the term with the first difference of `w`
remains. -/
theorem tendsto_fwdDiff_of_step (hM : Tendsto M l atTop) (h0 : ∀ᶠ i in l, F i 0 = 1)
    (hF : ∀ j, ∀ᶠ i in l, F i (j + 1) = F i j * (1 + w i j / M i))
    (hw : ∀ j, (fun i => w i j) =O[l] fun _ => (1 : ℝ))
    (hw1 : ∀ j, Tendsto (fun i => Δ_[1] (w i) j) l (𝓝 α))
    (hw2 : ∀ m j, (fun i => Δ_[1]^[m + 1] (w i) j) =O[l] fun i => (M i)⁻¹ ^ m) (d : ℕ) :
    ∀ j, Tendsto (fun i => √(M i) ^ d * Δ_[1]^[d] (F i) j) l (𝓝 (varianceMoment α d)) := by
  have hMi : Tendsto (fun i => (M i)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hM
  have hs : Tendsto (fun i => (√(M i))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hM)
  have hpos : ∀ᶠ i in l, 0 < M i := hM.eventually_gt_atTop 0
  -- the difference of the order `d + 1`, by Leibniz's rule
  have key : ∀ d j, ∀ᶠ i in l, √(M i) ^ (d + 1) * Δ_[1]^[d + 1] (F i) j =
      ∑ a ∈ range (d + 1), (d.choose a : ℝ) * ((√(M i))⁻¹ * √(M i) ^ a * Δ_[1]^[a] (w i) j) *
        (√(M i) ^ (d - a) * Δ_[1]^[d - a] (F i) (j + a)) := by
    intro d j
    have h1 : ∀ᶠ i in l, ∀ a ∈ range (d + 1),
        F i (j + a + 1) = F i (j + a) * (1 + w i (j + a) / M i) :=
      (eventually_all_finset _).2 fun a _ => hF _
    filter_upwards [h1, hpos] with i h1 hi
    have h2 : Δ_[1]^[d + 1] (F i) j = (M i)⁻¹ * Δ_[1]^[d] (fun j => w i j * F i j) j := by
      rw [Function.iterate_succ_apply, fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift,
        mul_sum]
      refine sum_congr rfl fun a ha => ?_
      simp only [fwdDiff, smul_eq_mul, mul_one, zsmul_eq_mul]
      rw [h1 a ha]
      ring
    have h3 : √(M i) ≠ 0 := (Real.sqrt_pos.2 hi).ne'
    have h4 : (M i)⁻¹ = (√(M i))⁻¹ * (√(M i))⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hi.le]
    rw [h2, fwdDiff_iter_mul, mul_sum, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have ha : a ≤ d := Nat.lt_succ_iff.1 (mem_range.1 ha)
    have h5 : √(M i) ^ (d + 1) * (M i)⁻¹ = (√(M i))⁻¹ * (√(M i) ^ a * √(M i) ^ (d - a)) := by
      rw [← pow_add, Nat.add_sub_cancel' ha, pow_succ, h4]; field_simp
    linear_combination ((d.choose a : ℝ) * (Δ_[1]^[a] (w i) j * Δ_[1]^[d - a] (F i) (j + a))) * h5
  -- the factors with the differences of `w`
  have hw' : ∀ a j, a ≠ 1 →
      Tendsto (fun i => (√(M i))⁻¹ * √(M i) ^ a * Δ_[1]^[a] (w i) j) l (𝓝 0) := by
    intro a j ha
    rcases a with _ | _ | a
    · have h1 := (isBigO_refl (fun i => (√(M i))⁻¹) l).mul (hw j)
      refine (h1.trans_tendsto (by simpa using hs)).congr fun i => ?_
      simp
    · exact absurd rfl ha
    · have h1 := (isBigO_refl (fun i => (√(M i))⁻¹ * √(M i) ^ (a + 2)) l).mul (hw2 (a + 1) j)
      have h2 := hs.pow (a + 1)
      rw [zero_pow (Nat.succ_ne_zero a)] at h2
      refine h1.trans_tendsto (h2.congr' ?_)
      filter_upwards [hpos] with i hi
      have h3 : √(M i) ≠ 0 := (Real.sqrt_pos.2 hi).ne'
      have h4 : (M i)⁻¹ = (√(M i))⁻¹ * (√(M i))⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hi.le]
      rw [h4, mul_pow, inv_pow]
      field_simp
      ring
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j
    rcases d with _ | _ | d
    · -- `F(j)` tends to `1`
      simp only [pow_zero, Function.iterate_zero, id, one_mul, varianceMoment]
      induction j with
      | zero => exact tendsto_const_nhds.congr' (h0.mono fun i h => h.symm)
      | succ j ihj =>
        have h1 : Tendsto (fun i => w i j / M i) l (𝓝 0) := by
          have := (hw j).mul (isBigO_refl (fun i => (M i)⁻¹) l)
          exact this.trans_tendsto (by simpa using hMi)
        have h2 := ihj.mul (h1.const_add 1)
        rw [add_zero, one_mul] at h2
        exact h2.congr' ((hF j).mono fun i h => h.symm)
    · have h1 := (hw' 0 j zero_ne_one).mul (ih 0 (by omega) j)
      rw [zero_mul] at h1
      refine h1.congr' ((key 0 j).mono fun i h => ?_)
      simp only [h]; simp
    · have h1 : Tendsto (fun i => ∑ a ∈ range (d + 1 + 1), ((d + 1).choose a : ℝ) *
          ((√(M i))⁻¹ * √(M i) ^ a * Δ_[1]^[a] (w i) j) *
            (√(M i) ^ (d + 1 - a) * Δ_[1]^[d + 1 - a] (F i) (j + a))) l
          (𝓝 (∑ a ∈ range (d + 1 + 1), if a = 1 then (d + 1) * α * varianceMoment α d else 0)) := by
        refine tendsto_finsetSum _ fun a _ => ?_
        split_ifs with ha
        · subst ha
          have h2 := ((hw1 j).const_mul ((d + 1 : ℕ) : ℝ)).mul (ih d (by omega) (j + 1))
          push_cast at h2
          refine h2.congr' ?_
          filter_upwards [hpos] with i hi
          have h3 : √(M i) ≠ 0 := (Real.sqrt_pos.2 hi).ne'
          rw [Nat.choose_one_right, pow_one, inv_mul_cancel₀ h3, one_mul, Nat.add_sub_cancel,
            Function.iterate_one]
          push_cast
          ring
        · have h2 := ((hw' a j ha).const_mul ((d + 1).choose a : ℝ)).mul
            (ih (d + 1 - a) (by omega) (j + a))
          rwa [mul_zero, zero_mul] at h2
      rw [sum_ite_eq', ite_eq_left (by simp)] at h1
      rw [varianceMoment]
      exact h1.congr' ((key (d + 1) j).mono fun i h => h.symm)

end Erdos1960
