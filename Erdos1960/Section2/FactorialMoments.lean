module

public import Erdos1960.External.Jordan1939.Stirling
public import Erdos1960.Section2.MomentRecursion

/-! # Section 2: a moment about a point from the factorial moments

Let `F(j)` be the quotient of the factorial moment of the order `j` of a random variable `τ` and of
`a^j`. For the Poisson distribution with mean value `a` it is `1` for every `j`, by (2.28). In
general the `r`-th moment of `τ - a` is the moment of the Poisson distribution and a sum of terms
with the finite differences of `F`. For the powers of `τ` this is (2.26) with Newton's formula for
`F(j)`; the identity for `(τ - a)^r` follows by the binomial theorem, as in (2.29). -/

@[expose] public section

namespace Erdos1960

open Finset
open scoped fwdDiff

/-- The mean value of `f` for the Poisson distribution with mean value `a`. -/
noncomputable def poissonMean (a : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑' x : ℕ, a ^ x * Real.exp (-a) / x.factorial * f x

/-- The factorial moments of the Poisson distribution are the powers of its mean value, by (2.28)
and (2.25). -/
theorem hasSum_poisson_descFactorial (a : ℝ) (j : ℕ) :
    HasSum (fun x : ℕ => a ^ x * Real.exp (-a) / x.factorial * (x.descFactorial j : ℝ))
      (a ^ j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h := poissonCentralMoment_zero a
      have h1 := (summable_poisson_mul_pow a 0 (-a)).hasSum
      simp only [poissonCentralMoment, pow_zero, mul_one] at h h1
      simpa [h] using h1
    have h1 := External.Jordan1939.hasSum_poisson_moment hj a
    have h2 : HasSum (fun x : ℕ => ∑ i ∈ Ico 1 j, (Nat.stirlingSecond j i : ℝ) *
        (a ^ x * Real.exp (-a) / x.factorial * (x.descFactorial i : ℝ)))
        (∑ i ∈ Ico 1 j, (Nat.stirlingSecond j i : ℝ) * a ^ i) :=
      hasSum_sum fun i hi => (ih i (mem_Ico.1 hi).2).mul_left _
    have h3 := h1.sub h2
    have hI : Icc 1 j = insert j (Ico 1 j) := by
      ext i; simp only [mem_Icc, mem_insert, mem_Ico]; omega
    have hj' : j ∉ Ico 1 j := by simp
    rw [hI, sum_insert hj', Nat.stirlingSecond_self, Nat.cast_one, one_mul, add_sub_cancel_right]
      at h3
    refine h3.congr_fun fun x => ?_
    have h4 := External.Jordan1939.pow_eq_sum_stirlingSecond hj (x : ℝ)
    simp only [descPochhammer_eval_eq_descFactorial] at h4
    rw [hI, sum_insert hj', Nat.stirlingSecond_self, Nat.cast_one, one_mul] at h4
    have h5 : ∑ i ∈ Ico 1 j, (Nat.stirlingSecond j i : ℝ) *
        (a ^ x * Real.exp (-a) / x.factorial * (x.descFactorial i : ℝ)) =
          a ^ x * Real.exp (-a) / x.factorial *
            ∑ i ∈ Ico 1 j, (Nat.stirlingSecond j i : ℝ) * (x.descFactorial i : ℝ) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [h4, h5]
    ring

/-- The mean value of the difference `Δ^d x(x - 1) ⋯ (x - j + 1)` for the Poisson distribution. -/
theorem hasSum_poisson_fwdDiff_descFactorial (a : ℝ) (d j : ℕ) :
    HasSum (fun x : ℕ => a ^ x * Real.exp (-a) / x.factorial *
      Δ_[1]^[d] (fun x : ℕ => (x.descFactorial j : ℝ)) x)
      ((j.descFactorial d : ℝ) * a ^ (j - d)) := by
  have h0 : (fun x : ℕ => (x.descFactorial j : ℝ)) =
      (j.factorial : ℝ) • fun x : ℕ => (x.choose j : ℝ) := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  rcases Nat.lt_or_ge j d with h | h
  · have h1 : Δ_[1]^[d] (fun x : ℕ => (x.choose j : ℝ)) = 0 := by
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt h
      have h2 : Δ_[1]^[j] (fun x : ℕ => (x.choose j : ℝ)) = fun _ => 1 := by
        have := fwdDiff_iter_choose (R := ℝ) 0 j
        simpa using this
      rw [show j + e + 1 = e + 1 + j by ring, Function.iterate_add_apply, h2,
        Function.iterate_succ_apply, fwdDiff_const]
      funext x
      simp [fwdDiff_iter_eq_sum_shift]
    rw [h0, Nat.descFactorial_of_lt h]
    simp only [fwdDiff_iter_const_smul, h1, smul_zero, Pi.zero_apply, mul_zero, Nat.cast_zero,
      zero_mul]
    exact hasSum_zero
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := (hasSum_poisson_descFactorial a e).mul_left ((d + e).descFactorial d : ℝ)
    rw [Nat.add_sub_cancel_left]
    refine h1.congr_fun fun x => ?_
    have h2 : (((d + e).factorial : ℕ) : ℝ) = e.factorial * (d + e).descFactorial d := by
      have := Nat.factorial_mul_descFactorial (Nat.le_add_right d e)
      rw [Nat.add_sub_cancel_left] at this
      exact_mod_cast this.symm
    rw [h0, fwdDiff_iter_const_smul, fwdDiff_iter_choose, Pi.smul_apply, smul_eq_mul, h2,
      Nat.descFactorial_eq_factorial_mul_choose x e]
    push_cast
    ring

/-- The mean value of the difference `Δ^d (x - a)^r` for the Poisson distribution, by the binomial
theorem and (2.25). -/
theorem hasSum_poisson_fwdDiff_pow (a : ℝ) (d r : ℕ) :
    HasSum (fun x : ℕ => a ^ x * Real.exp (-a) / x.factorial *
        Δ_[1]^[d] (fun x : ℕ => ((x : ℝ) - a) ^ r) x)
      (∑ i ∈ range (r + 1), (r.choose i : ℝ) * (-a) ^ (r - i) * ∑ j ∈ range (i + 1),
        (Nat.stirlingSecond i j : ℝ) * ((j.descFactorial d : ℝ) * a ^ (j - d))) := by
  have h1 := hasSum_sum (s := range (r + 1)) fun i _ =>
    (hasSum_sum (s := range (i + 1)) fun j _ =>
      (hasSum_poisson_fwdDiff_descFactorial a d j).mul_left (Nat.stirlingSecond i j : ℝ)).mul_left
        ((r.choose i : ℝ) * (-a) ^ (r - i))
  refine h1.congr_fun fun x => ?_
  have h2 : (fun x : ℕ => ((x : ℝ) - a) ^ r) = ∑ i ∈ range (r + 1),
      ((r.choose i : ℝ) * (-a) ^ (r - i)) • ∑ j ∈ range (i + 1),
        (Nat.stirlingSecond i j : ℝ) • fun x : ℕ => (x.descFactorial j : ℝ) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sub_eq_add_neg, add_pow]
    refine sum_congr rfl fun i _ => ?_
    have h3 : (x : ℝ) ^ i = ∑ j ∈ range (i + 1),
        (Nat.stirlingSecond i j : ℝ) * (x.descFactorial j : ℝ) := by
      exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial x i
    rw [← h3]; ring
  rw [h2]
  simp only [fwdDiff_iter_finsetSum, fwdDiff_iter_const_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Newton's formula for a function of an integer. -/
theorem eq_sum_choose_mul_fwdDiff (F : ℕ → ℝ) {j r : ℕ} (h : j ≤ r) :
    F j = ∑ d ∈ range (r + 1), (j.choose d : ℝ) * Δ_[1]^[d] F 0 := by
  have h1 := shift_eq_sum_fwdDiff_iter 1 F j 0
  rw [zero_add, smul_eq_mul, mul_one] at h1
  rw [h1]
  simp only [nsmul_eq_mul]
  refine sum_subset (range_mono (by omega)) fun d _ hd => ?_
  rw [mem_range, not_lt] at hd
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- The moments about `a`, when the factorial moments are `F(j) a^j`: the binomial theorem for
`(τ - a)^r`, with (2.26) for the powers of `τ` and Newton's formula for `F(j)`, gives
`∑ (Δ^d F(0) / d!) a^d ∑ (a^x / x!) e^{-a} Δ^d (x - a)^r`. The term with `d = 0` is the central
moment of the Poisson distribution. -/
theorem sum_choose_mul_sum_stirlingSecond (a : ℝ) (F : ℕ → ℝ) (r : ℕ) :
    ∑ i ∈ range (r + 1), (r.choose i : ℝ) * (-a) ^ (r - i) *
        ∑ j ∈ range (i + 1), (Nat.stirlingSecond i j : ℝ) * (F j * a ^ j) =
      ∑ d ∈ range (r + 1), Δ_[1]^[d] F 0 / d.factorial * (a ^ d *
        poissonMean a (Δ_[1]^[d] fun x : ℕ => ((x : ℝ) - a) ^ r)) := by
  have h1 : ∀ d, a ^ d * poissonMean a (Δ_[1]^[d] fun x : ℕ => ((x : ℝ) - a) ^ r) =
      ∑ i ∈ range (r + 1), (r.choose i : ℝ) * (-a) ^ (r - i) * ∑ j ∈ range (i + 1),
        (Nat.stirlingSecond i j : ℝ) * ((j.descFactorial d : ℝ) * a ^ j) := by
    intro d
    rw [poissonMean, (hasSum_poisson_fwdDiff_pow a d r).tsum_eq, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rcases Nat.lt_or_ge j d with h | h
    · rw [Nat.descFactorial_of_lt h]; simp
    · rw [← Nat.add_sub_cancel' h, pow_add, Nat.add_sub_cancel_left]; ring
  simp only [h1, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  rw [eq_sum_choose_mul_fwdDiff F (show j ≤ r by omega), sum_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  have h2 : (d.factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

end Erdos1960
