module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Stirling numbers of the second kind

Ch. Jordan, *Calculus of finite differences*, Budapest, 1939 (the paper's [16]): the formulas
for the Stirling numbers of the second kind that the paper takes from pages 168, 176 and 202, and
the moments of the Poisson law, which they give. -/

@[expose] public section

namespace External.Jordan1939

open Finset Nat
open scoped fwdDiff

/-- `n^r = ∑ j! S(r, j)`, summed over the subsets of a set of `n` elements, where `j` is the number
of the elements of the subset. -/
private theorem card_pow_eq_sum_powerset {ι : Type*} (T : Finset ι) (r : ℕ) :
    #T ^ r = ∑ U ∈ T.powerset, (#U)! * stirlingSecond r #U := by
  rw [Finset.sum_powerset_apply_card (fun j => j ! * stirlingSecond r j),
    pow_eq_sum_stirlingSecond_mul_descFactorial]
  have h1 : ∀ j, (#T).choose j • (j ! * stirlingSecond r j) =
      stirlingSecond r j * (#T).descFactorial j := fun j => by
    rw [descFactorial_eq_factorial_mul_choose, smul_eq_mul]; ring
  simp_rw [h1]
  rcases le_total (#T) r with h | h
  · refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_).symm
    rw [descFactorial_eq_zero_iff_lt.2 (by simpa using hj), mul_zero]
  · refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    rw [stirlingSecond_eq_zero_of_lt (by simpa using hj), zero_mul]

/-- The sum of the multinomial coefficients with positive parts, over a finite index set. The
multinomial theorem gives `n^r` as the sum over all parts; it is sorted by the set of the positive
parts, and compared with `n^r = ∑ j! S(r, j)` summed over the subsets. -/
private theorem sum_multinomial_pos {ι : Type*} [DecidableEq ι] (r : ℕ) (T : Finset ι) :
    ∑ h ∈ piAntidiag T r with ∀ i ∈ T, 1 ≤ h i, multinomial T h =
      (#T)! * stirlingSecond r #T := by
  induction T using Finset.strongInduction with
  | H T ih =>
  have h1 : #T ^ r = ∑ U ∈ T.powerset,
      ∑ h ∈ piAntidiag U r with ∀ i ∈ U, 1 ≤ h i, multinomial U h := by
    have h2 := Finset.sum_pow_eq_sum_piAntidiag T (fun _ => 1) r
    simp only [sum_const, smul_eq_mul, mul_one, one_pow, prod_const_one] at h2
    rw [h2, ← Finset.sum_fiberwise_of_maps_to (t := T.powerset)
      (g := fun h : ι → ℕ => T.filter fun i => 1 ≤ h i)
      fun h _ => mem_powerset.2 (filter_subset _ _)]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hU := mem_powerset.1 hU
    have h3 : ∀ h : ι → ℕ, h ∈ piAntidiag T r → T.filter (fun i => 1 ≤ h i) = U →
        ∀ i, i ∉ U → h i = 0 := by
      intro h hh hhU i hi
      by_contra h0
      have : i ∈ T := (mem_piAntidiag.1 hh).2 i h0
      exact hi (hhU ▸ mem_filter.2 ⟨this, Nat.one_le_iff_ne_zero.2 h0⟩)
    refine Finset.sum_congr ?_ ?_
    · ext h
      simp only [mem_filter]
      constructor
      · rintro ⟨hh, hhU⟩
        have h0 := h3 h hh hhU
        refine ⟨mem_piAntidiag.2 ⟨?_, fun i hi => ?_⟩, fun i hi => ?_⟩
        · rw [← (mem_piAntidiag.1 hh).1]
          exact Finset.sum_subset hU fun i _ hi => h0 i hi
        · by_contra h; exact hi (h0 i h)
        · rw [← hhU] at hi; exact (mem_filter.1 hi).2
      · rintro ⟨hh, hhU⟩
        have h0 : ∀ i, i ∉ U → h i = 0 := fun i hi => by
          by_contra h; exact hi ((mem_piAntidiag.1 hh).2 i h)
        refine ⟨mem_piAntidiag.2 ⟨?_, fun i hi => hU ((mem_piAntidiag.1 hh).2 i hi)⟩, ?_⟩
        · rw [← (mem_piAntidiag.1 hh).1]
          exact (Finset.sum_subset hU fun i _ hi => h0 i hi).symm
        · ext i
          simp only [mem_filter]
          refine ⟨fun hi => ?_, fun hi => ⟨hU hi, hhU i hi⟩⟩
          by_contra h
          have := h0 i h
          omega
    · intro h hh
      simp only [mem_filter] at hh
      have h0 : ∀ i, i ∉ U → h i = 0 := fun i hi => by
        by_contra h; exact hi ((mem_piAntidiag.1 hh.1).2 i h)
      exact (multinomial_congr_of_sdiff hU (fun i hi => h0 i (mem_sdiff.1 hi).2)
        fun i _ => rfl).symm
  rw [card_pow_eq_sum_powerset, ← Finset.add_sum_erase _ _ (mem_powerset_self T),
    ← Finset.add_sum_erase _ _ (mem_powerset_self T)] at h1
  have h2 : ∑ U ∈ T.powerset.erase T, (#U)! * stirlingSecond r #U = ∑ U ∈ T.powerset.erase T,
      ∑ h ∈ piAntidiag U r with ∀ i ∈ U, 1 ≤ h i, multinomial U h := by
    refine Finset.sum_congr rfl fun U hU => (ih U ?_).symm
    rw [mem_erase, mem_powerset] at hU
    exact hU.2.ssubset_of_ne hU.1
  rw [h2] at h1
  exact (Nat.add_right_cancel h1).symm

/-- **(2.24)** (`eq:2.24`), [16], p. 176. The sum of the multinomial coefficients with `j` positive
parts is `j!` times the Stirling number of the second kind. The proof sorts the terms of the
multinomial theorem for `j^r` by the set of the positive parts. -/
theorem sum_multinomial (r j : ℕ) :
    ∑ h ∈ (piAntidiag (univ : Finset (Fin j)) r) with ∀ i, 1 ≤ h i, multinomial univ h =
      j ! * stirlingSecond r j := by
  simpa using sum_multinomial_pos r (univ : Finset (Fin j))

/-- For `r ≥ 1` the term with `j = 0` vanishes. -/
private theorem sum_Icc_eq_sum_range {r : ℕ} (hr : 1 ≤ r) (f : ℕ → ℝ) :
    ∑ j ∈ Icc 1 r, (stirlingSecond r j : ℝ) * f j =
      ∑ j ∈ range (r + 1), (stirlingSecond r j : ℝ) * f j := by
  refine Finset.sum_subset (fun j hj => ?_) fun j _ hj => ?_
  · simp only [mem_Icc, mem_range] at hj ⊢; omega
  · obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have : j = 0 := by simp only [mem_Icc, mem_range] at *; omega
    rw [this, stirlingSecond_succ_zero, Nat.cast_zero, zero_mul]

/-- **(2.25)** (`eq:2.25`), [16], p. 168: the definition of the Stirling numbers of the second
kind. -/
theorem pow_eq_sum_stirlingSecond {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    x ^ r = ∑ j ∈ Icc 1 r, (stirlingSecond r j : ℝ) * (descPochhammer ℝ j).eval x := by
  rw [sum_Icc_eq_sum_range hr]
  -- both sides are polynomials, which agree at the natural numbers
  have h1 : (Polynomial.X ^ r : Polynomial ℝ) =
      ∑ j ∈ range (r + 1), Polynomial.C (stirlingSecond r j : ℝ) * descPochhammer ℝ j := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_)
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      descPochhammer_eval_eq_descFactorial]
    exact_mod_cast pow_eq_sum_stirlingSecond_mul_descFactorial n r
  have h2 := congrArg (Polynomial.eval x) h1
  simpa [Polynomial.eval_finsetSum] using h2

/-- The derivatives at `0` of the sum of a power series that converges everywhere. -/
private theorem coeff_eq_iteratedDeriv {c : ℕ → ℝ} {f : ℝ → ℝ}
    (h : ∀ x, HasSum (fun r => x ^ r / r ! * c r) (f x)) (r : ℕ) : c r = iteratedDeriv r f 0 := by
  have h1 : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℝ fun r => c r / (r ! : ℝ)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Filter.Eventually.of_forall fun x => ?_
    rw [zero_add]
    refine (h x).congr_fun fun r => ?_
    rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    ring
  have h2 := h1.eq_formalMultilinearSeries h1.analyticAt.hasFPowerSeriesAt
  have h3 := congrArg (fun p => FormalMultilinearSeries.coeff p r) h2
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h3
  exact (div_left_inj₀ (by positivity)).1 h3

/-- The series of the exponential function. -/
private theorem hasSum_exp (t : ℝ) : HasSum (fun r : ℕ => t ^ r / r !) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t

/-- `j! σ_r^{(j)}` is the difference of the order `j` of the function `n ↦ n^r` at `0`, by the
definition (2.25). -/
theorem fwdDiff_iter_pow_zero (r j : ℕ) :
    Δ_[1]^[j] (fun n : ℕ => (n : ℝ) ^ r) 0 = j ! * stirlingSecond r j := by
  have h1 : (fun n : ℕ => (n : ℝ) ^ r) = ∑ i ∈ range (r + 1),
      ((i ! : ℝ) * stirlingSecond r i) • fun n : ℕ => (n.choose i : ℝ) := by
    funext n
    rw [Finset.sum_apply]
    have h2 : (n : ℝ) ^ r = ∑ i ∈ range (r + 1), (stirlingSecond r i : ℝ) * n.descFactorial i := by
      exact_mod_cast pow_eq_sum_stirlingSecond_mul_descFactorial n r
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [descFactorial_eq_factorial_mul_choose, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [h1, fwdDiff_iter_finsetSum, Finset.sum_apply]
  simp only [fwdDiff_iter_const_smul, Pi.smul_apply, fwdDiff_iter_choose_zero, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_range]
  split_ifs with h
  · rfl
  · rw [stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- The generating function of the Stirling numbers with the same lower index `j`:
`(e^x - 1)^j / j! = ∑ σ_r^{(j)} x^r / r!`. The binomial theorem gives `(e^x - 1)^j` as a sum of
exponential functions, and the coefficients of their series are differences of powers. -/
private theorem hasSum_stirlingSecond (j : ℕ) (x : ℝ) :
    HasSum (fun r : ℕ => (stirlingSecond r j : ℝ) * (x ^ r / r !))
      ((Real.exp x - 1) ^ j / j !) := by
  have h1 : (Real.exp x - 1) ^ j =
      ∑ i ∈ range (j + 1), (-1 : ℝ) ^ (j - i) * j.choose i * Real.exp (i * x) := by
    rw [sub_eq_add_neg, add_pow]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.exp_natCast_mul]; ring
  have h2 := (hasSum_sum (s := range (j + 1)) fun i _ =>
    (hasSum_exp (i * x)).mul_left ((-1 : ℝ) ^ (j - i) * j.choose i)).div_const (j ! : ℝ)
  rw [← h1] at h2
  refine h2.congr_fun fun r => ?_
  have h3 : (j ! : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff h3, show (stirlingSecond r j : ℝ) * (x ^ r / r !) * j ! =
    ((j ! : ℝ) * stirlingSecond r j) * (x ^ r / r !) by ring, ← fwdDiff_iter_pow_zero,
    fwdDiff_iter_eq_sum_shift, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zero_add, smul_eq_mul, mul_one, zsmul_eq_mul]
  push_cast
  rw [mul_pow]; ring

/-- The terms of the double series of (2.27). -/
private noncomputable def term (a x : ℝ) (q : ℕ × ℕ) : ℝ :=
  (stirlingSecond q.2 q.1 : ℝ) * (x ^ q.2 * a ^ q.1 / q.2 !)

/-- The sum of the terms with the same lower index. -/
private theorem hasSum_term (a x : ℝ) (j : ℕ) :
    HasSum (fun r => term a x (j, r)) ((a * (Real.exp x - 1)) ^ j / j !) := by
  have h1 := (hasSum_stirlingSecond j x).mul_left (a ^ j)
  rw [show a ^ j * ((Real.exp x - 1) ^ j / j !) = (a * (Real.exp x - 1)) ^ j / (j !) by
    rw [mul_pow]; ring] at h1
  exact h1.congr_fun fun r => by simp only [term]; ring

/-- The double series of (2.27) converges absolutely. -/
private theorem summable_term (a x : ℝ) : Summable (term a x) := by
  rw [← summable_norm_iff]
  have h1 : (fun q => ‖term a x q‖) = term |a| |x| := by
    funext q; simp [term]
  rw [h1, summable_prod_of_nonneg fun q => by simp only [term, Pi.zero_apply]; positivity]
  refine ⟨fun j => (hasSum_term |a| |x| j).summable, ?_⟩
  simp_rw [fun j => (hasSum_term |a| |x| j).tsum_eq]
  exact (hasSum_exp _).summable

/-- **(2.27)** (`eq:2.27`), [16], p. 202: the generating function of the polynomials
`∑ σ_r^{(j)} λ^j`. The double series over `j ≥ 1` and `r ≥ j` converges absolutely; summed first
over `r` and then over `j`, and with the order of the summations changed, it is
`e^{λ(e^x - 1)} - 1`. For a fixed `j` the sum over `r` is `λ^j (e^x - 1)^j / j!`. -/
theorem hasSum_exp_exp_sub_one (a x : ℝ) :
    (Summable fun q : ℕ × ℕ => (stirlingSecond (q.1 + 1 + q.2) (q.1 + 1) : ℝ) *
      (x ^ (q.1 + 1 + q.2) * a ^ (q.1 + 1) / (q.1 + 1 + q.2)!)) ∧
    HasSum (fun j : ℕ => ∑' i : ℕ, (stirlingSecond (j + 1 + i) (j + 1) : ℝ) *
      (x ^ (j + 1 + i) * a ^ (j + 1) / (j + 1 + i)!)) (Real.exp (a * (Real.exp x - 1)) - 1) ∧
    HasSum (fun r : ℕ => x ^ (r + 1) / (r + 1)! *
      ∑ j ∈ Icc 1 (r + 1), (stirlingSecond (r + 1) j : ℝ) * a ^ j)
      (Real.exp (a * (Real.exp x - 1)) - 1) := by
  have hs := summable_term a x
  refine ⟨?_, ?_, ?_⟩
  · refine (hs.comp_injective (i := fun q : ℕ × ℕ => (q.1 + 1, q.1 + 1 + q.2)) ?_).congr
      fun q => rfl
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · -- the terms with `r < j` vanish
    have h1 := (hasSum_nat_add_iff' 1).2 (hasSum_exp (a * (Real.exp x - 1)))
    simp only [Finset.sum_range_one, pow_zero, factorial_zero, Nat.cast_one, div_one] at h1
    refine h1.congr_fun fun j => ?_
    have h2 := (hasSum_nat_add_iff' (j + 1)).2 (hasSum_term a x (j + 1))
    rw [Finset.sum_eq_zero fun r hr => by
      rw [term, stirlingSecond_eq_zero_of_lt (mem_range.1 hr), Nat.cast_zero, zero_mul],
      sub_zero] at h2
    rw [← h2.tsum_eq]
    exact tsum_congr fun i => by simp only [term]; rw [add_comm i (j + 1)]
  · have h1 : HasSum (term a x) (Real.exp (a * (Real.exp x - 1))) := by
      have h2 := hs.hasSum.prod_fiberwise fun j => hasSum_term a x j
      rw [← h2.unique (hasSum_exp _)]
      exact hs.hasSum
    have h2 : HasSum (fun r : ℕ => ∑ j ∈ range (r + 1), term a x (j, r))
        (Real.exp (a * (Real.exp x - 1))) := by
      refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 h1).prod_fiberwise fun r => ?_
      refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
      rw [mem_range] at hj
      simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, term]
      rw [stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    have h3 := (hasSum_nat_add_iff' 1).2 h2
    rw [show ∑ i ∈ range 1, ∑ j ∈ range (i + 1), term a x (j, i) = 1 by simp [term]] at h3
    refine h3.congr_fun fun r => ?_
    rw [sum_Icc_eq_sum_range (Nat.le_add_left 1 r), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [term]; ring

/-- The series (2.27) with its constant term: the coefficient of `x^r / r!` is `1` for `r = 0`, and
`∑ σ_r^{(j)} λ^j` for `r ≥ 1`. -/
private theorem hasSum_exp_exp (a x : ℝ) :
    HasSum (fun r : ℕ => x ^ r / r ! *
      if r = 0 then 1 else ∑ j ∈ Icc 1 r, (stirlingSecond r j : ℝ) * a ^ j)
      (Real.exp (a * (Real.exp x - 1))) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa using (hasSum_exp_exp_sub_one a x).2.2

/-- **(2.28)** (`eq:2.28:deriv`), first equation: the coefficients of the power series (2.27) are
the derivatives of its sum at `0`. -/
theorem sum_stirlingSecond_eq_iteratedDeriv {r : ℕ} (hr : 1 ≤ r) (a : ℝ) :
    ∑ j ∈ Icc 1 r, (stirlingSecond r j : ℝ) * a ^ j =
      iteratedDeriv r (fun x => Real.exp (a * (Real.exp x - 1))) 0 := by
  have h1 := coeff_eq_iteratedDeriv (hasSum_exp_exp a) r
  rwa [ite_eq_right (by omega)] at h1

/-- The exponential series of `e^{λ e^x}` in the powers of `e^x`, and then of `x`:
`e^{λ(e^x - 1)} = ∑ (x^r / r!) ∑ (λ^k / k!) e^{-λ} k^r`, and the inner series converge. -/
private theorem hasSum_exp_exp_poisson (a : ℝ) :
    (∀ r : ℕ, Summable fun k : ℕ => a ^ k / k ! * Real.exp (-a) * (k : ℝ) ^ r) ∧
    ∀ x : ℝ, HasSum (fun r : ℕ => x ^ r / r ! *
      ∑' k : ℕ, a ^ k / k ! * Real.exp (-a) * (k : ℝ) ^ r) (Real.exp (a * (Real.exp x - 1))) := by
  let u : ℝ → ℕ × ℕ → ℝ := fun x q => a ^ q.1 / q.1 ! * Real.exp (-a) * ((q.1 * x) ^ q.2 / q.2 !)
  have hk : ∀ (x : ℝ) (k : ℕ), HasSum (fun r => u x (k, r))
      (Real.exp (-a) * ((a * Real.exp x) ^ k / k !)) := fun x k => by
    have h1 := (hasSum_exp (k * x)).mul_left (a ^ k / k ! * Real.exp (-a))
    rwa [show a ^ k / k ! * Real.exp (-a) * Real.exp (k * x) =
      Real.exp (-a) * ((a * Real.exp x) ^ k / k !) by
        rw [Real.exp_natCast_mul, mul_pow]; ring] at h1
  have hsum : ∀ x, Summable (u x) := fun x => by
    rw [← summable_norm_iff, summable_prod_of_nonneg fun _ => norm_nonneg _]
    have hnorm : ∀ k : ℕ, HasSum (fun r => ‖u x (k, r)‖)
        (Real.exp (-a) * ((|a| * Real.exp |x|) ^ k / k !)) := fun k => by
      have h1 := (hasSum_exp (k * |x|)).mul_left (|a| ^ k / k ! * Real.exp (-a))
      rw [show |a| ^ k / k ! * Real.exp (-a) * Real.exp (k * |x|) =
        Real.exp (-a) * ((|a| * Real.exp |x|) ^ k / k !) by
          rw [Real.exp_natCast_mul, mul_pow]; ring] at h1
      exact h1.congr_fun fun r => by simp [u]
    refine ⟨fun k => (hnorm k).summable, ?_⟩
    simp_rw [fun k => (hnorm k).tsum_eq]
    exact ((hasSum_exp _).mul_left _).summable
  have hswap : ∀ x, Summable (u x ∘ (Equiv.prodComm ℕ ℕ)) := fun x =>
    (Equiv.prodComm ℕ ℕ).summable_iff.2 (hsum x)
  have hterm : ∀ (x : ℝ) (r k : ℕ), (u x ∘ (Equiv.prodComm ℕ ℕ)) (r, k) =
      x ^ r / r ! * (a ^ k / k ! * Real.exp (-a) * (k : ℝ) ^ r) := fun x r k => by
    simp only [u, Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, mul_pow]; ring
  refine ⟨fun r => ?_, fun x => ?_⟩
  · have h1 := ((hswap 1).prod_factor r).mul_left (r ! : ℝ)
    refine h1.congr fun k => ?_
    rw [hterm, one_pow, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  · have h1 : HasSum (u x) (Real.exp (a * (Real.exp x - 1))) := by
      have h2 := (hsum x).hasSum.prod_fiberwise (hk x)
      have h3 := h2.unique ((hasSum_exp (a * Real.exp x)).mul_left (Real.exp (-a)))
      rw [show a * (Real.exp x - 1) = -a + a * Real.exp x by ring, Real.exp_add, ← h3]
      exact (hsum x).hasSum
    refine (((Equiv.prodComm ℕ ℕ).hasSum_iff.2 h1).prod_fiberwise fun r =>
      ((hswap x).prod_factor r).hasSum).congr_fun fun r => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun k => (hterm x r k).symm

/-- **(2.28)** (`eq:2.28:moment`), second equation: `∑ σ_r^{(j)} λ^j` is the `r`-th moment of the
Poisson law with mean value `λ`. The moments are the coefficients of the power series of
`e^{λ(e^x - 1)} = ∑ (λ^k / k!) e^{-λ} e^{kx}`, which (2.27) gives too. -/
theorem hasSum_poisson_moment {r : ℕ} (hr : 1 ≤ r) (a : ℝ) :
    HasSum (fun k : ℕ => a ^ k / k ! * Real.exp (-a) * (k : ℝ) ^ r)
      (∑ j ∈ Icc 1 r, (stirlingSecond r j : ℝ) * a ^ j) := by
  obtain ⟨h1, h2⟩ := hasSum_exp_exp_poisson a
  have h3 := coeff_eq_iteratedDeriv (hasSum_exp_exp a) r
  rw [ite_eq_right (by omega), ← coeff_eq_iteratedDeriv h2 r] at h3
  rw [h3]
  exact (h1 r).hasSum

end External.Jordan1939
