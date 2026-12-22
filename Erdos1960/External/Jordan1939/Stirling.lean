module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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

/-- The factorial moments of the Poisson law. -/
private theorem hasSum_descFactorial (a : ℝ) (j : ℕ) :
    HasSum (fun k : ℕ => a ^ k / k ! * (k.descFactorial j : ℝ)) (a ^ j * Real.exp a) := by
  have hexp : HasSum (fun m : ℕ => a ^ m / m !) (Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp a
  rw [← hasSum_nat_add_iff' j, Finset.sum_eq_zero, sub_zero]
  · refine (hexp.mul_left (a ^ j)).congr_fun fun m => ?_
    have h1 : ((m + j)! : ℝ) = m ! * ((m + j).descFactorial j : ℝ) := by
      have := factorial_mul_descFactorial (Nat.le_add_left j m)
      rw [Nat.add_sub_cancel] at this
      exact_mod_cast this.symm
    have h2 : ((m + j).descFactorial j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (descFactorial_pos.2 (Nat.le_add_left j m)).ne'
    have h3 : (m ! : ℝ) ≠ 0 := by positivity
    rw [h1, pow_add]
    field_simp
  · intro k hk
    rw [descFactorial_eq_zero_iff_lt.2 (mem_range.1 hk), Nat.cast_zero, mul_zero]

/-- **(2.28)** (`eq:2.28:moment`), second equation: `∑ σ_r^{(j)} λ^j` is the `r`-th moment of the
Poisson law with mean value `λ`. -/
theorem hasSum_poisson_moment {r : ℕ} (hr : 1 ≤ r) (a : ℝ) :
    HasSum (fun k : ℕ => a ^ k / k ! * Real.exp (-a) * (k : ℝ) ^ r)
      (∑ j ∈ Icc 1 r, (stirlingSecond r j : ℝ) * a ^ j) := by
  rw [sum_Icc_eq_sum_range hr]
  have h1 := hasSum_sum (s := range (r + 1)) fun j _ =>
    ((hasSum_descFactorial a j).mul_left (stirlingSecond r j : ℝ)).mul_right (Real.exp (-a))
  convert h1 using 1
  · funext k
    have : (k : ℝ) ^ r = ∑ j ∈ range (r + 1), (stirlingSecond r j : ℝ) * k.descFactorial j := by
      exact_mod_cast pow_eq_sum_stirlingSecond_mul_descFactorial k r
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **(2.27)** (`eq:2.27`), [16], p. 202: the generating function of the polynomials
`∑ σ_r^{(j)} λ^j`. By (2.28) it is the generating function of the moments of the Poisson law,
`e^{-λ} ∑ (λ^k / k!) e^{kx}`. -/
theorem hasSum_exp_exp_sub_one (a x : ℝ) :
    HasSum (fun r : ℕ => x ^ (r + 1) / (r + 1)! *
      ∑ j ∈ Icc 1 (r + 1), (stirlingSecond (r + 1) j : ℝ) * a ^ j)
      (Real.exp (a * (Real.exp x - 1)) - 1) := by
  have hexp : ∀ t : ℝ, HasSum (fun m : ℕ => t ^ m / m !) (Real.exp t) := fun t => by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t
  let u : ℕ × ℕ → ℝ := fun q => a ^ q.2 / q.2 ! * Real.exp (-a) * ((q.2 * x) ^ q.1 / q.1 !)
  have hk : ∀ k : ℕ, HasSum (fun r => u (r, k))
      (Real.exp (-a) * ((a * Real.exp x) ^ k / k !)) := fun k => by
    have h1 := (hexp (k * x)).mul_left (a ^ k / k ! * Real.exp (-a))
    rwa [show a ^ k / k ! * Real.exp (-a) * Real.exp (k * x) =
      Real.exp (-a) * ((a * Real.exp x) ^ k / k !) by
        rw [Real.exp_natCast_mul, mul_pow]; ring] at h1
  have hsum : Summable (u ∘ Prod.swap) := by
    rw [← summable_norm_iff, summable_prod_of_nonneg fun _ => norm_nonneg _]
    have hnorm : ∀ k : ℕ, HasSum (fun r => ‖(u ∘ Prod.swap) (k, r)‖)
        (Real.exp (-a) * ((|a| * Real.exp |x|) ^ k / k !)) := fun k => by
      have h1 := (hexp (k * |x|)).mul_left (|a| ^ k / k ! * Real.exp (-a))
      rw [show |a| ^ k / k ! * Real.exp (-a) * Real.exp (k * |x|) =
        Real.exp (-a) * ((|a| * Real.exp |x|) ^ k / k !) by
          rw [Real.exp_natCast_mul, mul_pow]; ring] at h1
      refine h1.congr_fun fun r => ?_
      simp [u]
    refine ⟨fun k => (hnorm k).summable, ?_⟩
    simp_rw [fun k => (hnorm k).tsum_eq]
    exact ((hexp _).mul_left _).summable
  have h1 : ∑' q, u q = Real.exp (a * (Real.exp x - 1)) := by
    have h2 : HasSum (fun k : ℕ => Real.exp (-a) * ((a * Real.exp x) ^ k / k !))
        (∑' q, (u ∘ Prod.swap) q) := hsum.hasSum.prod_fiberwise hk
    have h3 := h2.unique ((hexp (a * Real.exp x)).mul_left (Real.exp (-a)))
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq u]
    refine Eq.trans h3 ?_
    rw [← Real.exp_add]
    congr 1; ring
  have hu : HasSum u (Real.exp (a * (Real.exp x - 1))) := by
    rw [← h1]
    exact ((Equiv.prodComm ℕ ℕ).summable_iff.1 hsum).hasSum
  have h2 : HasSum (fun r : ℕ => x ^ r / r ! * ∑' k : ℕ, a ^ k / k ! * Real.exp (-a) * (k : ℝ) ^ r)
      (Real.exp (a * (Real.exp x - 1))) := by
    have h3 := hu.prod_fiberwise fun r => (hu.summable.prod_factor r).hasSum
    refine h3.congr_fun fun r => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [u, mul_pow]
    ring
  rw [← hasSum_nat_add_iff' 1] at h2
  have h4 : ∑' k : ℕ, a ^ k / k ! * Real.exp (-a) = 1 := by
    rw [((hexp a).mul_right (Real.exp (-a))).tsum_eq, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]
  simp only [Finset.sum_range_one, pow_zero, factorial_zero, Nat.cast_one, div_one,
    mul_one, h4] at h2
  refine h2.congr_fun fun r => ?_
  rw [(hasSum_poisson_moment (Nat.le_add_left 1 r) a).tsum_eq]

/-- The derivatives of `exp (λ (e^x - 1))`. -/
private theorem iteratedDeriv_exp_exp (a : ℝ) (r : ℕ) :
    iteratedDeriv r (fun x => Real.exp (a * (Real.exp x - 1))) = fun x =>
      (∑ j ∈ range (r + 1), (stirlingSecond r j : ℝ) * (a * Real.exp x) ^ j) *
        Real.exp (a * (Real.exp x - 1)) := by
  induction r with
  | zero => funext x; simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h1 : HasDerivAt (fun x => a * Real.exp x) (a * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul a
    have h2 : HasDerivAt (fun x => Real.exp (a * (Real.exp x - 1)))
        (Real.exp (a * (Real.exp x - 1)) * (a * Real.exp x)) x :=
      (((Real.hasDerivAt_exp x).sub_const 1).const_mul a).exp
    have h3 : HasDerivAt (fun x => ∑ j ∈ range (r + 1), (stirlingSecond r j : ℝ) *
        (a * Real.exp x) ^ j) (∑ j ∈ range (r + 1), (stirlingSecond r j : ℝ) *
          (j * (a * Real.exp x) ^ j)) x := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      convert (h1.fun_pow j).const_mul (stirlingSecond r j : ℝ) using 1
      rcases j with - | j
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]; ring
    rw [(h3.fun_mul h2).deriv]
    generalize a * Real.exp x = y
    have h4 : ∑ j ∈ range (r + 1 + 1), (stirlingSecond (r + 1) j : ℝ) * y ^ j =
        ∑ j ∈ range (r + 1), (stirlingSecond r j : ℝ) * (j * y ^ j) +
          (∑ j ∈ range (r + 1), (stirlingSecond r j : ℝ) * y ^ j) * y := by
      rw [Finset.sum_range_succ', stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
      have h5 : ∑ j ∈ range (r + 1), (stirlingSecond r j : ℝ) * (j * y ^ j) =
          ∑ j ∈ range (r + 1), (stirlingSecond r (j + 1) : ℝ) * ((j + 1 : ℕ) * y ^ (j + 1)) := by
        rw [Finset.sum_range_succ' (fun j => (stirlingSecond r j : ℝ) * (j * y ^ j)),
          Finset.sum_range_succ (fun j => (stirlingSecond r (j + 1) : ℝ) *
            ((j + 1 : ℕ) * y ^ (j + 1))),
          stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self r)]
        simp
      rw [h5, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [stirlingSecond_succ_succ, pow_succ]
      push_cast
      ring
    rw [h4]
    ring

/-- **(2.28)** (`eq:2.28:deriv`), first equation. The derivatives are computed by the recursion of
the Stirling numbers. -/
theorem sum_stirlingSecond_eq_iteratedDeriv {r : ℕ} (hr : 1 ≤ r) (a : ℝ) :
    ∑ j ∈ Icc 1 r, (stirlingSecond r j : ℝ) * a ^ j =
      iteratedDeriv r (fun x => Real.exp (a * (Real.exp x - 1))) 0 := by
  rw [iteratedDeriv_exp_exp, sum_Icc_eq_sum_range hr]
  simp

end External.Jordan1939
