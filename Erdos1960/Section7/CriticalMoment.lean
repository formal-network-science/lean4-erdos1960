module

public import Erdos1960.Defs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Section 7: the limit law of the number of large isolated trees

The numbers `criticalMoment r μ` decrease so fast with `r` that the series of `criticalLaw`
converges absolutely, and they are the binomial moments of `criticalLaw`. The second one is smaller
than half the square of the first one, so that the law is not a Poisson law. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset MeasureTheory

/-- The density `∏ (y_i^{-5/2} / √(2π)) exp(-(y_1 + … + y_r)³ / 6)`. -/
noncomputable def criticalDensity (r : ℕ) (y : Fin r → ℝ) : ℝ :=
  (∏ i, y i ^ (-(5 / 2) : ℝ) / √(2 * Real.pi)) * Real.exp (-(∑ i, y i) ^ 3 / 6)

theorem criticalMoment_eq (r : ℕ) (μ : ℝ) : criticalMoment r μ =
    1 / r.factorial * ∫ y in Set.univ.pi fun _ : Fin r => Set.Ici μ, criticalDensity r y := rfl

theorem measurable_criticalDensity (r : ℕ) : Measurable (criticalDensity r) := by
  unfold criticalDensity
  fun_prop

/-- `x^{-5/2} / √(2π)` is integrable on `x ≥ μ`. -/
theorem integrableOn_rpow_div {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun x : ℝ => x ^ (-(5 / 2) : ℝ) / √(2 * Real.pi)) (Set.Ici μ) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hμ).div_const _

/-- The measure `dx` on `x ≥ μ`, for each of `r` coordinates. -/
theorem restrict_pi_Ici (r : ℕ) (μ : ℝ) :
    (volume : Measure (Fin r → ℝ)).restrict (Set.univ.pi fun _ => Set.Ici μ) =
      Measure.pi fun _ : Fin r => (volume : Measure ℝ).restrict (Set.Ici μ) := by
  rw [volume_pi, Measure.restrict_pi_pi]

theorem integrable_prod_rpow (r : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun y : Fin r → ℝ => ∏ i, y i ^ (-(5 / 2) : ℝ) / √(2 * Real.pi))
      (Set.univ.pi fun _ => Set.Ici μ) := by
  rw [IntegrableOn, restrict_pi_Ici]
  exact Integrable.fintype_prod (f := fun _ : Fin r => fun x : ℝ =>
    x ^ (-(5 / 2) : ℝ) / √(2 * Real.pi)) fun _ => integrableOn_rpow_div hμ

theorem criticalDensity_nonneg {r : ℕ} {μ : ℝ} (hμ : 0 < μ) {y : Fin r → ℝ}
    (hy : y ∈ Set.univ.pi fun _ : Fin r => Set.Ici μ) : 0 ≤ criticalDensity r y := by
  have hy0 : ∀ i, 0 < y i := fun i => hμ.trans_le (Set.mem_univ_pi.1 hy i)
  exact mul_nonneg (prod_nonneg fun i _ => by have := hy0 i; positivity) (Real.exp_pos _).le

theorem criticalDensity_le {r : ℕ} {μ : ℝ} (hμ : 0 < μ) {y : Fin r → ℝ}
    (hy : y ∈ Set.univ.pi fun _ : Fin r => Set.Ici μ) :
    criticalDensity r y ≤ ∏ i, y i ^ (-(5 / 2) : ℝ) / √(2 * Real.pi) := by
  have hy0 : ∀ i, 0 < y i := fun i => hμ.trans_le (Set.mem_univ_pi.1 hy i)
  refine mul_le_of_le_one_right (prod_nonneg fun i _ => by have := hy0 i; positivity) ?_
  rw [Real.exp_le_one_iff]
  have : 0 ≤ ∑ i, y i := sum_nonneg fun i _ => (hy0 i).le
  have : 0 ≤ (∑ i, y i) ^ 3 := by positivity
  linarith

theorem integrableOn_criticalDensity (r : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (criticalDensity r) (Set.univ.pi fun _ : Fin r => Set.Ici μ) := by
  refine Integrable.mono' (integrable_prod_rpow r hμ)
    (measurable_criticalDensity r).aestronglyMeasurable ?_
  refine (ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ici)).2
    (Eventually.of_forall fun y hy => ?_)
  rw [Real.norm_of_nonneg (criticalDensity_nonneg hμ hy)]
  exact criticalDensity_le hμ hy

theorem criticalMoment_nonneg {μ : ℝ} (hμ : 0 < μ) (r : ℕ) : 0 ≤ criticalMoment r μ := by
  rw [criticalMoment_eq]
  exact mul_nonneg (by positivity) (setIntegral_nonneg
    (MeasurableSet.univ_pi fun _ => measurableSet_Ici) fun y hy => criticalDensity_nonneg hμ hy)

/-- `criticalMoment r μ` is at most `B^r / r!`. -/
theorem criticalMoment_le {μ : ℝ} (hμ : 0 < μ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℕ,
    criticalMoment r μ ≤ B ^ r / r.factorial := by
  refine ⟨∫ x in Set.Ici μ, x ^ (-(5 / 2) : ℝ) / √(2 * Real.pi), setIntegral_nonneg
    measurableSet_Ici fun x hx => ?_, fun r => ?_⟩
  · have : 0 < x := hμ.trans_le hx
    positivity
  rw [criticalMoment_eq, one_div_mul_eq_div]
  gcongr
  calc ∫ y in Set.univ.pi fun _ : Fin r => Set.Ici μ, criticalDensity r y
      ≤ ∫ y in Set.univ.pi fun _ : Fin r => Set.Ici μ,
          ∏ i, y i ^ (-(5 / 2) : ℝ) / √(2 * Real.pi) :=
        setIntegral_mono_on (integrableOn_criticalDensity r hμ) (integrable_prod_rpow r hμ)
          (MeasurableSet.univ_pi fun _ => measurableSet_Ici) fun y hy => criticalDensity_le hμ hy
    _ = _ := by
        rw [restrict_pi_Ici,
          integral_fintype_prod_eq_pow (fun x : ℝ => x ^ (-(5 / 2) : ℝ) / √(2 * Real.pi)),
          Fintype.card_fin]

/-- The series of `criticalLaw` converges absolutely. -/
theorem summable_choose_mul_criticalMoment {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    Summable fun i => ((i + j).choose j : ℝ) * criticalMoment (i + j) μ := by
  obtain ⟨B, hB, h⟩ := criticalMoment_le hμ
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (Nat.cast_nonneg _)
    (criticalMoment_nonneg hμ _)) (fun i => ?_) ((Real.summable_pow_div_factorial B).mul_left
      (B ^ j / j.factorial))
  calc ((i + j).choose j : ℝ) * criticalMoment (i + j) μ
      ≤ ((i + j).choose j : ℝ) * (B ^ (i + j) / (i + j).factorial) := by gcongr; exact h _
    _ = _ := by
      have h1 : ((i + j).choose j : ℝ) * (j.factorial * i.factorial) = (i + j).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j i)
        rw [Nat.add_sub_cancel] at this
        rw [← this]; push_cast; ring
      have h2 : (j.factorial : ℝ) ≠ 0 := by positivity
      have h3 : (i.factorial : ℝ) ≠ 0 := by positivity
      have h4 : ((i + j).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      rw [← h1, pow_add]; ring

/-! ### The binomial moments of the law -/

/-- `∑_j (-1)^{m-j} binom(m, j) binom(j, r)` is `1` for `m = r` and `0` otherwise. -/
theorem sum_antidiagonal_choose_mul_choose (m r : ℕ) :
    ∑ p ∈ antidiagonal m, (p.1.choose r : ℝ) * ((-1 : ℝ) ^ p.2 * ((p.2 + p.1).choose p.1 : ℝ)) =
      if m = r then 1 else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j i => (j.choose r : ℝ) * ((-1 : ℝ) ^ i * ((i + j).choose j : ℝ)))]
  rcases Nat.lt_or_ge m r with h | h
  · rw [ite_eq_right (by omega)]
    refine sum_eq_zero fun j hj => ?_
    rw [Nat.choose_eq_zero_of_lt (by have := mem_range.1 hj; omega)]; simp
  · obtain ⟨s, rfl⟩ : ∃ s, m = r + s := ⟨m - r, by omega⟩
    rw [Nat.succ_eq_add_one, add_assoc, sum_range_add]
    have h1 : ∑ j ∈ range r, (j.choose r : ℝ) * ((-1 : ℝ) ^ (r + s - j) *
        ((r + s - j + j).choose j : ℝ)) = 0 := sum_eq_zero fun j hj => by
      rw [Nat.choose_eq_zero_of_lt (mem_range.1 hj)]; simp
    have h2 : ∀ i ∈ range (s + 1), ((r + i).choose r : ℝ) * ((-1 : ℝ) ^ (r + s - (r + i)) *
        ((r + s - (r + i) + (r + i)).choose (r + i) : ℝ)) =
        ((r + s).choose r : ℝ) * (1 ^ i * (-1 : ℝ) ^ (s - i) * (s.choose i : ℝ)) := by
      intro i hi
      have hi' : i ≤ s := by have := mem_range.1 hi; omega
      have h3 := Nat.choose_mul (n := r + s) (k := r + i) (s := r) (by omega)
      rw [show r + s - r = s by omega, show r + i - r = i by omega] at h3
      have h4 : ((r + s).choose (r + i) : ℝ) * ((r + i).choose r : ℝ) =
        ((r + s).choose r : ℝ) * (s.choose i : ℝ) := by exact_mod_cast h3
      rw [show r + s - (r + i) + (r + i) = r + s by omega, show r + s - (r + i) = s - i by omega]
      linear_combination (-1 : ℝ) ^ (s - i) * h4
    rw [h1, zero_add, sum_congr rfl h2, ← mul_sum, ← add_pow]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · rw [ite_eq_right (by omega)]
      norm_num [hs.ne']

/-- The inversion of the binomial moments: when the numbers `b_m` decrease like `B^m / m!`, they are
the binomial moments of the sums `∑_i (-1)^i binom(i + j, j) b_{i + j}`. -/
theorem tsum_choose_mul_alternating {b : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ m, |b m| ≤ B ^ m / m.factorial) (r : ℕ) :
    ∑' j : ℕ, (j.choose r : ℝ) * ∑' i : ℕ, (-1 : ℝ) ^ i * ((i + j).choose j : ℝ) * b (i + j) =
      b r := by
  set F : ℕ × ℕ → ℝ := fun p =>
    (p.1.choose r : ℝ) * ((-1 : ℝ) ^ p.2 * ((p.2 + p.1).choose p.1 : ℝ) * b (p.2 + p.1)) with hF
  have hsum : Summable F := by
    have h1 := (Real.summable_pow_div_factorial (4 * B)).mul_of_nonneg
      (Real.summable_pow_div_factorial (2 * B)) (fun _ => by positivity) fun _ => by positivity
    refine Summable.of_norm_bounded h1 fun p => ?_
    obtain ⟨j, i⟩ := p
    simp only [hF, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast]
    have c1 : (j.choose r : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow j r
    have h2 : ((i + j).choose j : ℝ) * (j.factorial * i.factorial) = (i + j).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j i)
      rw [Nat.add_sub_cancel] at this
      rw [← this]; push_cast; ring
    have h3 : (j.factorial : ℝ) ≠ 0 := by positivity
    have h4 : (i.factorial : ℝ) ≠ 0 := by positivity
    have h5 : ((i + j).factorial : ℝ) ≠ 0 := by positivity
    have c2 : ((i + j).choose j : ℝ) * (B ^ (i + j) / (i + j).factorial) =
        B ^ j / j.factorial * (B ^ i / i.factorial) := by
      field_simp
      rw [← h2, pow_add]; ring
    have c3 : (1 : ℝ) ≤ 2 ^ j * 2 ^ i := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    calc (j.choose r : ℝ) * (((i + j).choose j : ℝ) * |b (i + j)|)
        ≤ 2 ^ j * (((i + j).choose j : ℝ) * (B ^ (i + j) / (i + j).factorial)) := by
          gcongr; exact hb _
      _ = 2 ^ j * (B ^ j / j.factorial * (B ^ i / i.factorial)) * 1 := by rw [c2, mul_one]
      _ ≤ 2 ^ j * (B ^ j / j.factorial * (B ^ i / i.factorial)) * (2 ^ j * 2 ^ i) := by gcongr
      _ = _ := by
          rw [mul_pow, mul_pow, show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by
            rw [← mul_pow]; norm_num]
          ring
  have h1 : ∑' p, F p = ∑' j : ℕ, (j.choose r : ℝ) *
      ∑' i : ℕ, (-1 : ℝ) ^ i * ((i + j).choose j : ℝ) * b (i + j) := by
    rw [hsum.tsum_prod]
    refine tsum_congr fun j => ?_
    simp only [hF]
    exact tsum_mul_left
  have h2 : ∑' p, F p = ∑' m : ℕ, ∑ p ∈ antidiagonal m, F p := by
    rw [← HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F]
    rw [Summable.tsum_sigma' (f := fun c : Σ m : ℕ, antidiagonal m =>
      F (HasAntidiagonal.sigmaAntidiagonalEquivProd c)) (fun m => (hasSum_fintype _).summable)
      (HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.2 hsum)]
    refine tsum_congr fun m => ?_
    rw [tsum_fintype]
    exact sum_coe_sort (antidiagonal m) F
  have h3 : ∀ m : ℕ, ∑ p ∈ antidiagonal m, F p = if m = r then b r else 0 := fun m => by
    have h4 : ∀ p ∈ antidiagonal m, F p =
        ((p.1.choose r : ℝ) * ((-1 : ℝ) ^ p.2 * ((p.2 + p.1).choose p.1 : ℝ))) * b m := by
      intro p hp
      have : p.2 + p.1 = m := by rw [add_comm]; exact mem_antidiagonal.1 hp
      simp only [hF, this]; ring
    rw [sum_congr rfl h4, ← sum_mul, sum_antidiagonal_choose_mul_choose]
    split_ifs with h
    · rw [h, one_mul]
    · rw [zero_mul]
  rw [← h1, h2, tsum_congr h3, tsum_ite_eq]

/-- When the law `criticalLaw` is the Poisson law with the parameter `a`, the numbers
`criticalMoment r μ` are the binomial moments `a^r / r!` of the Poisson law. -/
theorem criticalMoment_eq_of_poisson {μ : ℝ} (hμ : 0 < μ) {a : ℝ}
    (h : ∀ j : ℕ, criticalLaw μ j = a ^ j * Real.exp (-a) / j.factorial) (r : ℕ) :
    criticalMoment r μ = a ^ r / r.factorial := by
  obtain ⟨B, hB, hb⟩ := criticalMoment_le hμ
  have h1 := tsum_choose_mul_alternating (b := fun m => criticalMoment m μ) hB
    (fun m => by rw [abs_of_nonneg (criticalMoment_nonneg hμ m)]; exact hb m) r
  have h2 := tsum_choose_mul_alternating (b := fun m => a ^ m / m.factorial) (abs_nonneg a)
    (fun m => by rw [abs_div, abs_pow, Nat.abs_cast]) r
  rw [← h1, ← h2]
  refine tsum_congr fun j => ?_
  congr 1
  have h3 : ∑' i : ℕ, (-1 : ℝ) ^ i * ((i + j).choose j : ℝ) * criticalMoment (i + j) μ =
      criticalLaw μ j := rfl
  rw [h3, h j]
  have h4 : ∀ i : ℕ, (-1 : ℝ) ^ i * ((i + j).choose j : ℝ) * (a ^ (i + j) / (i + j).factorial) =
      a ^ j / j.factorial * ((-a) ^ i / i.factorial) := fun i => by
    have h1 : ((i + j).choose j : ℝ) * (j.factorial * i.factorial) = (i + j).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j i)
      rw [Nat.add_sub_cancel] at this
      rw [← this]; push_cast; ring
    have h2 : (j.factorial : ℝ) ≠ 0 := by positivity
    have h3 : (i.factorial : ℝ) ≠ 0 := by positivity
    have h4 : ((i + j).factorial : ℝ) ≠ 0 := by positivity
    rw [neg_pow a]
    field_simp
    rw [← h1, pow_add]; ring
  simp_rw [h4]
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, (NormedSpace.expSeries_div_hasSum_exp (-a)).tsum_eq]
  ring

/-! ### The first two moments -/

/-- The first moment as an integral over one variable. -/
theorem criticalMoment_one_eq (μ : ℝ) : criticalMoment 1 μ =
    ∫ x in Set.Ici μ, x ^ (-(5 / 2) : ℝ) / √(2 * Real.pi) * Real.exp (-x ^ 3 / 6) := by
  rw [criticalMoment_eq, restrict_pi_Ici]
  have h1 : ∀ y : Fin 1 → ℝ, criticalDensity 1 y =
      ∏ i, (y i ^ (-(5 / 2) : ℝ) / √(2 * Real.pi) * Real.exp (-y i ^ 3 / 6)) := fun y => by
    simp [criticalDensity]
  simp_rw [h1]
  rw [integral_fintype_prod_eq_pow
    (fun x : ℝ => x ^ (-(5 / 2) : ℝ) / √(2 * Real.pi) * Real.exp (-x ^ 3 / 6))]
  simp

/-- The second binomial moment is smaller than half the square of the first one: two large trees
together are less probable than for independent trees. -/
theorem two_mul_criticalMoment_two_lt {μ : ℝ} (hμ : 0 < μ) :
    2 * criticalMoment 2 μ < criticalMoment 1 μ ^ 2 := by
  set S : Set (Fin 2 → ℝ) := Set.univ.pi fun _ => Set.Ici μ with hS
  have hSm : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ici
  set g : ℝ → ℝ := fun x => x ^ (-(5 / 2) : ℝ) / √(2 * Real.pi) * Real.exp (-x ^ 3 / 6) with hg
  have h1 : criticalMoment 1 μ ^ 2 = ∫ y in S, ∏ i, g (y i) := by
    rw [criticalMoment_one_eq, hS, restrict_pi_Ici, integral_fintype_prod_eq_pow g,
      Fintype.card_fin]
  have h2 : 2 * criticalMoment 2 μ = ∫ y in S, criticalDensity 2 y := by
    rw [criticalMoment_eq, Nat.factorial_two, Nat.cast_ofNat, ← mul_assoc,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  have hgint : IntegrableOn g (Set.Ici μ) := by
    refine Integrable.mono' (integrableOn_rpow_div hμ)
      (Measurable.aestronglyMeasurable (by rw [hg]; fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := hμ.trans_le hx
    rw [hg, Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [Real.exp_le_one_iff]
    have : 0 ≤ x ^ 3 := by positivity
    linarith
  have hint : IntegrableOn (fun y : Fin 2 → ℝ => ∏ i, g (y i)) S := by
    rw [IntegrableOn, hS, restrict_pi_Ici]
    exact Integrable.fintype_prod (f := fun _ : Fin 2 => g) fun _ => hgint
  have hlt : ∀ y ∈ S, criticalDensity 2 y < ∏ i, g (y i) := by
    intro y hy
    have hy0 : 0 < y 0 := hμ.trans_le (Set.mem_univ_pi.1 hy 0)
    have hy1 : 0 < y 1 := hμ.trans_le (Set.mem_univ_pi.1 hy 1)
    simp only [criticalDensity, hg, Fin.prod_univ_two, Fin.sum_univ_two]
    rw [show ∀ a b c d : ℝ, a * Real.exp b * (c * Real.exp d) = a * c * Real.exp (b + d) from
      fun a b c d => by rw [Real.exp_add]; ring]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) (by positivity)
    have : 0 < y 0 * y 1 * (y 0 + y 1) := by positivity
    nlinarith
  rw [h1, h2, ← sub_pos, ← integral_sub hint (integrableOn_criticalDensity 2 hμ)]
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' hSm).2 (Eventually.of_forall fun y hy => (sub_pos.2 (hlt y hy)).le))
    (hint.sub (integrableOn_criticalDensity 2 hμ))]
  have h3 : S ⊆ Function.support (fun y => (∏ i, g (y i)) - criticalDensity 2 y) ∩ S :=
    fun y hy => ⟨(sub_pos.2 (hlt y hy)).ne', hy⟩
  refine lt_of_lt_of_le ?_ (measure_mono h3)
  rw [hS, volume_pi_pi]
  simp

end Erdos1960
