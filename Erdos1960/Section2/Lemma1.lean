module

public import Erdos1960.Basic.BinomialMoments
public import Erdos1960.Model.Prob
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.Basic

/-! # Section 2: Lemma 1

Convergence to the Poisson law from the convergence of the binomial moments. The lemma of the paper
assumes that the moments converge uniformly in their order; the convergence for each order is
enough, and this is the form that the numbers of subgraphs with common points need. -/

@[expose] public section

namespace Erdos1960

open Filter Topology MeasureTheory Finset

theorem tsum_pow_div_factorial (y : ℝ) : ∑' r : ℕ, y ^ r / r.factorial = Real.exp y := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp y).tsum_eq

/-- **(2.5) to (2.11)** (`lem:1:core`). The proof of Lemma 1, for a sequence of laws `P_n(j)` on the
integers with finite support: if the sums `∑ binom(j, r) P_n(j)` tend to `λ^r / r!`, uniformly in
`r = 1, 2, …`, then `P_n(j)` tends to `λ^j e^{-λ} / j!`. -/
theorem tendsto_poisson_of_uniform {p : ℕ → ℕ → ℝ} (hp : ∀ n j, 0 ≤ p n j)
    (hfin : ∀ n, (Function.support (p n)).Finite) (hp1 : ∀ n, ∑ᶠ j, p n j = 1) {a : ℝ}
    (ha : 0 ≤ a)
    (h : TendstoUniformlyOn (fun n r => ∑ᶠ j, (j.choose r : ℝ) * p n j)
      (fun r : ℕ => a ^ r / r.factorial) atTop (Set.Ici 1)) (j : ℕ) :
    Tendsto (fun n => p n j) atTop (𝓝 (a ^ j * Real.exp (-a) / j.factorial)) := by
  have hs : ∀ n (g : ℕ → ℝ), ∑ᶠ k, g k * p n k = ∑ k ∈ (hfin n).toFinset, g k * p n k :=
    fun n g => finsum_eq_sum_of_support_subset _ fun k hk => by
      simp only [Set.Finite.coe_toFinset, Function.mem_support] at hk ⊢
      exact right_ne_zero_of_mul hk
  have ht : ∀ n (g : ℕ → ℝ), ∑' k, p n k * g k = ∑ k ∈ (hfin n).toFinset, p n k * g k :=
    fun n g => tsum_eq_sum fun k hk => by
      simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hk
      rw [hk, zero_mul]
  have hmass : ∀ n, ∑ k ∈ (hfin n).toFinset, p n k = 1 := fun n => by
    have := hs n fun _ => 1
    simp only [one_mul] at this
    rw [← this, hp1]
  -- the binomial moments, with the zeroth one
  set B : ℕ → ℕ → ℝ := fun n r => ∑ k ∈ (hfin n).toFinset, (k.choose r : ℝ) * p n k with hB
  have hB0 : ∀ n, B n 0 = 1 := fun n => by simp [hB, hmass]
  have hexp : Summable fun r : ℕ => a ^ r / r.factorial := Real.summable_pow_div_factorial a
  have hbound : ∀ r : ℕ, a ^ r / r.factorial ≤ Real.exp a := fun r => by
    have := hexp.sum_le_tsum {r} fun i _ => by positivity
    simpa [tsum_pow_div_factorial] using this
  have hBt : ∀ r, Tendsto (fun n => B n r) atTop (𝓝 (a ^ r / r.factorial)) := fun r => by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [hB0]
    · simpa only [hs] using h.tendsto_at (Set.mem_Ici.2 hr)
  -- (2.8): the sum over `r` of the moments times `z ^ r` converges for `|z| < 1`
  have h28 : ∀ z : ℝ, |z| < 1 → Tendsto (fun n => ∑' r, B n r * z ^ r) atTop
      (𝓝 (∑' r : ℕ, a ^ r / r.factorial * z ^ r)) := fun z hz => by
    refine tendsto_tsum_of_dominated_convergence (bound := fun r => (Real.exp a + 1) * |z| ^ r)
      ((summable_geometric_of_lt_one (abs_nonneg z) hz).mul_left _)
      (fun r => (hBt r).mul_const _) ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h 1 one_pos] with n hn r
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [hB0, abs_one]; linarith [Real.exp_pos a]
    · have h1 := hn r (Set.mem_Ici.2 hr)
      simp only [hs, Real.dist_eq] at h1
      have h2 := hbound r
      have h3 : 0 ≤ B n r := sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (hp n k)
      rw [abs_of_nonneg h3]
      have := (abs_lt.1 h1).1
      simp only [hB] at *
      linarith
  -- (2.9): this sum is the generating function at `1 + z`
  have h29 : ∀ n (z : ℝ), ∑' r, B n r * z ^ r = ∑' k, p n k * (1 + z) ^ k := fun n z => by
    have hJ : ∃ J, ∀ k ∈ (hfin n).toFinset, k ≤ J :=
      ⟨(hfin n).toFinset.sup id, fun k hk => le_sup (f := id) hk⟩
    obtain ⟨J, hJ⟩ := hJ
    rw [ht, tsum_eq_sum (s := range (J + 1)) fun r hr => by
      have : B n r = 0 := sum_eq_zero fun k hk => by
        have := hJ k hk
        rw [Nat.choose_eq_zero_of_lt (by simp at hr; omega)]; simp
      rw [this, zero_mul]]
    simp only [hB, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [add_comm (1 : ℝ) z, add_pow, mul_sum]
    have hk' := hJ k hk
    rw [← sum_subset (range_subset_range.2 (by omega : k + 1 ≤ J + 1)) fun r _ hr => by
      rw [Nat.choose_eq_zero_of_lt (by simp at hr; omega)]; simp]
    exact sum_congr rfl fun r _ => by simp; ring
  have hq : ∀ x : ℝ, ∑' k : ℕ, a ^ k * Real.exp (-a) / k.factorial * x ^ k =
      ∑' r : ℕ, a ^ r / r.factorial * (x - 1) ^ r := fun x => by
    have e1 : ∀ y : ℝ, ∑' r : ℕ, a ^ r / r.factorial * y ^ r = Real.exp (a * y) := fun y => by
      rw [← tsum_pow_div_factorial]
      exact tsum_congr fun r => by rw [mul_pow]; ring
    calc ∑' k : ℕ, a ^ k * Real.exp (-a) / k.factorial * x ^ k
        = Real.exp (-a) * ∑' k : ℕ, a ^ k / k.factorial * x ^ k := by
          rw [← tsum_mul_left]; exact tsum_congr fun k => by ring
      _ = _ := by rw [e1, e1, ← Real.exp_add]; congr 1; ring
  have hqs : Summable fun k : ℕ => a ^ k * Real.exp (-a) / k.factorial :=
    (hexp.mul_right (Real.exp (-a))).congr fun k => by ring
  refine tendsto_of_tendsto_tsum_mul_pow hp
    (fun n => summable_of_hasFiniteSupport (hfin n))
    (fun n => by have := ht n fun _ => 1; simp only [mul_one] at this; rw [this, hmass])
    (fun k => by positivity) hqs ?_ (fun x hx hx1 => ?_) j
  · have := hq 1
    simp only [one_pow, mul_one, sub_self] at this
    rw [this, tsum_eq_single 0 fun r hr => by simp [hr]]
    simp
  · -- (2.10)
    rw [hq]
    have := h28 (x - 1) (by rw [abs_lt]; constructor <;> linarith)
    simpa only [h29, add_sub_cancel] using this

/-- **Lemma 1** (`lem:1:pointwise`), for laws on the integers with finite support, with the
convergence of the binomial moments for each order. The proof uses the inequalities of Bonferroni
instead of the generating functions, which need the uniform convergence. -/
theorem tendsto_poisson_of_binomialMoments {p : ℕ → ℕ → ℝ} (hp : ∀ n j, 0 ≤ p n j)
    (hfin : ∀ n, (Function.support (p n)).Finite) {a : ℝ}
    (h : ∀ r, Tendsto (fun n => ∑ᶠ j, (j.choose r : ℝ) * p n j) atTop (𝓝 (a ^ r / r.factorial)))
    (j : ℕ) : Tendsto (fun n => p n j) atTop (𝓝 (a ^ j * Real.exp (-a) / j.factorial)) := by
  have e : ∀ i, ((i + j).choose j : ℝ) * (a ^ (i + j) / (i + j).factorial) =
      a ^ j / j.factorial * (a ^ i / i.factorial) := fun i => by
    have : ((i + j).choose j : ℝ) * (j.factorial * i.factorial) = (i + j).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j i)
      rw [Nat.add_sub_cancel] at this
      rw [← this]; push_cast; ring
    have h1 : ((i + j).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (j.factorial : ℝ) ≠ 0 := by positivity
    have h3 : (i.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    rw [← this]; ring
  have hs : Summable fun i => ((i + j).choose j : ℝ) * (a ^ (i + j) / (i + j).factorial) := by
    simp_rw [e]; exact (Real.summable_pow_div_factorial a).mul_left _
  have := tendsto_of_binomialMoments hp hfin h j hs
  convert this using 2
  have : ∀ i : ℕ, (-1 : ℝ) ^ i * ((i + j).choose j : ℝ) * (a ^ (i + j) / (i + j).factorial) =
      a ^ j / j.factorial * ((-a) ^ i / i.factorial) := fun i => by
    rw [mul_assoc, e, neg_pow a]; ring
  simp_rw [this]
  rw [tsum_mul_left, tsum_pow_div_factorial]
  ring

/-- The law of a sum of variables with the values `0` and `1`. -/
theorem integral_sum_prod_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {l : ℕ} (ε : Fin l → Ω → ℝ) (hmeas : ∀ i, Measurable (ε i))
    (hε : ∀ i ω, ε i ω = 1 ∨ ε i ω = 0) (r : ℕ) :
    ∑ t ∈ (univ : Finset (Fin l)).powersetCard r, ∫ ω, ∏ i ∈ t, ε i ω ∂P =
      ∑ᶠ j : ℕ, (j.choose r : ℝ) * P.real {ω | ∑ i, ε i ω = j} := by
  classical
  -- the number of the variables that take the value `1`
  set X : Ω → ℕ := fun ω => #{i | ε i ω = 1} with hX
  have hXε : ∀ ω, ∑ i, ε i ω = X ω := fun ω => by
    rw [hX]
    simp only [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun i _ => by rcases hε i ω with h | h <;> simp [h]
  have hXm : Measurable X := by
    have : X = fun ω => ⌊∑ i, ε i ω⌋₊ := by
      funext ω; rw [hXε, Nat.floor_natCast]
    rw [this]
    exact Nat.measurable_floor.comp (Finset.measurable_sum _ fun i _ => hmeas i)
  have hXl : ∀ ω, X ω ∈ range (l + 1) := fun ω => by
    rw [mem_range, Nat.lt_succ_iff]
    exact (card_filter_le _ _).trans (by simp)
  have hprod : ∀ ω, ∑ t ∈ (univ : Finset (Fin l)).powersetCard r, ∏ i ∈ t, ε i ω =
      ((X ω).choose r : ℝ) := fun ω => by
    have h1 : ∀ t : Finset (Fin l), ∏ i ∈ t, ε i ω = if t ⊆ ({i | ε i ω = 1} : Finset _) then 1
        else 0 := fun t => by
      split_ifs with ht
      · exact prod_eq_one fun i hi => (mem_filter.1 (ht hi)).2
      · obtain ⟨i, hi, hi'⟩ := not_subset.1 ht
        exact prod_eq_zero hi ((hε i ω).resolve_left fun h => hi' (by simp [h]))
    simp_rw [h1]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hX, ← card_powersetCard]
    congr 2
    ext t
    simp [mem_powersetCard, and_comm]
  have hint : ∀ t : Finset (Fin l), Integrable (fun ω => ∏ i ∈ t, ε i ω) P := fun t => by
    refine Integrable.of_bound (Finset.measurable_prod _ fun i _ => hmeas i).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_prod]
    exact prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => by
      rcases hε i ω with h | h <;> simp [h]
  rw [← integral_finsetSum _ fun t _ => hint t]
  simp_rw [hprod]
  have h2 : ∀ ω, ((X ω).choose r : ℝ) =
      ∑ j ∈ range (l + 1), (j.choose r : ℝ) * (X ⁻¹' {j}).indicator 1 ω := fun ω => by
    rw [sum_eq_single_of_mem (X ω) (hXl ω) fun j _ hj => by simp [Set.indicator, Ne.symm hj]]
    simp
  simp_rw [h2]
  have hms : ∀ j, MeasurableSet (X ⁻¹' {j}) := fun j => hXm (measurableSet_singleton j)
  rw [integral_finsetSum _ fun j _ => Integrable.const_mul
    (show Integrable ((X ⁻¹' {j}).indicator (1 : Ω → ℝ)) P from
      (integrable_const (1 : ℝ)).indicator (hms j)) _]
  have hset : ∀ j : ℕ, {ω | ∑ i, ε i ω = j} = X ⁻¹' {j} := fun j => by
    ext ω; simp [hXε]
  rw [finsum_eq_sum_of_support_subset (s := range (l + 1))]
  · refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hset]
    congr 1
    exact integral_indicator_one (hms j)
  · intro j hj
    by_contra hj'
    refine hj ?_
    have : {ω | ∑ i, ε i ω = (j : ℝ)} = ∅ := by
      rw [hset]
      exact Set.eq_empty_of_forall_notMem fun ω hω => hj' (by
        have := hXl ω; rw [Set.mem_preimage, Set.mem_singleton_iff] at hω; rwa [← hω, mem_coe])
    simp [this]

/-- **Lemma 1** (`lem:1`). Let `ε_{n1}, …, ε_{n l_n}` be random variables on a probability space
that take on only the values `1` and `0`. If the sums of the mean values of the products of `r` of
them tend to `λ^r / r!`, uniformly in `r = 1, 2, …`, then the distribution of their sum tends to the
Poisson distribution with mean value `λ`. -/
theorem lemma1 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] {l : ℕ → ℕ} (ε : ∀ n, Fin (l n) → Ω n → ℝ)
    (hmeas : ∀ n i, Measurable (ε n i)) (hε : ∀ n i ω, ε n i ω = 1 ∨ ε n i ω = 0) {a : ℝ}
    (ha : 0 < a)
    (h : TendstoUniformlyOn (fun n r => ∑ t ∈ (univ : Finset (Fin (l n))).powersetCard r,
      ∫ ω, ∏ i ∈ t, ε n i ω ∂P n) (fun r : ℕ => a ^ r / r.factorial) atTop (Set.Ici 1)) (j : ℕ) :
    Tendsto (fun n => (P n).real {ω | ∑ i, ε n i ω = j}) atTop
      (𝓝 (a ^ j * Real.exp (-a) / j.factorial)) := by
  have hsupp : ∀ n, (Function.support fun j : ℕ => (P n).real {ω | ∑ i, ε n i ω = j}).Finite := by
    intro n
    refine (Set.finite_Iic (l n)).subset fun j hj => ?_
    by_contra hj'
    refine hj ?_
    have : {ω | ∑ i, ε n i ω = (j : ℝ)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hj' ?_
      have h1 : ∑ i, ε n i ω ≤ l n := by
        refine (sum_le_card_nsmul univ _ 1 fun i _ => ?_).trans (by simp)
        rcases hε n i ω with h | h <;> simp [h]
      rw [show ∑ i, ε n i ω = (j : ℝ) from hω] at h1
      exact Set.mem_Iic.2 (by exact_mod_cast h1)
    simp [this]
  refine tendsto_poisson_of_uniform (fun n j => measureReal_nonneg) hsupp (fun n => ?_) ha.le
    (h.congr (Eventually.of_forall fun n r _ => integral_sum_prod_eq (P n) (ε n) (hmeas n)
      (hε n) r)) j
  have := integral_sum_prod_eq (P n) (ε n) (hmeas n) (hε n) 0
  simpa using this.symm

/-! ### Numbers that depend on the random graph -/

/-- The mean value of a function of a number that depends on the random graph, as a sum over the
values of this number. -/
theorem mean_comp_eq_finsum {n N : ℕ} (X : SimpleGraph (Fin n) → ℕ) (g : ℕ → ℝ) :
    mean n N (fun G => g (X G)) = ∑ᶠ j, g j * prob n N fun G => X G = j := by
  classical
  have hsub : (Function.support fun j => g j * prob n N fun G => X G = j) ⊆
      ((graphs n N).image X : Finset ℕ) := fun j hj => by
    by_contra hj'
    refine hj ?_
    have : prob n N (fun G => X G = j) = 0 := by
      rw [← prob_false (n := n) (N := N)]
      exact prob_congr fun G hG => iff_of_false
        (fun h => hj' (mem_coe.2 (mem_image.2 ⟨G, hG, h⟩))) id
    simp [this]
  rw [finsum_eq_sum_of_support_subset _ hsub]
  simp only [prob_eq_mean, ← mean_const_mul]
  rw [← mean_sum]
  refine mean_congr fun G hG => ?_
  rw [sum_eq_single_of_mem (X G) (mem_image_of_mem X hG) fun j _ hj => by simp [Ne.symm hj]]
  simp

theorem finite_support_prob {n N : ℕ} (X : SimpleGraph (Fin n) → ℕ) :
    (Function.support fun j => prob n N fun G => X G = j).Finite := by
  classical
  refine ((graphs n N).image X).finite_toSet.subset fun j hj => ?_
  by_contra hj'
  refine hj ?_
  dsimp only
  rw [← prob_false (n := n) (N := N)]
  exact prob_congr fun G hG => iff_of_false
    (fun h => hj' (mem_coe.2 (mem_image.2 ⟨G, hG, h⟩))) id

/-- **Lemma 1** (`lem:1:graphs:pointwise`), for a number that depends on the random graph
`Γ_{n,N(n)}`, with the convergence of the binomial moments for each order. -/
theorem tendsto_prob_poisson {N : ℕ → ℕ} (hN : Admissible N) (X : ∀ n, SimpleGraph (Fin n) → ℕ)
    {a : ℝ}
    (h : ∀ r, 1 ≤ r → Tendsto (fun n => mean n (N n) fun G => ((X n G).choose r : ℝ)) atTop
      (𝓝 (a ^ r / r.factorial))) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => X n G = j) atTop
      (𝓝 (a ^ j * Real.exp (-a) / j.factorial)) := by
  refine tendsto_poisson_of_binomialMoments (p := fun n j => prob n (N n) fun G => X n G = j)
    (fun n j => prob_nonneg _) (fun n => finite_support_prob _) (fun r => ?_) j
  simp_rw [← mean_comp_eq_finsum (g := fun j => (j.choose r : ℝ))]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN] with n hn
    simp [mean_const hn]
  · exact h r hr

/-- All sets of graphs are measurable. -/
local instance (n : ℕ) : MeasurableSpace (SimpleGraph (Fin n)) := ⊤

local instance (n : ℕ) : DiscreteMeasurableSpace (SimpleGraph (Fin n)) := ⟨fun _ => trivial⟩

/-- The probability measure of the random graph `Γ_{n,N}` on the graphs with `n` points. -/
noncomputable def graphMeasure (n N : ℕ) : Measure (SimpleGraph (Fin n)) :=
  Measure.uniformOfFinset (graphs n N)

theorem integral_graphMeasure {n N : ℕ} (X : SimpleGraph (Fin n) → ℝ) :
    ∫ G, X G ∂(graphMeasure n N) = mean n N X := by
  rw [graphMeasure, Measure.uniformOfFinset, integral_finsetSum_measure fun G hG =>
    Integrable.smul_measure .of_finite (ENNReal.inv_ne_top.2 (by
      exact_mod_cast (card_pos.2 ⟨G, hG⟩).ne')), mean, sum_div]
  refine sum_congr rfl fun G _ => ?_
  rw [integral_smul_measure, integral_dirac]
  simp [div_eq_inv_mul]

theorem isProbabilityMeasure_graphMeasure {n N : ℕ} (h : N ≤ n.choose 2) :
    IsProbabilityMeasure (graphMeasure n N) := by
  have h0 : (#(graphs n N) : ENNReal) ≠ 0 := by exact_mod_cast (card_graphs_pos h).ne'
  refine ⟨?_⟩
  rw [graphMeasure, Measure.uniformOfFinset_apply]
  simpa using ENNReal.div_self h0 (ENNReal.natCast_ne_top _)

theorem measureReal_graphMeasure {n N : ℕ} (A : SimpleGraph (Fin n) → Prop) :
    (graphMeasure n N).real {G | A G} = prob n N A := by
  classical
  rw [prob_eq_mean, ← integral_graphMeasure, ← integral_indicator_one (.of_discrete)]
  exact integral_congr_ae (Eventually.of_forall fun G => by simp [Set.indicator_apply])

/-- **Lemma 1** (`lem:1:graphs`), for a number that depends on the random graph `Γ_{n,N(n)}`: it is
the sum of the indicators of the events `X > i`, and the sums of the mean values of the products of
`r` of them are its binomial moments. -/
theorem tendsto_prob_poisson_of_uniform {N : ℕ → ℕ} (hN : Admissible N)
    (X : ∀ n, SimpleGraph (Fin n) → ℕ) {a : ℝ} (ha : 0 ≤ a)
    (h : TendstoUniformlyOn (fun n r => mean n (N n) fun G => ((X n G).choose r : ℝ))
      (fun r : ℕ => a ^ r / r.factorial) atTop (Set.Ici 1)) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => X n G = j) atTop
      (𝓝 (a ^ j * Real.exp (-a) / j.factorial)) := by
  classical
  rcases ha.eq_or_lt with rfl | ha
  · exact tendsto_prob_poisson hN X (fun r hr => h.tendsto_at (Set.mem_Ici.2 hr)) j
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hN
  rw [← tendsto_add_atTop_iff_nat n₀]
  have : ∀ n, IsProbabilityMeasure (graphMeasure (n + n₀) (N (n + n₀))) := fun n =>
    isProbabilityMeasure_graphMeasure (hn₀ _ (Nat.le_add_left _ _))
  -- the indicators of the events `X > i`
  let l : ℕ → ℕ := fun n => univ.sup (X (n + n₀))
  let ε : ∀ n, Fin (l n) → SimpleGraph (Fin (n + n₀)) → ℝ := fun n i G =>
    if i.1 < X (n + n₀) G then 1 else 0
  have hcard : ∀ n (G : SimpleGraph (Fin (n + n₀))),
      #{i : Fin (l n) | i.1 < X (n + n₀) G} = X (n + n₀) G := fun n G => by
    have h1 : X (n + n₀) G ≤ l n := le_sup (f := X (n + n₀)) (mem_univ G)
    rw [Fin.card_filter_val_lt, min_eq_right h1]
  have hsum : ∀ n G, ∑ i, ε n i G = X (n + n₀) G := fun n G => by
    simp only [ε, sum_boole, hcard]
  have hprob : ∀ n, (graphMeasure (n + n₀) (N (n + n₀))).real {G | ∑ i, ε n i G = j} =
      prob (n + n₀) (N (n + n₀)) fun G => X (n + n₀) G = j := fun n => by
    rw [← measureReal_graphMeasure]
    congr 1
    ext G
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsum, Nat.cast_inj]
  refine Tendsto.congr hprob ?_
  refine lemma1 (fun n => graphMeasure (n + n₀) (N (n + n₀))) ε (fun n i => .of_discrete)
    (fun n i G => by by_cases h : i.1 < X (n + n₀) G <;> simp [ε, h]) ha ?_ j
  have e : ∀ n r, ∑ t ∈ (univ : Finset (Fin (l n))).powersetCard r,
      ∫ G, ∏ i ∈ t, ε n i G ∂(graphMeasure (n + n₀) (N (n + n₀))) =
        mean (n + n₀) (N (n + n₀)) fun G => ((X (n + n₀) G).choose r : ℝ) := fun n r => by
    have h1 := mean_choose_card (n := n + n₀) (N := N (n + n₀)) (univ : Finset (Fin (l n)))
      (fun i G => i.1 < X (n + n₀) G) r
    refine Eq.trans (sum_congr rfl fun t _ => ?_) (h1.symm.trans (mean_congr fun G _ =>
      congrArg (fun m : ℕ => (m.choose r : ℝ)) (by convert hcard n G)))
    rw [integral_graphMeasure, prob_eq_mean]
    exact mean_congr fun G _ => by simp only [ε, prod_boole]; congr
  simp only [e]
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro δ hδ
  exact (tendsto_add_atTop_nat n₀).eventually (h δ hδ)

/-- The method of moments for a number that depends on the random graph `Γ_{n,N(n)}`. -/
theorem tendsto_prob_of_binomialMoments {N : ℕ → ℕ} (X : ∀ n, SimpleGraph (Fin n) → ℕ) {b : ℕ → ℝ}
    (h : ∀ r, Tendsto (fun n => mean n (N n) fun G => ((X n G).choose r : ℝ)) atTop (𝓝 (b r)))
    (j : ℕ) (hb : Summable fun i => ((i + j).choose j : ℝ) * b (i + j)) :
    Tendsto (fun n => prob n (N n) fun G => X n G = j) atTop
      (𝓝 (∑' i, (-1 : ℝ) ^ i * ((i + j).choose j : ℝ) * b (i + j))) := by
  refine tendsto_of_binomialMoments (p := fun n j => prob n (N n) fun G => X n G = j)
    (fun n j => prob_nonneg _) (fun n => finite_support_prob _) (fun r => ?_) j hb
  simp_rw [← mean_comp_eq_finsum (g := fun j => (j.choose r : ℝ))]
  exact h r

end Erdos1960
