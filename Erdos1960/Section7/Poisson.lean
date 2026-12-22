module

public import Erdos1960.Section7.LogOrders
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # Section 7: the binomial moments of the number of isolated trees of large order, for `c ≠ 1/2`

A sequence of random variables whose binomial moments approach those of the Poisson laws with
bounded mean values `λ_n` has laws that approach these Poisson laws. The binomial moments of the
number of isolated trees of order `h`, and of order at least `h`, for
`h = (1/α_n) (log n - (5/2) log log n) + l_n` with bounded `l_n`, have this property. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset Asymptotics

/-! ### Approximation by Poisson laws with varying mean values -/

theorem tendsto_pow_sub_pow {u v : ℕ → ℝ} (hv : v =O[atTop] fun _ => (1 : ℝ))
    (h : Tendsto (fun n => u n - v n) atTop (𝓝 0)) (r : ℕ) :
    Tendsto (fun n => u n ^ r - v n ^ r) atTop (𝓝 0) := by
  have h1 : (fun n => u n - v n) =o[atTop] fun _ => (1 : ℝ) := (isLittleO_one_iff ℝ).2 h
  have hu : u =O[atTop] fun _ => (1 : ℝ) := by simpa using h1.isBigO.add hv
  rw [← isLittleO_one_iff ℝ]
  induction r with
  | zero => simp
  | succ r ih =>
    have h2 := (hu.pow r).mul_isLittleO h1
    have h3 := ih.mul_isBigO hv
    simp only [one_pow, mul_one] at h2 h3
    refine (h2.add h3).congr_left fun n => ?_
    ring

/-- When every binomial moment of `X_n` approaches `λ_n^r / r!`, for a bounded sequence `λ_n`, the
law of `X_n` approaches the Poisson law with mean value `λ_n`. -/
theorem tendsto_prob_sub_poisson {N : ℕ → ℕ} (hN : Admissible N)
    (X : ∀ n, SimpleGraph (Fin n) → ℕ) {lam : ℕ → ℝ} {B : ℝ}
    (hlam : ∀ᶠ n in atTop, 0 ≤ lam n ∧ lam n ≤ B)
    (h : ∀ r, 1 ≤ r → Tendsto (fun n => mean n (N n) (fun G => ((X n G).choose r : ℝ)) -
      lam n ^ r / r.factorial) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n => (prob n (N n) fun G => X n G = j) -
      lam n ^ j * Real.exp (-lam n) / j.factorial) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have h1 : ∃ᶠ n in atTop, (lam ∘ ns) n ∈ Set.Icc 0 B :=
    ((hns.eventually hlam).mono fun n hn => hn).frequently
  obtain ⟨a, _, φ, hφ, hφ'⟩ := isCompact_Icc.tendsto_subseq' h1
  refine ⟨φ, ?_⟩
  have hs : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
  have h2 := tendsto_poisson_of_binomialMoments (a := a)
    (p := fun n j => prob (ns (φ n)) (N (ns (φ n))) fun G => X (ns (φ n)) G = j)
    (fun n j => prob_nonneg _) (fun n => finite_support_prob _) (fun r => ?_) j
  · have h3 : Tendsto (fun n => lam (ns (φ n)) ^ j * Real.exp (-lam (ns (φ n))) / j.factorial)
        atTop (𝓝 (a ^ j * Real.exp (-a) / j.factorial)) :=
      ((hφ'.pow j).mul ((Real.continuous_exp.tendsto _).comp hφ'.neg)).div_const _
    simpa using h2.sub h3
  · simp_rw [← mean_comp_eq_finsum (g := fun j => (j.choose r : ℝ))]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs.eventually hN] with n hn
      simp [mean_const hn]
    · have h3 := ((h r hr).comp hs).add ((hφ'.pow r).div_const (r.factorial : ℝ))
      rw [zero_add] at h3
      refine h3.congr fun n => ?_
      simp

/-! ### Tuples with a tree of large order -/

/-- The binomial moments of the number of isolated trees of order at least `h`. -/
theorem mean_choose_treeCountFrom (n N h r : ℕ) :
    mean n N (fun G => ((treeCountFrom h G).choose r : ℝ)) =
      (∑ κ ∈ Fintype.piFinset fun _ : Fin r => Icc (max h 1) n, tupleMean n N κ) /
        r.factorial := by
  have h1 : (fun G : SimpleGraph (Fin n) => ((treeCountFrom h G).choose r : ℝ)) =
      fun G => (1 / r.factorial : ℝ) * ((treeCountFrom h G).descFactorial r : ℝ) := by
    funext G
    have : (r.factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp
  rw [h1, mean_const_mul, mean_descFactorial_treeCountFrom, one_div, inv_mul_eq_div]
  rfl

/-- The mean number of tuples of trees, compared with the mean number of trees of one of the
orders. -/
theorem tupleMean_le_mean_mul : ∃ C : ℝ, 0 < C ∧ ∀ (r n N : ℕ) (κ : Fin (r + 1) → ℕ)
    (i : Fin (r + 1)), (∀ i, 1 ≤ κ i) → N ≤ n.choose 2 →
      tupleMean n N κ ≤ mean n N (fun G => (treeCount (κ i) G : ℝ)) * (C * n) ^ r := by
  obtain ⟨C, hC, h⟩ := tupleMean_le
  refine ⟨C, hC, fun r n N κ i hκ hN => ?_⟩
  -- the order of the trees does not matter
  have h1 : tupleMean n N κ = tupleMean n N (κ ∘ Equiv.swap 0 i) := by
    simp only [tupleMean, Function.comp_apply]
    rw [Equiv.sum_comp (Equiv.swap 0 i) κ, Equiv.sum_comp (Equiv.swap 0 i) (fun i => κ i - 1),
      Equiv.prod_comp (Equiv.swap 0 i) (fun i => (κ i : ℝ) ^ (κ i - 2) / (κ i).factorial)]
  rw [h1, tupleMean_succ hN (κ ∘ Equiv.swap 0 i) fun _ => hκ _]
  simp only [Function.comp_apply, Equiv.swap_apply_left]
  refine mul_le_mul_of_nonneg_left ?_ (mean_nonneg fun _ _ => Nat.cast_nonneg _)
  rcases Nat.lt_or_ge ((n - κ i).choose 2) (N - (κ i - 1)) with h2 | h2
  · rw [tupleMean, isoProb_eq_zero_of_choose_lt h2, mul_zero]
    positivity
  · refine (h _ _ _ _ (fun _ => hκ _) h2).trans ?_
    calc ∏ j : Fin r, C * (((n - κ i : ℕ) : ℝ) /
          (κ (Equiv.swap 0 i j.succ) : ℝ) ^ (5 / 2 : ℝ)) ≤ ∏ _j : Fin r, C * (n : ℝ) := by
          refine prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
          have h3 : (1 : ℝ) ≤ κ (Equiv.swap 0 i j.succ) := by exact_mod_cast hκ _
          have h4 : (1 : ℝ) ≤ (κ (Equiv.swap 0 i j.succ) : ℝ) ^ (5 / 2 : ℝ) :=
            Real.one_le_rpow h3 (by norm_num)
          gcongr
          calc ((n - κ i : ℕ) : ℝ) / (κ (Equiv.swap 0 i j.succ) : ℝ) ^ (5 / 2 : ℝ)
              ≤ ((n - κ i : ℕ) : ℝ) / 1 := by gcongr
            _ ≤ n := by rw [div_one]; exact_mod_cast Nat.sub_le _ _
      _ = (C * n) ^ r := by rw [prod_const, card_univ, Fintype.card_fin]

variable {c : ℝ} {N : ℕ → ℕ}

/-- The tuples in which the order of some tree is larger than `K log n` contribute little, when `K`
is large. -/
theorem tendsto_sum_tupleMean_large (hc : 0 < c) (hc' : c ≠ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) (r : ℕ) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧
      ∀ K, K₀ ≤ K → ∀ s : ℕ → Finset (Fin (r + 1) → ℕ),
        (∀ n, ∀ κ ∈ s n, (∀ i, 1 ≤ κ i ∧ κ i ≤ n) ∧ ∃ i, K * Real.log n < κ i) →
          Tendsto (fun n => ∑ κ ∈ s n, tupleMean n (N n) κ) atTop (𝓝 0) := by
  obtain ⟨a, b, ha, ha1, hab, hev⟩ := exists_ratio_bounds hc hc' hN
  obtain ⟨C₁, hC₁, h₁⟩ := tupleMean_le_mean_mul
  obtain ⟨C₂, ϱ, hC₂, hϱ, hϱ1, h₂⟩ := mean_treeCount_le_pow hab
  have hx : 0 < -Real.log ϱ := neg_pos.2 (Real.log_neg hϱ hϱ1)
  set x : ℝ := -Real.log ϱ with hxdef
  have hϱx : ϱ = Real.exp (-x) := by rw [hxdef, neg_neg, Real.exp_log hϱ]
  refine ⟨(2 * r + 3 : ℕ) / x, by positivity, fun K hK s hs => ?_⟩
  have h3 : Tendsto (fun n : ℕ => C₂ * C₁ ^ r * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C₂ * C₁ ^ r)
  refine squeeze_zero' (Eventually.of_forall fun n => sum_nonneg fun κ _ => tupleMean_nonneg κ) ?_
    h3
  filter_upwards [hev, eventually_ge_atTop 1] with n ⟨haN, hNb, hNc, _⟩ hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hcard : (#(s n) : ℝ) ≤ (n : ℝ) ^ (r + 1) := by
    have h4 : s n ⊆ Fintype.piFinset fun _ : Fin (r + 1) => Icc 1 n := fun κ hκ =>
      Fintype.mem_piFinset.2 fun i => mem_Icc.2 ((hs n κ hκ).1 i)
    have h5 := card_le_card h4
    rw [Fintype.card_piFinset_const, Nat.card_Icc, Nat.add_sub_cancel] at h5
    exact_mod_cast h5
  have h6 : ∀ κ ∈ s n, tupleMean n (N n) κ ≤
      C₂ * n * (1 / (n : ℝ) ^ (2 * r + 3)) * (C₁ * n) ^ r := by
    intro κ hκ
    obtain ⟨h7, i, hi⟩ := hs n κ hκ
    refine (h₁ r n (N n) κ i (fun i => (h7 i).1) hNc).trans ?_
    gcongr
    refine (h₂ n (N n) (κ i) (h7 i).1 hNc haN hNb).trans ?_
    have h8 : (1 : ℝ) ≤ (κ i : ℝ) ^ (5 / 2 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (h7 i).1) (by norm_num)
    have h9 : ϱ ^ κ i ≤ 1 / (n : ℝ) ^ (2 * r + 3) := by
      rw [hϱx, ← Real.exp_natCast_mul, one_div]
      calc Real.exp (κ i * -x) ≤ Real.exp (-((2 * r + 3 : ℕ) * Real.log n)) := by
            refine Real.exp_le_exp.2 ?_
            have h10 : ((2 * r + 3 : ℕ) : ℝ) ≤ K * x := (div_le_iff₀ hx).1 hK
            have h11 : ((2 * r + 3 : ℕ) : ℝ) * Real.log n ≤ K * x * Real.log n := by gcongr
            have h12 : K * Real.log n * x ≤ κ i * x := by gcongr
            linarith
        _ = ((n : ℝ) ^ (2 * r + 3))⁻¹ := by
            rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hn0]
    calc C₂ * (n / (κ i : ℝ) ^ (5 / 2 : ℝ)) * ϱ ^ κ i
        ≤ C₂ * (n / 1) * (1 / (n : ℝ) ^ (2 * r + 3)) := by gcongr
      _ = _ := by rw [div_one]
  calc ∑ κ ∈ s n, tupleMean n (N n) κ
      ≤ #(s n) * (C₂ * n * (1 / (n : ℝ) ^ (2 * r + 3)) * (C₁ * n) ^ r) := by
        rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ h6
    _ ≤ (n : ℝ) ^ (r + 1) * (C₂ * n * (1 / (n : ℝ) ^ (2 * r + 3)) * (C₁ * n) ^ r) := by gcongr
    _ = C₂ * C₁ ^ r * (1 / (n : ℝ)) := by
        rw [mul_pow]
        field_simp
        ring

end Erdos1960
