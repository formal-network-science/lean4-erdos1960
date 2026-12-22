module

public import Erdos1960.Section2.CentralMoments
public import Erdos1960.Section2.DifferenceLimits
public import Erdos1960.Section2.FactorialMoments

/-! # Section 2: the factorial moments of the number of isolated trees

The factorial moment of the order `j` of the number `τ_k` of isolated trees of order `k` is the
product `μ_0 μ_1 ⋯ μ_{j-1}` of the mean numbers of such trees that remain when trees of order `k`
are taken away one after the other. The quotient `F(j)` of this moment and of `M_{n,N}^j` is `1` up
to the relative error of (2.16). Here the limits of its finite differences are found, when the
factor `s_k²` of the variance has a positive limit. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset
open scoped fwdDiff

variable {k : ℕ}

/-- The factorial moments of `τ_k` are products of mean values: the exact form of (2.16). -/
theorem factorial_mul_mean_choose_treeCount (hk : 1 ≤ k) (r : ℕ) : ∀ {n N : ℕ},
    (∀ i ≤ r, (k - 1) * i ≤ N ∧ N ≤ (n - k * i).choose 2) →
    (r.factorial : ℝ) * mean n N (fun G => ((treeCount k G).choose r : ℝ)) =
      ∏ i ∈ range r, treeMu k n N i := by
  induction r with
  | zero =>
    intro n N h
    simpa using mean_const (n := n) (by simpa using (h 0 le_rfl).2) 1
  | succ r ih =>
    intro n N h
    have h1 := mean_choose_treeCount_succ hk (n := n) (N := N) (by simpa using (h 0 (by omega)).2)
      (by simpa using (h 1 (by omega)).1) r
    have h2 := ih (n := n - k) (N := N - (k - 1)) fun i hi => by
      have h3 := h (i + 1) (by omega)
      rw [mul_add, mul_one, mul_add, mul_one] at h3
      rw [Nat.sub_sub, add_comm k]
      omega
    have h4 : ∀ i, treeMu k (n - k) (N - (k - 1)) i = treeMu k n N (i + 1) := fun i => by
      simp only [treeMu]
      rw [Nat.sub_sub, Nat.sub_sub, mul_add, mul_one, mul_add, mul_one, add_comm k,
        add_comm (k - 1)]
    rw [prod_range_succ', Nat.factorial_succ]
    simp only [h4] at h2
    have h5 : treeMu k n N 0 = mean n N fun G => (treeCount k G : ℝ) := by simp [treeMu]
    rw [← h2, h5]
    push_cast
    linear_combination (r.factorial : ℝ) * h1

/-- `F(j)`: the quotient of the factorial moment of the order `j` of the number of isolated trees of
order `k` and of `M_{n,N}^j`, which is `1` up to the relative error of (2.16). -/
noncomputable def factorialRatio (k n N j : ℕ) : ℝ :=
  j.factorial * mean n N (fun G => ((treeCount k G).choose j : ℝ)) / treeMean k n N ^ j

variable {N : ℕ → ℕ} {l : Filter ℕ}

/-- When `s_k²` has a positive limit, `M_{n,N}` is at most of the order of the number of edges. For
`k ≥ 2` this holds always; for `k = 1` it holds because `N` is at least of the order `n`. -/
theorem TreeRegime.isBigO_treeMean_edges (H : TreeRegime k N l) (hN : ∀ᶠ n in l, 0 < N n)
    {L : ℝ} (hL : 0 < L) (h : Tendsto (fun n => varianceRatio k (2 * N n / n)) l (𝓝 L)) :
    (fun n => treeMean k n (N n)) =O[l] fun n => (N n : ℝ) := by
  rcases Nat.lt_or_ge 1 k with hk | hk
  · obtain ⟨C, -, hC⟩ := exists_treeMean_le_mul (k := k) hk
    refine IsBigO.of_bound C ?_
    filter_upwards [H.eventually_pos] with n hn
    rw [Real.norm_of_nonneg (treeMean_nonneg _ _ _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hC n (N n) (by exact_mod_cast hn)
  · obtain rfl : k = 1 := le_antisymm hk H.pos
    have hc : 0 < √(L / 2) := Real.sqrt_pos.2 (by linarith)
    refine IsBigO.of_bound (2 / √(L / 2)) ?_
    filter_upwards [H.eventually_pos, hN, h.eventually_const_lt (show L / 2 < L by linarith)]
      with n hn hN hL'
    have hN' : (0 : ℝ) < N n := by exact_mod_cast hN
    set t : ℝ := 2 * N n / n with ht
    have ht0 : 0 < t := by positivity
    -- `s_1(t)² = 1 - (1 + t) e^{-t} ≤ t²`
    have h1 : varianceRatio 1 t ≤ t ^ 2 := by
      rw [varianceRatio_one t ht0.ne']
      nlinarith [Real.add_one_le_exp (-t)]
    have h2 : √(L / 2) ≤ t := Real.sqrt_le_iff.2 ⟨ht0.le, hL'.le.trans h1⟩
    have h3 : treeMean 1 n (N n) ≤ n := by
      have h4 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h5 : treeMean 1 n (N n) = n * Real.exp (-t) := by simp [treeMean, m, ht]
      rw [h5]
      exact mul_le_of_le_one_right hn.le h4
    rw [Real.norm_of_nonneg (treeMean_nonneg _ _ _), Real.norm_of_nonneg hN'.le]
    refine h3.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    calc (n : ℝ) * √(L / 2) ≤ n * t := by gcongr
      _ = 2 * N n := by rw [ht]; field_simp

/-- The relative error of (2.18) and (2.26), times `M_{n,N}`, is bounded when `s_k²` has a positive
limit; in particular the relative error tends to `0`. -/
theorem TreeRegime.isBigO_error_mul_treeMean (H : TreeRegime k N l) (hN : ∀ᶠ n in l, 0 < N n)
    {L : ℝ} (hL : 0 < L) (h : Tendsto (fun n => varianceRatio k (2 * N n / n)) l (𝓝 L)) :
    (fun n => error 1 n (N n) * treeMean k n (N n)) =O[l] fun _ => (1 : ℝ) := by
  have h1 : (fun n => 1 / (N n : ℝ) * treeMean k n (N n)) =O[l] fun _ => (1 : ℝ) := by
    refine ((isBigO_refl (fun n => 1 / (N n : ℝ)) l).mul
      (H.isBigO_treeMean_edges hN hL h)).congr' EventuallyEq.rfl ?_
    filter_upwards [hN] with n hn
    have : (N n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have h2 : (fun n => (N n : ℝ) ^ 2 / (n : ℝ) ^ 3 * treeMean k n (N n)) =O[l]
      fun _ => (1 : ℝ) := by
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)).trans
      H.isBigO_treeMean_mul_treeError
    have h3 := treeMean_nonneg k n (N n)
    have h4 : (N n : ℝ) ^ 2 / (n : ℝ) ^ 3 ≤ treeError k N n := by
      have h5 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / N n := by positivity
      have h6 : (0 : ℝ) ≤ 1 / n := by positivity
      have h7 : (0 : ℝ) ≤ (N n : ℝ) / (n : ℝ) ^ 2 := by positivity
      unfold treeError pointError
      linarith
    rw [one_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (mul_nonneg h3 (treeError_nonneg _ _ _)), mul_comm]
    exact mul_le_mul_of_nonneg_left h4 h3
  refine (h1.add h2).congr_left fun n => ?_
  simp only [error]
  push_cast
  ring

/-- **The limits of the differences of `F`** when `s_k²` has the positive limit `L`: the number
`M_{n,N}^{d/2} Δ^d F(0)` tends to `0` for odd `d`, and to `(L - 1)^{d/2} d! / (2^{d/2} (d/2)!)` for
even `d`. The hypothesis `h0` is the first moment of (2.26): the mean value of `τ_k` differs from
`M_{n,N}` by a bounded amount. The first difference of the mean values tends to `L - 1`, and the
others are small, because the mean value is analytic in the number of the trees that are taken
away. -/
theorem TreeRegime.tendsto_fwdDiff_factorialRatio (H : TreeRegime k N l) (hN : ∀ᶠ n in l, 0 < N n)
    (hM : Tendsto (fun n => treeMean k n (N n)) l atTop)
    (h0 : (fun n => treeMu k n (N n) 0 - treeMean k n (N n)) =O[l] fun _ => (1 : ℝ))
    {L : ℝ} (h : Tendsto (fun n => varianceRatio k (2 * N n / n)) l (𝓝 L)) (d : ℕ) :
    Tendsto (fun n => √(treeMean k n (N n)) ^ d * Δ_[1]^[d] (factorialRatio k n (N n)) 0) l
      (𝓝 (varianceMoment (L - 1) d)) := by
  have hμ := H.diffOrder_treeMu hM
  have hpos : ∀ᶠ n in l, 0 < treeMean k n (N n) := hM.eventually_gt_atTop 0
  set w : ℕ → ℕ → ℝ := fun n j => treeMu k n (N n) j - treeMean k n (N n) with hw
  have hΔ : ∀ n m j, Δ_[1]^[m + 1] (w n) j = Δ_[1]^[m + 1] (treeMu k n (N n)) j := by
    intro n m j
    have h2 : Δ_[1] (w n) = Δ_[1] (treeMu k n (N n)) := by
      funext j; simp only [hw, fwdDiff]; ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h2]
  -- the differences of the order `m + 1` are `O(M^{-m})`
  have h1 : ∀ m j, (fun n => Δ_[1]^[m + 1] (w n) j) =O[l]
      fun n => (treeMean k n (N n))⁻¹ ^ m := by
    intro m j
    simp only [hΔ]
    refine (hμ (m + 1) j).trans ?_
    have h2 := (H.isBigO_treeMean_mul_treeScale.pow (m + 1)).mul
      (isBigO_refl (fun n => (treeMean k n (N n))⁻¹ ^ m) l)
    refine h2.congr' ?_ (Eventually.of_forall fun n => by simp)
    filter_upwards [hpos] with n hn
    rw [mul_pow, pow_succ (treeMean k n (N n)), inv_pow]
    field_simp
  -- the first difference
  have h2 : ∀ j, Tendsto (fun n => Δ_[1] (w n) j) l (𝓝 (L - 1)) := by
    intro j
    induction j with
    | zero =>
      have h3 := ((H.isBigO_ratio_sub hN).trans_tendsto H.tendsto_treeScale).add (h.sub_const 1)
      rw [zero_add] at h3
      refine h3.congr fun n => ?_
      simp only [hw, fwdDiff, zero_add]; ring
    | succ j ih =>
      have h3 := (h1 1 j).trans_tendsto (((tendsto_inv_atTop_zero.comp hM).pow 1).trans_eq
        (by rw [zero_pow one_ne_zero]))
      have h4 := ih.add h3
      rw [add_zero] at h4
      refine h4.congr fun n => ?_
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id, fwdDiff]; ring
  have h3 : ∀ j, (fun n => w n j) =O[l] fun _ => (1 : ℝ) := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih =>
      refine (ih.add ((h2 j).isBigO_one ℝ)).congr_left fun n => ?_
      simp only [fwdDiff]; ring
  refine tendsto_fwdDiff_of_step hM ?_ (fun j => ?_) h3 h2 h1 d 0
  · filter_upwards [H.eventually_le_choose 0] with n hn
    simp only [factorialRatio, Nat.choose_zero_right, Nat.cast_one, Nat.factorial_zero, pow_zero,
      div_one, one_mul]
    exact mean_const (by simpa using hn.2.2) 1
  · have h4 : ∀ᶠ n in l, ∀ i ∈ range (j + 2), (k - 1) * i ≤ N n ∧ N n ≤ (n - k * i).choose 2 :=
      (eventually_all_finset _).2 fun i _ => (H.eventually_le_choose i).mono fun n hn => hn.2
    filter_upwards [h4, hpos] with n h4 hn
    have h5 := factorial_mul_mean_choose_treeCount H.pos (j + 1) (n := n) (N := N n)
      fun i hi => h4 i (mem_range.2 (by omega))
    have h6 := factorial_mul_mean_choose_treeCount H.pos j (n := n) (N := N n)
      fun i hi => h4 i (mem_range.2 (by omega))
    rw [factorialRatio, factorialRatio, h5, h6, prod_range_succ, pow_succ]
    simp only [hw]
    field_simp
    ring

/-- Along an ultrafilter on which `M_{n,N}` tends to infinity, either `s_k²` has a positive limit,
or `k ≤ 2` and `N / n` tends to `0`. -/
theorem TreeRegime.varianceRatio_dichotomy {U : Ultrafilter ℕ} (H : TreeRegime k N U)
    (hN : ∀ᶠ n in (U : Filter ℕ), 0 < N n) :
    (∃ L : ℝ, 0 < L ∧ Tendsto (fun n => varianceRatio k (2 * N n / n)) U (𝓝 L)) ∨
      (k ≤ 2 ∧ Tendsto (fun n => (N n : ℝ) / n) U (𝓝 0)) := by
  by_cases h : Tendsto (fun n => 2 * (N n : ℝ) / n) U atTop
  · exact Or.inl ⟨1, one_pos, (tendsto_varianceRatio_atTop H.pos).comp h⟩
  rw [Filter.tendsto_atTop] at h
  push Not at h
  obtain ⟨A, hA⟩ := h
  have h1 : ∀ᶠ n in (U : Filter ℕ), 2 * (N n : ℝ) / n ∈ Set.Icc 0 A := by
    filter_upwards [hA] with n hn
    exact ⟨by positivity, hn.le⟩
  obtain ⟨c, hc, h2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A)).ultrafilter_le_nhds'
    (U.map fun n => 2 * (N n : ℝ) / n) h1
  have h3 : Tendsto (fun n => 2 * (N n : ℝ) / n) U (𝓝 c) := h2
  rcases eq_or_lt_of_le hc.1 with h4 | h4
  · rw [← h4] at h3
    rcases Nat.lt_or_ge 2 k with h6 | h6
    · refine Or.inl ⟨1, one_pos, (tendsto_varianceRatio_zero h6).comp
        (tendsto_nhdsWithin_iff.2 ⟨h3, ?_⟩)⟩
      filter_upwards [hN, H.eventually_pos] with n hN hn
      have hN' : (0 : ℝ) < N n := by exact_mod_cast hN
      exact Set.mem_Ioi.2 (by positivity)
    · refine Or.inr ⟨h6, ?_⟩
      have := h3.div_const 2
      rw [zero_div] at this
      exact this.congr fun n => by ring
  · exact Or.inl ⟨_, varianceRatio_pos_of_pos H.pos h4,
      (continuousAt_varianceRatio h4.ne').tendsto.comp h3⟩

end Erdos1960
