module

public import Erdos1960.Section3.Moments
public import Erdos1960.Section4.Theorem4d
public import Erdos1960.Section5.Components
public import Erdos1960.Section5.CycleBounds
public import Erdos1960.Section5.Sums
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # Section 5: the number of all cycles

The mean number `M(H_{n,N})` of all cycles of `Γ_{n,N}` has a finite limit when `N ~ cn` with
`c < 1/2`, and grows like `(log n) / 4` for `N = n/2 + O(√n)`. In probability the number of cycles
is `(log n) / 6`: no cycle is much longer than `n^{1/3}`, and the longer ones make a contribution to
the mean that comes from rare events. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset
open Real (logFalling)

variable {c : ℝ} {N : ℕ → ℕ}

/-- **Section 5** (`s5:sum`). `H_{n,N} = ∑ γ_k`. -/
theorem allCycles_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    allCycles G = ∑ k ∈ Icc 3 n, cycleCount k G := by
  classical
  have hord : ∀ {k : ℕ} {H : G.Subgraph},
      Nonempty (SimpleGraph.cycleGraph k ≃g H.coe) → H.verts.ncard = k := by
    rintro k H ⟨φ⟩
    have := Nat.card_congr φ.toEquiv
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    rw [← Nat.card_coe_set_eq]; exact this.symm
  have : Fintype G.Subgraph := Fintype.ofFinite _
  rw [allCycles, Set.ncard_eq_toFinset_card', card_eq_sum_card_fiberwise
    (f := fun H : G.Subgraph => H.verts.ncard) (t := Icc 3 n)]
  · refine sum_congr rfl fun k hk => ?_
    rw [cycleCount, Set.ncard_eq_toFinset_card']
    congr 1
    ext H
    simp only [mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨j, -, hj⟩, h⟩
      rw [hord hj] at h
      rwa [h] at hj
    · exact fun h => ⟨⟨k, (mem_Icc.1 hk).1, h⟩, hord h⟩
  · intro H hH
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq] at hH
    obtain ⟨k, hk, h⟩ := hH
    have h1 := Set.ncard_le_ncard (Set.subset_univ H.verts) (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    have h2 := hord h
    exact mem_coe.2 (mem_Icc.2 ⟨hk.trans_eq h2.symm, h1⟩)

/-- `M(H_{n,N}) = ∑ M(γ_k)`. -/
theorem mean_allCycles_eq (n N : ℕ) : mean n N (fun G => (allCycles G : ℝ)) =
    ∑ k ∈ Icc 3 n, mean n N fun G => (cycleCount k G : ℝ) := by
  rw [← mean_sum]
  refine mean_congr fun G _ => ?_
  rw [allCycles_eq]
  push_cast
  rfl

/-- **(5.3)** (`eq:5.3`). `M(γ_k) = ((2N/n)^k / 2k) (1 + O(k²/n))`, for `N / n` above a positive
number. -/
theorem equation5_3 {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, ∀ n N k : ℕ, 3 ≤ k → k ≤ n →
    N ≤ n.choose 2 → a ≤ (N : ℝ) / n →
      |mean n N (fun G => (cycleCount k G : ℝ)) - (2 * N / n : ℝ) ^ k / (2 * k)| ≤
        C * ((k : ℝ) ^ 2 / n) * ((2 * N / n : ℝ) ^ k / (2 * k)) := by
  refine ⟨1 + 1 / a, fun n N k hk hkn h haN => ?_⟩
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hk.trans hkn
  have hn0 : (0 : ℝ) < n := by linarith
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have ha' : 0 < 1 / a := by positivity
  have hN1 : a * n ≤ N := (le_div_iff₀ hn0).1 haN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN1
  have hNnat : 0 < N := by exact_mod_cast hN0
  set u : ℝ := (2 * N / n : ℝ) ^ k / (2 * k) with hu
  have hu0 : 0 ≤ u := by positivity
  set A : ℝ := (k : ℝ) ^ 2 / n with hA
  have hA0 : 0 ≤ A := by positivity
  have hup := mean_cycleCount_le hk (by omega) h
  have hM0 : 0 ≤ mean n N fun G => (cycleCount k G : ℝ) :=
    mean_nonneg fun _ _ => Nat.cast_nonneg _
  have hup' : mean n N (fun G => (cycleCount k G : ℝ)) ≤ (1 + (1 + 1 / a) * A) * u := by
    refine hup.trans (mul_le_mul_of_nonneg_right ?_ hu0)
    rw [div_le_iff₀ (by linarith)]
    have h1 : 9 / (n : ℝ) ≤ A := by rw [hA]; gcongr; nlinarith
    have h2 : 9 / (n : ℝ) * (n - 1) = 9 - 9 / n := by field_simp
    have h3 : 9 / (n : ℝ) ≤ 3 := by rw [div_le_iff₀ hn0]; linarith
    have h4 : 9 / (n : ℝ) * (n - 1) ≤ A * (n - 1) := by gcongr; linarith
    have h5 : 0 ≤ 1 / a * A * (n - 1) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hlo : (1 - (1 + 1 / a) * A) * u ≤ mean n N fun G => (cycleCount k G : ℝ) := by
    rcases le_or_gt (1 - (1 + 1 / a) * A) 0 with h1 | h1
    · exact (mul_nonpos_of_nonpos_of_nonneg h1 hu0).trans hM0
    have hB : (k : ℝ) ^ 2 / (2 * N) ≤ 1 / a * A := by
      rw [hA, div_mul_div_comm, one_mul]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hA' : (k : ℝ) ^ 2 / (2 * n) ≤ A := by rw [hA]; gcongr; linarith
    have hAp : 0 ≤ (k : ℝ) ^ 2 / (2 * n) := by positivity
    have hBp : 0 ≤ (k : ℝ) ^ 2 / (2 * N) := by positivity
    have hkM : k ≤ n.choose 2 := by
      refine hkn.trans ?_
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos]
      exact Nat.mul_le_mul_left _ (by omega)
    have h2 := le_descFactorial (a := n) (by omega) k
    have h3 := le_descFactorial hNnat k
    have hMpos : (0 : ℝ) < (n.choose 2).descFactorial k := by
      exact_mod_cast Nat.descFactorial_pos.2 hkM
    have hM1 : (0 : ℝ) < n.choose 2 := by exact_mod_cast (by omega : 0 < n.choose 2)
    have h4 : ((n.choose 2).descFactorial k : ℝ) ≤ (n.choose 2 : ℝ) ^ k := by
      exact_mod_cast Nat.descFactorial_le_pow _ _
    rw [mean_cycleCount_eq hk h, edgeProb_eq_descFactorial h]
    have h5 : (2 * N / n : ℝ) ^ k ≤ (n : ℝ) ^ k * (N : ℝ) ^ k / (n.choose 2 : ℝ) ^ k := by
      rw [← mul_pow, ← div_pow, Nat.cast_choose_two]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_le_div_iff₀ hn0 (by nlinarith)]
      nlinarith
    have h6 : 1 - (1 + 1 / a) * A ≤
        (1 - (k : ℝ) ^ 2 / (2 * n)) * (1 - (k : ℝ) ^ 2 / (2 * N)) := by nlinarith
    have h7 : 0 < 1 - (k : ℝ) ^ 2 / (2 * n) := by nlinarith
    have h8 : 0 < 1 - (k : ℝ) ^ 2 / (2 * N) := by nlinarith
    calc (1 - (1 + 1 / a) * A) * u
        ≤ (1 - (k : ℝ) ^ 2 / (2 * n)) * (1 - (k : ℝ) ^ 2 / (2 * N)) *
          ((n : ℝ) ^ k * (N : ℝ) ^ k / (n.choose 2 : ℝ) ^ k / (2 * k)) := by
          rw [hu]; gcongr
      _ = ((n : ℝ) ^ k * (1 - (k : ℝ) ^ 2 / (2 * n))) *
          ((N : ℝ) ^ k * (1 - (k : ℝ) ^ 2 / (2 * N))) / (n.choose 2 : ℝ) ^ k / (2 * k) := by ring
      _ ≤ (n.descFactorial k : ℝ) * N.descFactorial k / (n.choose 2).descFactorial k /
          (2 * k) := by gcongr
      _ = _ := by ring
  rw [abs_le]
  constructor <;> linarith

/-- For `N ~ cn` the mean number of cycles of a fixed order `k` tends to `(2c)^k / 2k`. -/
theorem tendsto_mean_cycleCount (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n => mean n (N n) fun G => (cycleCount k G : ℝ)) atTop
      (𝓝 ((2 * c) ^ k / (2 * k))) := by
  obtain ⟨C, hC⟩ := equation5_3 (half_pos hc)
  have h1 : Tendsto (fun n => (2 * N n / n : ℝ) ^ k / (2 * k)) atTop
      (𝓝 ((2 * c) ^ k / (2 * k))) := ((tendsto_two_mul_div hN).pow k).div_const _
  have h2 : Tendsto (fun n => C * ((k : ℝ) ^ 2 / n) * ((2 * N n / n : ℝ) ^ k / (2 * k))) atTop
      (𝓝 0) := by
    simpa using ((tendsto_natCast_div_atTop tendsto_id ((k : ℝ) ^ 2)).const_mul C).mul h1
  have h3 : Tendsto (fun n => mean n (N n) (fun G => (cycleCount k G : ℝ)) -
      (2 * N n / n : ℝ) ^ k / (2 * k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop k, admissible_of_tendsto_div hN,
      hN.eventually_const_le (half_lt_self hc)] with n h1 h2 h3
    exact hC n (N n) k hk h1 h2 h3
  simpa using h3.add h1

/-- **Theorem 5a** (`thm:5a`), (5.1). If `N(n) ~ cn` with `0 < c < 1/2`, then the mean number of all
cycles contained in `Γ_{n,N}` tends to `(1/2) log (1 / (1 - 2c)) - c - c²`. -/
theorem theorem5a (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => mean n (N n) fun G => (allCycles G : ℝ)) atTop
      (𝓝 (1 / 2 * Real.log (1 / (1 - 2 * c)) - c - c ^ 2)) := by
  have hsum : HasSum (fun k : ℕ => (2 * c) ^ (k + 3) / (2 * ((k + 3 : ℕ) : ℝ)))
      (1 / 2 * Real.log (1 / (1 - 2 * c)) - c - c ^ 2) := by
    have h1 := (hasSum_nat_add_iff' 2).2 (Real.hasSum_pow_div_log_of_abs_lt_one
      (x := 2 * c) (by rw [abs_lt]; constructor <;> linarith))
    have h2 := h1.mul_left (1 / 2)
    convert h2 using 1
    · funext k
      push_cast
      rw [show (k : ℝ) + 2 + 1 = k + 3 by ring, show k + 2 + 1 = k + 3 from rfl]
      field_simp
    · rw [one_div (1 - 2 * c), Real.log_inv]
      simp only [sum_range_succ, range_zero, sum_empty]
      push_cast
      ring
  obtain ⟨ϱ, hϱ, hϱ1⟩ := exists_between (show 2 * c < 1 by linarith)
  have hϱ0 : 0 < ϱ := by linarith
  have h1 : Tendsto (fun n => ∑' k : ℕ, mean n (N n) fun G => (cycleCount (k + 3) G : ℝ)) atTop
      (𝓝 (∑' k : ℕ, (2 * c) ^ (k + 3) / (2 * ((k + 3 : ℕ) : ℝ)))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k : ℕ => ϱ ^ k)
      (summable_geometric_of_lt_one hϱ0.le hϱ1)
      (fun k => tendsto_mean_cycleCount hc hN (by omega)) ?_
    filter_upwards [eventually_ge_atTop 2, admissible_of_tendsto_div hN,
      (tendsto_two_mul_div hN).eventually_le_const hϱ] with n h1 h2 h3 k
    rw [Real.norm_of_nonneg (mean_nonneg fun _ _ => Nat.cast_nonneg _)]
    calc mean n (N n) (fun G => (cycleCount (k + 3) G : ℝ))
        ≤ (2 * N n / n : ℝ) ^ (k + 3) / (k + 3 : ℕ) := mean_cycleCount_le_two (by omega) h1 h2
      _ ≤ (2 * N n / n : ℝ) ^ (k + 3) :=
        div_le_self (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
      _ ≤ ϱ ^ (k + 3) := by gcongr
      _ ≤ ϱ ^ k := pow_le_pow_of_le_one hϱ0.le hϱ1.le (by omega)
  rw [hsum.tsum_eq] at h1
  refine h1.congr' ?_
  filter_upwards [admissible_of_tendsto_div hN, eventually_ge_atTop 2] with n h2 h3
  rw [mean_allCycles_eq]
  exact (sum_Icc_three_eq_tsum (f := fun k => mean n (N n) fun G => (cycleCount k G : ℝ))
    fun k hk => mean_cycleCount_eq_zero (by omega) h2 hk).symm

/-- A sum of terms that are not negative tends to infinity if the terms have limits whose sum
diverges. -/
private theorem tendsto_sum_atTop {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (hf : ∀ n k, 0 ≤ f n k)
    (hfg : ∀ k, 3 ≤ k → Tendsto (fun n => f n k) atTop (𝓝 (g k))) (h0 : ∀ k, 0 ≤ g k)
    (hg : ¬ Summable g) : Tendsto (fun n => ∑ k ∈ Icc 3 n, f n k) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hg' := (not_summable_iff_tendsto_nat_atTop_of_nonneg h0).1 hg
  obtain ⟨m, hm, hm3⟩ := ((hg'.eventually_gt_atTop (b + ∑ k ∈ range 3, g k)).and
    (eventually_ge_atTop 3)).exists
  have hm' : b < ∑ k ∈ Ico 3 m, g k := by
    rw [sum_Ico_eq_sub _ hm3]; linarith
  have h1 := tendsto_finsetSum (Ico 3 m) fun k hk => hfg k (mem_Ico.1 hk).1
  filter_upwards [h1.eventually_const_lt hm', eventually_ge_atTop m] with n h1 h2
  refine h1.le.trans (sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hf n k)
  intro k hk
  simp only [mem_Ico, mem_Icc] at hk ⊢
  omega

/-- **Section 5** (`thm:5a:unbounded`). The mean number of all cycles does not remain bounded if
`N(n) ~ n/2`. -/
theorem tendsto_mean_allCycles_atTop (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => mean n (N n) fun G => (allCycles G : ℝ)) atTop atTop := by
  simp_rw [mean_allCycles_eq]
  refine tendsto_sum_atTop (g := fun k : ℕ => 1 / 2 * (1 / k : ℝ))
    (fun _ _ => mean_nonneg fun _ _ => Nat.cast_nonneg _) (fun k hk => ?_)
    (fun k => by positivity) ?_
  · convert tendsto_mean_cycleCount one_half_pos hN hk using 2
    rw [mul_one_div_cancel two_ne_zero, one_pow]
    ring
  · rw [summable_mul_left_iff one_half_pos.ne']
    exact Real.not_summable_one_div_natCast

/-- If `x → 1` and `κ (x - 1) → 0`, then `κ log x → 0`. -/
private theorem tendsto_mul_log {κ x : ℕ → ℝ} (hκ : ∀ n, 0 ≤ κ n) (hx : Tendsto x atTop (𝓝 1))
    (h : Tendsto (fun n => κ n * (x n - 1)) atTop (𝓝 0)) :
    Tendsto (fun n => κ n * Real.log (x n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => κ n * (x n - 1) / x n) atTop (𝓝 0) := by
    have h1 := h.div hx one_ne_zero
    rwa [zero_div] at h1
  have h2 : ∀ᶠ n in atTop, 0 < x n := hx.eventually_const_lt one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h ?_ ?_
  · filter_upwards [h2] with n hn
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hκ n)
    have := Real.one_sub_inv_le_log_of_pos hn
    rwa [sub_div, div_self hn.ne', one_div]
  · filter_upwards [h2] with n hn
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hn) (hκ n)

/-- The logarithm of `a (a - 1) ⋯ (a - k + 1) / a^k` is `-k² / 2a + o(1)` when `k = o(a^{2/3})`. -/
private theorem tendsto_logFalling_add {a : ℕ → ℝ} {k : ℕ → ℕ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (h1 : Tendsto (fun n => (k n : ℝ) / a n) atTop (𝓝 0))
    (h3 : Tendsto (fun n => (k n : ℝ) ^ 3 / a n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => logFalling (a n) (k n) + (k n : ℝ) ^ 2 / (2 * a n)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using h1.add h3)
  filter_upwards [ha, h1.eventually_le_const one_half_pos] with n h2 h4
  refine Real.abs_logFalling_add_le h2 ?_
  rw [div_le_iff₀ h2] at h4
  linarith

/-- **(5.4)** (`eq:5.4`). `M(γ_k) ~ e^{-3k²/2n} / 2k` for `N ~ n/2` and `k = o(n^{2/3})`, when
`(2N/n - 1) k` tends to `0`, which the formula needs. The paper assumes only `N ~ n/2`. -/
theorem equation5_4 {k : ℕ → ℕ} (h3 : ∀ᶠ n in atTop, 3 ≤ k n)
    (hk : (fun n => (k n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ))
    (h : Tendsto (fun n => (2 * N n / n - 1 : ℝ) * k n) atTop (𝓝 0))
    (h0 : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    (fun n => mean n (N n) fun G => (cycleCount (k n) G : ℝ)) ~[atTop] fun n =>
      1 / (2 * k n) * Real.exp (-(3 * (k n : ℝ) ^ 2 / (2 * n))) := by
  have hk' : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 0) :=
    hk.tendsto_div_nhds_zero
  have hkn : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => by positivity) ?_ hk'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
    calc (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n := Real.rpow_one _
  have hk3 : Tendsto (fun n : ℕ => (k n : ℝ) ^ 3 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have h1 := hk'.pow 3
    rw [zero_pow three_ne_zero] at h1
    refine h1.congr fun n => ?_
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 / 3 : ℝ)), ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast (n : ℝ) 2]
    norm_num
  have hn0 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n := by
    filter_upwards [eventually_gt_atTop 0] with n hn using by exact_mod_cast hn
  have hN4 : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 4 ≤ N n := by
    filter_upwards [h0.eventually_const_le (show (1 / 4 : ℝ) < 1 / 2 by norm_num), hn0]
      with n h1 h2
    rw [le_div_iff₀ h2] at h1; linarith
  have hkN : Tendsto (fun n => (k n : ℝ) / N n) atTop (𝓝 0) := by
    have h1 := hkn.div h0 (by norm_num)
    rw [zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [hn0] with n h1
    rw [Pi.div_apply, div_div_div_cancel_right₀ h1.ne']
  have hkN3 : Tendsto (fun n => (k n : ℝ) ^ 3 / (N n : ℝ) ^ 2) atTop (𝓝 0) := by
    have h1 := hk3.div (h0.pow 2) (by norm_num)
    rw [zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [hn0] with n h1
    rw [Pi.div_apply, div_pow, div_div_div_cancel_right₀ (by positivity)]
  have hM : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℕ) ∧ (n : ℝ) ≤ (n.choose 2 : ℕ) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn1 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_choose_two]
    constructor <;> nlinarith
  have hkM : Tendsto (fun n => (k n : ℝ) / (n.choose 2 : ℕ)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => by positivity) ?_ hkn
    filter_upwards [hM, hn0] with n h1 h2
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h2 h1.2
  have hkM3 : Tendsto (fun n => (k n : ℝ) ^ 3 / ((n.choose 2 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => by positivity) ?_ hk3
    filter_upwards [hM, hn0] with n h1 h2
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ h2.le h1.2 2)
  have hkM2 : Tendsto (fun n => (k n : ℝ) ^ 2 / (2 * (n.choose 2 : ℕ))) atTop (𝓝 0) := by
    have h1 := (hkn.pow 2).const_mul 2
    rw [zero_pow two_ne_zero, mul_zero] at h1
    refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h1
    filter_upwards [hM, hn0] with n h1 h2
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by positivity)]
    have : 0 ≤ (k n : ℝ) ^ 2 := by positivity
    nlinarith
  have hlog : Tendsto (fun n => (k n : ℝ) * Real.log (2 * N n / (n - 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) / (n - 1)) atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div
        (tendsto_const_nhds.sub (tendsto_natCast_div_atTop tendsto_id 1)) (by norm_num :
          (1 : ℝ) - 0 ≠ 0)
      rw [sub_zero, div_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
      simp only [Pi.div_apply, id]
      rw [div_eq_div_iff (by rw [one_sub_div (by linarith)]; positivity) h2]
      field_simp
    have h2 : ∀ᶠ n : ℕ in atTop, (2 * N n / (n - 1) : ℝ) = 2 * N n / n * (n / (n - 1)) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    refine tendsto_mul_log (fun n => Nat.cast_nonneg _) ?_ ?_
    · have h3 := (tendsto_two_mul_div h0).mul h1
      rw [mul_one_div_cancel two_ne_zero, one_mul] at h3
      exact h3.congr' (h2.mono fun n h => h.symm)
    · have h3 := (h.add hkn).mul h1
      rw [add_zero, zero_mul] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
  have hlast : Tendsto (fun n => (k n : ℝ) / N n / 2 * ((2 * N n / n - 1 : ℝ) * k n)) atTop
      (𝓝 0) := by simpa using (hkN.div_const 2).mul h
  have hNpos : ∀ᶠ n in atTop, (0 : ℝ) < N n := by
    filter_upwards [hN4, hn0] with n h1 h2 using by linarith
  have hsum := ((((hlog.add (tendsto_logFalling_add hn0 hkn hk3)).add
    (tendsto_logFalling_add hNpos hkN hkN3)).sub (tendsto_logFalling_add
      ((hM.and hn0).mono fun n h => h.2.trans_le h.1.2) hkM hkM3)).add hkM2).add hlast
  simp only [add_zero, sub_zero] at hsum
  refine (EventuallyEq.isEquivalent ?_).trans
    (isEquivalent_mul_of_tendsto_one _ (tendsto_exp_one hsum))
  filter_upwards [h3, hn0, hNpos, hN4, hkn.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num),
    admissible_of_tendsto_div h0] with n h1 h2 h3 h4 h5 h6
  rw [div_le_iff₀ h2] at h5
  rw [mean_cycleCount_eq_exp h1 (by exact_mod_cast (by linarith : (k n : ℝ) ≤ n))
    (by exact_mod_cast (by linarith : (k n : ℝ) ≤ N n)) h6, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **Section 5** (`eq:5.4:sum`). `∑ e^{-3k²/2n} / 2k ~ (log n) / 4`. -/
theorem sum_exp_isEquivalent :
    (fun n : ℕ => ∑ k ∈ Icc 3 n, 1 / (2 * k : ℝ) * Real.exp (-(3 * (k : ℝ) ^ 2 / (2 * n)))) ~[atTop]
      fun n : ℕ => 1 / 4 * Real.log n := by
  have h1 : Tendsto (fun n : ℕ => 1 / 4 * Real.log n) atTop atTop :=
    tendsto_log_natCast.const_mul_atTop (by norm_num)
  have h2 : (fun _ : ℕ => (3 : ℝ)) =o[atTop] fun n : ℕ => 1 / 4 * Real.log n :=
    isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp h1))
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) h2
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [one_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  exact abs_sum_exp_sub_le hn

/-- `√n = o(n^s)` for `s > 1/2`. -/
theorem sqrt_isLittleO_rpow {s : ℝ} (hs : 1 / 2 < s) :
    (fun n : ℕ => √(n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ s := by
  have h1 := (tendsto_rpow_neg_atTop (sub_pos.2 hs)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (isLittleO_iff_tendsto' ?_).2 (h1.congr' ?_)
  · filter_upwards [eventually_gt_atTop 0] with n hn h2
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact absurd h2 (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Function.comp_apply, neg_sub, Real.rpow_sub this, Real.sqrt_eq_rpow]

/-- The formula (5.4) holds uniformly in `k ≤ √n / log n` when `N = n/2 + O(√n)`. -/
private theorem abs_mean_cycleCount_sub_le
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => √n)
    (h0 : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 3 ≤ k → (k : ℝ) ≤ √n / Real.log n →
      |mean n (N n) (fun G => (cycleCount k G : ℝ)) -
          1 / (2 * k) * Real.exp (-(3 * (k : ℝ) ^ 2 / (2 * n)))| ≤
        δ * (1 / (2 * k) * Real.exp (-(3 * (k : ℝ) ^ 2 / (2 * n)))) := by
  classical
  by_contra hcon
  rw [not_eventually] at hcon
  set P : ℕ → ℕ → Prop := fun n k => 3 ≤ k ∧ (k : ℝ) ≤ √n / Real.log n ∧
    ¬ |mean n (N n) (fun G => (cycleCount k G : ℝ)) -
          1 / (2 * k) * Real.exp (-(3 * (k : ℝ) ^ 2 / (2 * n)))| ≤
        δ * (1 / (2 * k) * Real.exp (-(3 * (k : ℝ) ^ 2 / (2 * n)))) with hP
  have hcon' : ∃ᶠ n in atTop, ∃ k, P n k := hcon.mono fun n h => by
    push Not at h
    obtain ⟨k, h1, h2, h3⟩ := h
    exact ⟨k, h1, h2, not_le.2 h3⟩
  set κ : ℕ → ℕ := fun n => if h : ∃ k, P n k then h.choose else 3 with hκ
  have hκP : ∀ n, (∃ k, P n k) → P n (κ n) := fun n h => by
    simp only [hκ, h, ↓reduceDIte]
    exact h.choose_spec
  have hκ3 : ∀ n, 3 ≤ κ n := fun n => by
    by_cases h : ∃ k, P n k
    · exact (hκP n h).1
    · simp only [hκ, h, ↓reduceDIte, le_refl]
  have hκle : ∀ n : ℕ, (κ n : ℝ) ≤ 3 + √n / Real.log n := fun n => by
    have h1 : 0 ≤ √(n : ℝ) / Real.log n := div_nonneg (Real.sqrt_nonneg _)
      (Real.log_natCast_nonneg n)
    by_cases h : ∃ k, P n k
    · linarith [(hκP n h).2.1]
    · have : κ n = 3 := by simp only [hκ, h, ↓reduceDIte]
      rw [this]; push_cast; linarith
  have hs : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hκo : (fun n => (κ n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : (fun n => (κ n : ℝ)) =O[atTop] fun n : ℕ => √(n : ℝ) := by
      refine IsBigO.of_bound 4 ?_
      filter_upwards [tendsto_log_natCast.eventually_ge_atTop 1, hs.eventually_ge_atTop 1]
        with n h1 h2
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have := div_le_self (Real.sqrt_nonneg (n : ℝ)) h1
      linarith [hκle n]
    exact h1.trans_isLittleO (sqrt_isLittleO_rpow (by norm_num))
  have hκε : Tendsto (fun n => (2 * N n / n - 1 : ℝ) * κ n) atTop (𝓝 0) := by
    obtain ⟨C, hC0, hC⟩ := hN.exists_pos
    have h1 : Tendsto (fun n : ℕ => 6 * C / √(n : ℝ) + 2 * C / Real.log n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hs).add
        (tendsto_const_nhds.div_atTop tendsto_log_natCast)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hC.bound, tendsto_log_natCast.eventually_ge_atTop 1,
      hs.eventually_ge_atTop 1] with n h1 h2 h3
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
    have hs0 : 0 < √(n : ℝ) := by linarith
    have hss : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
    have hn0 : (0 : ℝ) < n := by rw [← hss]; positivity
    have h4 : (2 * N n / n - 1 : ℝ) = 2 / n * (N n - n / 2) := by field_simp
    have h5 : |(2 * N n / n - 1 : ℝ)| ≤ 2 * C / √n := by
      rw [h4, abs_mul, abs_of_pos (by positivity)]
      calc 2 / (n : ℝ) * |(N n : ℝ) - n / 2| ≤ 2 / n * (C * √n) := by gcongr
        _ = 2 * C / √n := by
          nth_rw 1 [← hss]
          field_simp
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc |(2 * N n / n - 1 : ℝ)| * κ n ≤ 2 * C / √n * (3 + √n / Real.log n) := by
          gcongr
          exact hκle n
      _ = _ := by field_simp; ring
  have h1 := (equation5_4 (.of_forall hκ3) hκo hκε h0).def hδ
  obtain ⟨n, h2, h3⟩ := (hcon'.and_eventually h1).exists
  refine (hκP n h2).2.2 ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h3
  exact h3

/-- `∑ e^{-k²/4n} / k` over `√n / log n < k ≤ n` is at most `log log n + 6`. -/
private theorem sum_exp_cut_le {n : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ Real.log n)
    (hl' : Real.log n ≤ √n) :
    ∑ k ∈ Ioc ⌊√n / Real.log n⌋₊ n, 1 / (k : ℝ) * Real.exp (-((k : ℝ) ^ 2 / (4 * n))) ≤
      Real.log (Real.log n) + 6 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl0 : 0 < Real.log n := by linarith
  have hs0 : 0 < √(n : ℝ) := by linarith
  have h1 : √(n : ℝ) / Real.log n ≤ √n := div_le_self hs0.le hl
  have h2 : ⌊√(n : ℝ)⌋₊ ≤ n := Nat.floor_le_of_le (Real.sqrt_le_self_iff.2 (Or.inr hn1))
  have h3 : ⌊√(n : ℝ) / Real.log n⌋₊ ≤ ⌊√(n : ℝ)⌋₊ := Nat.floor_le_floor h1
  rw [← sum_Ioc_consecutive _ h3 h2]
  have h4 := sum_one_div_Ioc_le ((one_le_div hl0).2 hl') h1
  have h5 := sum_exp_tail_le (c := 1 / 4) (by norm_num) hn
  have h6 : ∑ k ∈ Ioc ⌊√(n : ℝ) / Real.log n⌋₊ ⌊√(n : ℝ)⌋₊,
      1 / (k : ℝ) * Real.exp (-((k : ℝ) ^ 2 / (4 * n))) ≤
        ∑ k ∈ Ioc ⌊√(n : ℝ) / Real.log n⌋₊ ⌊√(n : ℝ)⌋₊, (1 / k : ℝ) := by
    refine sum_le_sum fun k _ => mul_le_of_le_one_right (by positivity) ?_
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h7 : ∑ k ∈ Ioc ⌊√(n : ℝ)⌋₊ n, 1 / (k : ℝ) * Real.exp (-((k : ℝ) ^ 2 / (4 * n))) =
      ∑ k ∈ Ioc ⌊√(n : ℝ)⌋₊ n, 1 / (k : ℝ) * Real.exp (-(1 / 4 * (k : ℝ) ^ 2 / n)) :=
    sum_congr rfl fun k _ => by congr 3; ring
  rw [Real.log_div hs0.ne' hl0.ne'] at h4
  rw [h7]
  linarith

/-- **Theorem 5a** (`thm:5a:critical`), (5.2). For `N = n/2 + O(√n)` the mean number of all cycles
is asymptotically `(log n) / 4`. The paper assumes only `N ~ n/2`, which is not enough: for
`N = n/2 + n^{3/4}` the mean number grows faster than any power of `n`, and for `N = n/2 - n^{9/10}`
it is asymptotically `(log n) / 20`.

The formula (5.4) is uniform in `k ≤ √n / log n`, and these `k` give the sum of `e^{-3k²/2n} / 2k`.
The mean number of the longer cycles is `O(log log n)`. -/
theorem theorem5a_critical (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => √n) :
    (fun n => mean n (N n) fun G => (allCycles G : ℝ)) ~[atTop] fun n : ℕ =>
      1 / 4 * Real.log n := by
  have h0 : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2)) := by
    have h1 : (fun n => (N n : ℝ) - n / 2) =o[atTop] fun n : ℕ => (n : ℝ) := by
      have h2 := hN.trans_isLittleO (sqrt_isLittleO_rpow (s := 1) (by norm_num))
      simpa only [Real.rpow_one] using h2
    have h2 := h1.tendsto_div_nhds_zero.add_const (1 / 2)
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  refine IsEquivalent.trans ?_ sum_exp_isEquivalent
  set e : ℕ → ℕ → ℝ := fun n k => 1 / (2 * k) * Real.exp (-(3 * (k : ℝ) ^ 2 / (2 * n))) with he
  set S : ℕ → ℝ := fun n => ∑ k ∈ Icc 3 n, e n k with hS
  obtain ⟨C, hC0, hC⟩ := hN.exists_pos
  obtain ⟨D, hD0, hD⟩ := mean_cycleCount_le_exp C
  have hlo : (fun n : ℕ => (D + 1) * (Real.log (Real.log n) + 6)) =o[atTop] S := by
    refine IsLittleO.trans_isTheta ?_ sum_exp_isEquivalent.isTheta.symm
    have h1 : (fun n : ℕ => Real.log (Real.log n) + 6) =o[atTop] fun n : ℕ => Real.log n := by
      refine IsLittleO.add ?_ ?_
      · exact Real.isLittleO_log_id_atTop.comp_tendsto tendsto_log_natCast
      · exact isLittleO_const_left.2
          (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_log_natCast))
    exact (h1.const_mul_left _).const_mul_right (by norm_num)
  refine isLittleO_iff.2 fun δ hδ => ?_
  have hsl : ∀ᶠ n : ℕ in atTop, Real.log n ≤ √n := by
    have h1 := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).bound one_pos
    filter_upwards [h1] with n h1
    rw [one_mul, Function.comp_apply, Function.comp_apply, ← Real.sqrt_eq_rpow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
    exact (le_abs_self _).trans h1
  filter_upwards [abs_mean_cycleCount_sub_le hN h0 (half_pos hδ), hlo.bound (half_pos hδ),
    eventually_ge_atTop 2, tendsto_log_natCast.eventually_ge_atTop 1, hsl, hC.bound,
    admissible_of_tendsto_div h0] with n h1 h2 h3 h4 h5 h6 h7
  have he0 : ∀ k, 0 ≤ e n k := fun k => by positivity
  have hS0 : 0 ≤ S n := sum_nonneg fun k _ => he0 k
  have hll : 0 ≤ Real.log (Real.log n) := Real.log_nonneg h4
  rw [Real.norm_of_nonneg hS0, Real.norm_of_nonneg (by positivity)] at h2
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs] at h6
  have h6' : (N n : ℝ) ≤ n / 2 + C * √n := by linarith [le_abs_self ((N n : ℝ) - n / 2)]
  rw [Pi.sub_apply, Real.norm_of_nonneg hS0, Real.norm_eq_abs, mean_allCycles_eq, hS]
  dsimp only
  rw [← sum_sub_distrib]
  set K : ℕ := ⌊√(n : ℝ) / Real.log n⌋₊ with hK
  have h8 : ∀ k ∈ Icc 3 n, |mean n (N n) (fun G => (cycleCount k G : ℝ)) - e n k| ≤
      δ / 2 * e n k + if k ∈ Ioc K n then
        (D + 1) * (1 / (k : ℝ) * Real.exp (-((k : ℝ) ^ 2 / (4 * n)))) else 0 := by
    intro k hk
    rw [mem_Icc] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    split_ifs with hkK
    · have h9 := hD n (N n) k hk.1 h3 h7 h6'
      have h10 : e n k ≤ 1 / (k : ℝ) * Real.exp (-((k : ℝ) ^ 2 / (4 * n))) := by
        rw [he]
        dsimp only
        refine mul_le_mul ?_ (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
          (by positivity)
        · exact one_div_le_one_div_of_le hk0 (by linarith)
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ (k : ℝ) ^ 2 * n := by positivity
          nlinarith
      have h11 : 0 ≤ mean n (N n) fun G => (cycleCount k G : ℝ) :=
        mean_nonneg fun _ _ => Nat.cast_nonneg _
      have h12 : 0 ≤ δ / 2 * e n k := mul_nonneg (by positivity) (he0 k)
      have h13 := he0 k
      have h14 : 0 ≤ D * (1 / (k : ℝ) * Real.exp (-((k : ℝ) ^ 2 / (4 * n)))) := by positivity
      rw [abs_le]
      constructor <;> linarith
    · rw [add_zero]
      refine h1 k hk.1 ?_
      rw [mem_Ioc, not_and_or, not_lt] at hkK
      exact (Nat.le_floor_iff (by positivity)).1 (hkK.resolve_right (by simp [hk.2]))
  calc |∑ k ∈ Icc 3 n, (mean n (N n) (fun G => (cycleCount k G : ℝ)) - e n k)|
      ≤ ∑ k ∈ Icc 3 n, (δ / 2 * e n k + if k ∈ Ioc K n then
        (D + 1) * (1 / (k : ℝ) * Real.exp (-((k : ℝ) ^ 2 / (4 * n)))) else 0) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum h8)
    _ ≤ δ / 2 * S n + (D + 1) * (Real.log (Real.log n) + 6) := by
        rw [sum_add_distrib, ← mul_sum, ← sum_filter]
        refine add_le_add_right ?_ _
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_exp_cut_le (by omega) h4 h5)
          (by positivity))
        rw [mul_sum]
        exact sum_le_sum_of_subset_of_nonneg (fun k hk => (mem_filter.1 hk).2)
          fun k _ _ => by positivity
    _ ≤ δ * S n := by linarith

/-- For `N ~ cn` the mean number of components with `k` points and `k` edges tends to the number
in (3.7). -/
theorem tendsto_mean_componentCount (hc : 0 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n => mean n (N n) fun G => (componentCount k k G : ℝ)) atTop
      (𝓝 (unicyclicParameter k c)) := by
  refine (equation3_11 hk (admissible_of_tendsto_div hN) (tendsto_atTop_of_tendsto_div hc hN)
    (isBigO_of_tendsto_div hN)).symm.tendsto_nhds ?_
  have h3 := tendsto_two_mul_div hN
  rw [unicyclicParameter]
  exact (((h3.mul ((Real.continuous_exp.tendsto _).comp h3.neg)).pow k).div_const _).mul_const _

/-- **Section 5** (`s5:4.18`). (4.18) is not true for `N ~ n/2`: the mean number of points that do
not belong to isolated trees tends to infinity.

Departure from the paper: the paper deduces this from (5.2). The number of cycles is no lower bound
of the number of points outside of trees, because many cycles can have the same points. The points
of the components with exactly one cycle are counted here. Their mean number is `∑ k M(δ_k)`, and
the limits of its terms, by (3.11), have a divergent sum, by (3.13). -/
theorem tendsto_sub_mean_treePoints (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n : ℕ => (n : ℝ) - mean n (N n) fun G => (treePoints G : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun n => ∑ k ∈ Icc 3 n,
      k * mean n (N n) fun G => (componentCount k k G : ℝ)) atTop atTop := by
    refine tendsto_sum_atTop (g := fun k : ℕ => k * unicyclicParameter k (1 / 2))
      (fun n k => mul_nonneg (Nat.cast_nonneg _) (mean_nonneg fun _ _ => Nat.cast_nonneg _))
      (fun k hk => (tendsto_mean_componentCount one_half_pos hN hk).const_mul _) (fun k => ?_) ?_
    · rw [unicyclicParameter]; positivity
    · intro h2
      have h3 := h2.tendsto_atTop_zero
      have h4 : (fun k : ℕ => (k : ℝ) * unicyclicParameter k (1 / 2)) ~[atTop]
          fun _ : ℕ => (1 / 4 : ℝ) := by
        refine ((IsEquivalent.refl (u := fun k : ℕ => (k : ℝ))).mul
          (equation3_13 one_half_pos)).trans (EventuallyEq.isEquivalent ?_)
        filter_upwards [eventually_gt_atTop 0] with k hk
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
        simp only [Pi.mul_apply]
        rw [show (2 * (1 / 2) * Real.exp (1 - 2 * (1 / 2)) : ℝ) = 1 by norm_num, one_pow]
        field_simp
      have h5 := tendsto_nhds_unique h3 (h4.symm.tendsto_nhds tendsto_const_nhds)
      norm_num at h5
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [admissible_of_tendsto_div hN] with n h2
  rw [← mean_unicyclicPoints_eq, le_sub_iff_add_le', ← mean_add]
  calc _ ≤ mean n (N n) fun _ => (n : ℝ) :=
        mean_mono fun G _ => by exact_mod_cast treePoints_add_unicyclicPoints_le G
    _ = n := mean_const h2 _

end Erdos1960
