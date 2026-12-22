module

public import Erdos1960.Model.Prob
public import Erdos1960.Section8.JoinedPaths
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 8: long shortest paths

The mean number of the paths with `l` edges is at most `n (n N / binom(n, 2))^l`. It is small for
`N < n/2` when `l` is large against `n / (n - 2N)`; for `N = n/2 - n^{2/3}` no two points of a
component have a distance larger than `2 n^{1/3} log n`, with probability tending to `1`. -/

@[expose] public section

namespace Erdos1960

open Filter Finset Topology

variable {n N : ℕ}

/-- The probability that two points have a finite distance greater than `l` in some subgraph of
`Γ_{n,N}` is at most the mean number of the paths with `l` edges. -/
theorem prob_lt_dist_le (h : N ≤ n.choose 2) (l : ℕ) :
    prob n N (fun G => ∃ H ≤ G, ∃ u v, l < H.dist u v) ≤
      (n : ℝ) ^ (l + 1) * ((N : ℝ) / n.choose 2) ^ l := by
  classical
  let E : (Fin (l + 1) → Fin n) → Finset (Sym2 (Fin n)) := fun f =>
    univ.image fun i : Fin l => s(f i.castSucc, f i.succ)
  have hE : ∀ f, Function.Injective f → #(E f) = l ∧ E f ⊆ pairs n := by
    intro f hf
    constructor
    · rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro i j hij
      rcases Sym2.eq_iff.1 hij with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective l (hf h1)
      · have h1 := congrArg Fin.val (hf h1)
        have h2 := congrArg Fin.val (hf h2)
        simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
        omega
    · intro e he
      obtain ⟨i, -, rfl⟩ := mem_image.1 he
      rw [mem_pairs, Sym2.mk_isDiag_iff]
      exact fun h => absurd (congrArg Fin.val (hf h)) (by simp)
  calc prob n N (fun G => ∃ H ≤ G, ∃ u v, l < H.dist u v)
      ≤ prob n N (fun G => ∃ f ∈ (univ : Finset (Fin (l + 1) → Fin n)).filter Function.Injective,
          (E f : Set (Sym2 (Fin n))) ⊆ G.edgeSet) := by
        refine prob_mono fun G _ => ?_
        rintro ⟨H, hH, u, v, huv⟩
        have hr : H.Reachable u v := SimpleGraph.Reachable.of_dist_ne_zero (by omega)
        refine ⟨fun i => geodesic H u v i.val, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
        · intro i j hij
          have h1 := congrArg (H.dist u) hij
          simp only at h1
          rw [dist_geodesic hr (by omega), dist_geodesic hr (by omega)] at h1
          exact Fin.ext h1
        · intro e he
          obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 he)
          exact hH ((geodesic_adj hr (by simp only [Fin.val_castSucc]; omega)
            (by simp only [Fin.val_succ]; omega)).2 (Or.inl (by simp)))
    _ ≤ ∑ f ∈ (univ : Finset (Fin (l + 1) → Fin n)).filter Function.Injective,
          prob n N (fun G => (E f : Set (Sym2 (Fin n))) ⊆ G.edgeSet) := prob_exists_le _ _
    _ ≤ ∑ _f ∈ (univ : Finset (Fin (l + 1) → Fin n)).filter Function.Injective,
          ((N : ℝ) / n.choose 2) ^ l := by
        refine sum_le_sum fun f hf => ?_
        obtain ⟨h1, h2⟩ := hE f (mem_filter.1 hf).2
        exact (prob_subset_le h2 h).trans (by rw [h1])
    _ ≤ (n : ℝ) ^ (l + 1) * ((N : ℝ) / n.choose 2) ^ l := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        refine (Nat.cast_le.2 (card_filter_le _ _)).trans (le_of_eq ?_)
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        push_cast; ring

/-! ### A little below `n/2` -/

/-- The number of edges `n/2 - n^{2/3}`, rounded. -/
noncomputable def startEdges (n : ℕ) : ℕ := n / 2 - ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊

/-- The bound `2 n^{1/3} log n` of the lengths of the paths, rounded. -/
noncomputable def pathBound (n : ℕ) : ℕ := ⌈2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n⌉₊

/-- Powers of `t = n^{1/12}`. -/
theorem rpow_twelfth {n : ℕ} (hn : 1 ≤ n) : ∃ t : ℝ, t = (n : ℝ) ^ (1 / 12 : ℝ) ∧ 1 ≤ t ∧
    (n : ℝ) = t ^ 12 ∧ (n : ℝ) ^ (1 / 3 : ℝ) = t ^ 4 ∧ (n : ℝ) ^ (2 / 3 : ℝ) = t ^ 8 ∧
      (n : ℝ) ^ (3 / 4 : ℝ) = t ^ 9 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ k : ℕ, ((n : ℝ) ^ (1 / 12 : ℝ)) ^ k = (n : ℝ) ^ ((k : ℝ) / 12) := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  refine ⟨_, rfl, Real.one_le_rpow hn1 (by norm_num), ?_, ?_, ?_, ?_⟩ <;> rw [key] <;> norm_num

theorem tendsto_twelfth : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 12 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- `n/2 - n^{2/3} - 1 ≤ N₁ ≤ n/2 - n^{2/3} + 1` from some point on. -/
theorem eventually_startEdges : ∀ᶠ n : ℕ in atTop,
    (n / 2 - (n : ℝ) ^ (2 / 3 : ℝ) - 1 ≤ startEdges n ∧
      (startEdges n : ℝ) ≤ n / 2 - (n : ℝ) ^ (2 / 3 : ℝ) + 1) := by
  filter_upwards [tendsto_twelfth.eventually_ge_atTop 2, eventually_ge_atTop 1] with n ht hn
  obtain ⟨t, htn, ht1, hn12, -, h8, -⟩ := rpow_twelfth hn
  rw [← htn] at ht
  have h1 : ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊ ≤ n / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h2 : ((⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊ * 2 : ℕ) : ℝ) ≤ n := by
      push_cast
      calc (⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊ * 2 : ℝ) ≤ t ^ 8 * t := by
            gcongr
            rw [← h8]; exact Nat.floor_le (by positivity)
        _ = t ^ 9 := by ring
        _ ≤ t ^ 12 := pow_le_pow_right₀ ht1 (by norm_num)
        _ = n := hn12.symm
    exact_mod_cast h2
  have h3 := Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ))
  have h4 := (Nat.lt_floor_add_one ((n : ℝ) ^ (2 / 3 : ℝ))).le
  have h5 : n ≤ 2 * (n / 2) + 1 := by omega
  have h5' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h5
  have h6 : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
  rw [startEdges, Nat.cast_sub h1]
  constructor <;> linarith

theorem startEdges_le (n : ℕ) : (startEdges n : ℝ) ≤ n / 2 := by
  have h1 : (startEdges n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
  exact h1.trans Nat.cast_div_le

/-- `|N₁ - n/2| ≤ 2 n^{2/3}` from some point on. -/
theorem eventually_abs_startEdges_sub_le : ∀ᶠ n : ℕ in atTop,
    |(startEdges n : ℝ) - n / 2| ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  filter_upwards [eventually_startEdges, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨t, -, ht1, -, -, h8, -⟩ := rpow_twelfth hn1
  have h1 : 1 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by rw [h8]; exact one_le_pow₀ ht1
  rw [abs_le]
  constructor <;> linarith [hn.1, hn.2]

/-- `n²/4 + n ≤ binom(n, 2) ≤ n²/2`. -/
theorem choose_two_bounds {n : ℕ} (hn : 6 ≤ n) :
    (n : ℝ) ^ 2 / 4 + n ≤ n.choose 2 ∧ (n.choose 2 : ℝ) ≤ n ^ 2 / 2 := by
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_choose_two]
  constructor <;> nlinarith

theorem admissible_startEdges : Admissible startEdges := by
  filter_upwards [eventually_ge_atTop 6] with n hn
  have h1 := startEdges_le n
  have h2 := (choose_two_bounds hn).1
  have h3 : (startEdges n : ℝ) ≤ n.choose 2 := by nlinarith
  exact_mod_cast h3

/-- With probability tending to `1` no two points of a component of a subgraph of `Γ_{n,N₁}` have a
distance larger than `2 n^{1/3} log n`. -/
theorem tendsto_prob_lt_dist : Tendsto (fun n => prob n (startEdges n) fun G =>
    ∃ H ≤ G, ∃ u v, pathBound n < H.dist u v) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [tendsto_twelfth.eventually_ge_atTop 3, eventually_startEdges,
    admissible_startEdges, eventually_ge_atTop 6] with n ht hN hNa hn
  obtain ⟨t, htn, ht1, hn12, h4, h8, -⟩ := rpow_twelfth (show 1 ≤ n by omega)
  rw [← htn] at ht
  have ht0 : 0 < t := by linarith
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  refine (prob_lt_dist_le hNa (pathBound n)).trans ?_
  -- `n N₁ / binom(n, 2) ≤ 1 - n^{-1/3} ≤ exp(-n^{-1/3})`
  have h1 : (n : ℝ) * ((startEdges n : ℝ) / n.choose 2) ≤ Real.exp (-(1 / t ^ 4)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have h2 : (n : ℝ) * ((startEdges n : ℝ) / n.choose 2) = 2 * startEdges n / (n - 1) := by
      rw [Nat.cast_choose_two]
      have : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [h2, div_le_iff₀ (by linarith)]
    have h3 : 1 / t ^ 4 * n = t ^ 8 := by rw [hn12]; field_simp
    have h4 : 3 ≤ t ^ 8 := ht.trans (le_self_pow₀ ht1 (by norm_num))
    have h5 : (0 : ℝ) < 1 / t ^ 4 := by positivity
    have h6 := hN.2
    rw [h8] at h6
    nlinarith
  have h7 : Real.exp (-(1 / t ^ 4)) ^ pathBound n ≤ Real.exp (-(2 * Real.log n)) := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have h9 : 2 * t ^ 4 * Real.log n ≤ pathBound n := by rw [← h4]; exact Nat.le_ceil _
    have : 2 * Real.log n ≤ pathBound n * (1 / t ^ 4) := by
      calc 2 * Real.log n = 2 * t ^ 4 * Real.log n * (1 / t ^ 4) := by field_simp
        _ ≤ _ := by gcongr
    linarith
  calc (n : ℝ) ^ (pathBound n + 1) * ((startEdges n : ℝ) / n.choose 2) ^ pathBound n
      = n * ((n : ℝ) * ((startEdges n : ℝ) / n.choose 2)) ^ pathBound n := by ring
    _ ≤ n * Real.exp (-(1 / t ^ 4)) ^ pathBound n := by gcongr
    _ ≤ n * Real.exp (-(2 * Real.log n)) := by gcongr
    _ = 1 / n := by
        rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hn0]; field_simp

end Erdos1960
