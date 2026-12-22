module

public import Erdos1960.Section5.ShortCycles
public import Erdos1960.Section8.CrossingMoments
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Section 8: cycles with crossing diagonals for `N ~ cn`, `c > 1/2`

The cycles are of order `k`, about `log⁴ n`, and the end points of their diagonals cut them into
arcs with at least about `log² n` edges. The mean number of the cycles of this order with three
diagonals tends to infinity, because `(2N / n) ^ k` is of larger order than every power of `n`;
about one out of `15` choices of the three diagonals is crossing and has such arcs; and the second
moment is asymptotically the square of the mean. -/

@[expose] public section

namespace Erdos1960.CrossingCount

open Finset Filter Topology

/-! ### The order of the cycles and the length of the arcs -/

/-- The least length of the arcs, about `log² n`. -/
noncomputable def arcLength (n : ℕ) : ℕ := ⌈Real.log n ^ 2⌉₊ + 1

/-- The order of the cycles, about `log⁴ n`. -/
noncomputable def cycleOrder (n : ℕ) : ℕ := arcLength n ^ 2

theorem arcLength_pos (n : ℕ) : 0 < arcLength n := Nat.succ_pos _

instance (n : ℕ) : NeZero (cycleOrder n) := ⟨(pow_pos (arcLength_pos n) 2).ne'⟩

theorem tendsto_log_natCast : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_arcLength : Tendsto arcLength atTop atTop := by
  refine tendsto_atTop_mono (fun n => Nat.le_succ _) (tendsto_nat_ceil_atTop.comp ?_)
  exact (tendsto_pow_atTop two_ne_zero).comp tendsto_log_natCast

theorem arcLength_le_cycleOrder (n : ℕ) : arcLength n ≤ cycleOrder n :=
  Nat.le_self_pow two_ne_zero _

/-- The powers of the order of the cycles are small against `n`. -/
theorem tendsto_cycleOrder_pow_div (j : ℕ) :
    Tendsto (fun n : ℕ => (cycleOrder n : ℝ) ^ j / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 9 ^ j * (Real.log n ^ (4 * j) / n)) atTop (𝓝 0) := by
    have := (Real.isLittleO_pow_log_id_atTop (n := 4 * j)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
    simpa using this.const_mul (9 ^ j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [tendsto_log_natCast.eventually_ge_atTop 1] with n hn
  have h2 : (arcLength n : ℝ) ≤ 3 * Real.log n ^ 2 := by
    have h3 := (Nat.ceil_lt_add_one (sq_nonneg (Real.log n))).le
    have h4 : 1 ≤ Real.log n ^ 2 := one_le_pow₀ hn
    rw [arcLength]; push_cast; linarith
  have h5 : (cycleOrder n : ℝ) ≤ 9 * Real.log n ^ 4 := by
    calc (cycleOrder n : ℝ) = (arcLength n : ℝ) ^ 2 := by rw [cycleOrder]; push_cast; rfl
      _ ≤ (3 * Real.log n ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  calc (cycleOrder n : ℝ) ^ j / n ≤ (9 * Real.log n ^ 4) ^ j / n := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

/-- For `ρ < 1`, the power of `ρ` with the length of the arcs as exponent is smaller than
`1 / n ^ 5`. -/
theorem eventually_pow_arcLength_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) :
    ∀ᶠ n : ℕ in atTop, ρ ^ arcLength n ≤ 1 / (n : ℝ) ^ 5 := by
  have hl : Real.log ρ < 0 := Real.log_neg hρ0 hρ
  filter_upwards [tendsto_log_natCast.eventually_ge_atTop (5 / -Real.log ρ),
    eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 : Real.log n ^ 2 ≤ arcLength n := by
    rw [arcLength]; push_cast
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have h2 : 5 ≤ Real.log n * -Real.log ρ := (div_le_iff₀ (by linarith)).1 hn
  have h3 : 0 ≤ Real.log n := le_trans (by apply div_nonneg <;> linarith) hn
  rw [one_div, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_inv,
    Real.log_pow]
  push_cast
  calc (arcLength n : ℝ) * Real.log ρ ≤ Real.log n ^ 2 * Real.log ρ :=
        mul_le_mul_of_nonpos_right h1 hl.le
    _ = -(Real.log n * (Real.log n * -Real.log ρ)) := by ring
    _ ≤ -(Real.log n * 5) := by gcongr
    _ = _ := by ring

/-! ### The influence of the common edges -/

/-- The bound for the influence of the common edges on the second moment. -/
noncomputable def overlapError (C ρ : ℝ) (n : ℕ) : ℝ :=
  192 * (5 * (2 * C) ^ 5 * ((cycleOrder n : ℝ) ^ 10 / n) + 6 * (n : ℝ) ^ 4 * ρ ^ (arcLength n - 1))

theorem tendsto_overlapError {C ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) :
    Tendsto (overlapError C ρ) atTop (𝓝 0) := by
  have h1 := (tendsto_cycleOrder_pow_div 10).const_mul (5 * (2 * C) ^ 5)
  have h2 : Tendsto (fun n : ℕ => 6 * (n : ℝ) ^ 4 * ρ ^ (arcLength n - 1)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => 6 / ρ * (1 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (6 / ρ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [eventually_pow_arcLength_le hρ0 hρ, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h4 : ρ ^ (arcLength n - 1) = ρ ^ arcLength n / ρ := by
      rw [eq_div_iff hρ0.ne', ← pow_succ, Nat.sub_add_cancel (arcLength_pos n)]
    rw [h4]
    calc 6 * (n : ℝ) ^ 4 * (ρ ^ arcLength n / ρ) ≤ 6 * (n : ℝ) ^ 4 * (1 / (n : ℝ) ^ 5 / ρ) := by
          gcongr
      _ = _ := by field_simp
  have h3 := (h1.add h2).const_mul 192
  rw [mul_zero, zero_add, mul_zero] at h3
  exact h3

/-- A power of a sum with a small second term, against the falling factorial. -/
theorem pow_le_three_mul_descFactorial {n k : ℕ} {a : ℝ} (ha : 0 ≤ a) (hk : 2 * k ≤ n)
    (hak : 2 * (k * (a + k)) ≤ n) (hn : 0 < n) :
    ((n : ℝ) + a) ^ k ≤ 3 * n.descFactorial k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : 2 * (k : ℝ) ≤ n := by exact_mod_cast hk
  have h0 : (0 : ℝ) < n - k := by linarith
  have h1 : ((n : ℝ) - k) ^ k ≤ n.descFactorial k := by
    have h2 := Nat.pow_sub_le_descFactorial n k
    calc ((n : ℝ) - k) ^ k ≤ ((n + 1 - k : ℕ) : ℝ) ^ k := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          gcongr
          linarith
      _ ≤ _ := by exact_mod_cast h2
  have h3 : ((n : ℝ) + a) = (n - k) * (1 + (a + k) / (n - k)) := by field_simp; ring
  calc ((n : ℝ) + a) ^ k = (n - k) ^ k * (1 + (a + k) / (n - k)) ^ k := by rw [h3, mul_pow]
    _ ≤ n.descFactorial k * 3 := by
        refine mul_le_mul h1 ?_ (by positivity) (by positivity)
        calc (1 + (a + k) / ((n : ℝ) - k)) ^ k ≤ Real.exp ((a + k) / (n - k)) ^ k := by
              gcongr
              rw [add_comm]; exact Real.add_one_le_exp _
          _ = Real.exp (k * ((a + k) / (n - k))) := by rw [← Real.exp_natCast_mul]
          _ ≤ Real.exp 1 := by
              refine Real.exp_le_exp.2 ?_
              rw [← mul_div_assoc, div_le_one h0]
              linarith
          _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    _ = _ := mul_comm _ _

/-- The bound for the influence of the common edges, for all large `n`. -/
theorem eventually_sum_pow_le {C ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (hC : C = 1 / (1 - ρ)) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, 1 ≤ q → q ≤ ρ * n → ∀ f : Fin (cycleOrder n) ↪ Fin n,
      ∀ D ∈ longTriples (cycleOrder n) (arcLength n),
        ∀ D' ∈ longTriples (cycleOrder n) (arcLength n),
          ∑ x : Fin (cycleOrder n) ↪ Fin n, q ^ #(shapeEdges f D ∩ shapeEdges x D') ≤
            (1 + overlapError C ρ n) * n.descFactorial (cycleOrder n) := by
  have hC1 : 1 ≤ C := by rw [hC, le_div_iff₀ (by linarith)]; linarith
  have h1 := (tendsto_cycleOrder_pow_div 2).eventually_le_const
    (show (0 : ℝ) < 1 / (2 * (2 * C + 1)) by positivity)
  filter_upwards [h1, eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  set k := cycleOrder n with hk
  set g := arcLength n with hg
  intro q hq hqρ f D hD D' hD'
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have hk2 : 2 * (k * (2 * C * k + k)) ≤ (n : ℝ) := by
    rw [div_le_div_iff₀ hn0' (by positivity)] at hn
    calc _ = (k : ℝ) ^ 2 * (2 * (2 * C + 1)) := by ring
      _ ≤ n := by linarith
  have hk3 : 2 * k ≤ n := by
    have : (2 * k : ℝ) ≤ n := by
      refine le_trans ?_ hk2
      have h2 : 1 ≤ 2 * C * k + k := by nlinarith
      calc (2 * k : ℝ) = 2 * (k * 1) := by ring
        _ ≤ _ := by gcongr
    exact_mod_cast this
  have h2 := sum_pow_card_shape_inter_le hD hD' f hρ hρ0.le hq (by rwa [Fintype.card_fin]) hC
  rw [Fintype.card_fin] at h2
  refine h2.trans ?_
  have hqn : q ≤ n := hqρ.trans (mul_le_of_le_one_left hn0'.le hρ.le)
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have h3 := pow_le_three_mul_descFactorial (a := 2 * C * k) (by positivity) hk3 hk2 hn0
  have h4 : ∑ j ∈ range 5, (k.choose (j + 1) : ℝ) * q ^ j * (2 * C * k / n) ^ (j + 1) ≤
      5 * (2 * C) ^ 5 * ((k : ℝ) ^ 10 / n) := by
    calc _ ≤ ∑ _j ∈ range 5, (2 * C) ^ 5 * ((k : ℝ) ^ 10 / n) := by
          refine sum_le_sum fun j hj => ?_
          have hj5 : j + 1 ≤ 5 := mem_range.1 hj
          calc (k.choose (j + 1) : ℝ) * q ^ j * (2 * C * k / n) ^ (j + 1)
              ≤ (k : ℝ) ^ (j + 1) * (n : ℝ) ^ j * (2 * C * k / n) ^ (j + 1) := by
                gcongr
                exact_mod_cast Nat.choose_le_pow k (j + 1)
            _ = (2 * C) ^ (j + 1) * ((k : ℝ) ^ (2 * (j + 1)) / n) := by
                rw [div_pow, mul_pow]; field_simp; ring
            _ ≤ (2 * C) ^ 5 * ((k : ℝ) ^ 10 / n) := by
                have h5 : (1 : ℝ) ≤ 2 * C := by linarith
                gcongr
                omega
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have h5 : 6 * q ^ 4 * ρ ^ (g - 1) ≤ 6 * (n : ℝ) ^ 4 * ρ ^ (g - 1) := by gcongr
  calc _ ≤ (n.descFactorial k : ℝ) + 64 * (3 * n.descFactorial k) *
        (5 * (2 * C) ^ 5 * ((k : ℝ) ^ 10 / n) + 6 * (n : ℝ) ^ 4 * ρ ^ (g - 1)) := by
        gcongr
    _ = _ := by rw [overlapError]; ring

/-! ### The mean -/

variable {c : ℝ} {N : ℕ → ℕ}

/-- For `N ~ cn` with `c > 1/2` there is a constant `ρ < 1` such that `binom(n, 2) / N ≤ ρ n`. -/
theorem exists_quotient_le (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ n : ℕ in atTop, N n ≤ n.choose 2 ∧ (n : ℝ) / 2 ≤ N n ∧
      1 ≤ (n.choose 2 : ℝ) / N n ∧ (n.choose 2 : ℝ) / N n ≤ ρ * n := by
  obtain ⟨b, hb1, hb2⟩ := exists_between hc
  refine ⟨1 / (2 * b), by positivity, (div_lt_one (by positivity)).2 (by linarith), ?_⟩
  filter_upwards [hN.eventually_const_lt hb2, hN.eventually_lt_const (lt_add_one c),
    eventually_ge_atTop (⌈2 * (c + 1)⌉₊ + 1)] with n h1 h2 h3
  have h4 : 2 * (c + 1) + 1 ≤ n := by
    have h5 := Nat.le_ceil (2 * (c + 1))
    have h6 : ((⌈2 * (c + 1)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
    push_cast at h6
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  rw [lt_div_iff₀ hn0] at h1
  rw [div_lt_iff₀ hn0] at h2
  have hN0 : (0 : ℝ) < N n := by nlinarith
  have h7 : (N n : ℝ) ≤ n.choose 2 := by rw [Nat.cast_choose_two]; nlinarith
  refine ⟨by exact_mod_cast h7, by nlinarith, (one_le_div hN0).2 h7, ?_⟩
  rw [div_le_iff₀ hN0, Nat.cast_choose_two]
  calc (n : ℝ) * (n - 1) / 2 ≤ 1 / (2 * b) * n * (b * n) := by field_simp; nlinarith
    _ ≤ _ := by gcongr

/-- The probability that `t` given edges are present is almost the power `(N / binom(n, 2)) ^ t`
when `t ^ 2` is small against `N`. -/
theorem mul_pow_le_edgeProb {n N t : ℕ} (h : N ≤ n.choose 2) (ht : t ≤ N) (hN : 0 < N) :
    (1 - (t : ℝ) ^ 2 / N) * ((N : ℝ) / n.choose 2) ^ t ≤ edgeProb n N t := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ht' : (t : ℝ) ≤ N := by exact_mod_cast ht
  refine le_trans ?_ (ShortCycles.pow_le_edgeProb h ht)
  have h1 : ((N : ℝ) - t) / n.choose 2 = (1 + -(t / N)) * (N / n.choose 2) := by field_simp; ring
  rw [h1, mul_pow]
  gcongr
  have h2 := one_add_mul_le_pow (a := -((t : ℝ) / N)) (by
    have : (t : ℝ) / N ≤ 1 := (div_le_one hN0).2 ht'
    linarith) t
  calc _ = 1 + t * -((t : ℝ) / N) := by ring
    _ ≤ _ := h2

/-- The number of the edges of a cycle with three diagonals is small against `N ^ (1/2)`. -/
theorem tendsto_edges_sq_div (h : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 ≤ N n) :
    Tendsto (fun n => ((cycleOrder n + 3 : ℕ) : ℝ) ^ 2 / N n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 32 * ((cycleOrder n : ℝ) ^ 2 / n)) atTop (𝓝 0) := by
    simpa using (tendsto_cycleOrder_pow_div 2).const_mul 32
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hk1 : (1 : ℝ) ≤ cycleOrder n := by exact_mod_cast NeZero.pos (cycleOrder n)
  calc ((cycleOrder n + 3 : ℕ) : ℝ) ^ 2 / N n ≤ (4 * (cycleOrder n : ℝ)) ^ 2 / (n / 2) := by
        gcongr
        push_cast
        linarith
    _ = _ := by field_simp; ring

/-- For `N ~ cn` with `c > 1/2`, the mean number of the cycles of order `k` with three chosen
diagonals tends to infinity. -/
theorem tendsto_mean_diagonalTriples (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => mean n (N n) fun G => (shapeCount (diagonalTriples (cycleOrder n)) G : ℝ))
      atTop atTop := by
  obtain ⟨ρ, hρ0, hρ, hq⟩ := exists_quotient_le hc hN
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / 6) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' _ ?_ h1
  have h2 := tendsto_edges_sq_div (hq.mono fun n h => h.2.1)
  filter_upwards [hq, h2.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_pow_arcLength_le hρ0 hρ, eventually_ge_atTop 1,
    (tendsto_cycleOrder_pow_div 2).eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    tendsto_arcLength.eventually_ge_atTop 7] with n ⟨hNM, hNn, hq1, hqρ⟩ ht hρn hn hkn hg
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set k := cycleOrder n with hk
  have hk7 : 7 ≤ k := hg.trans (arcLength_le_cycleOrder n)
  have hk1 : (7 : ℝ) ≤ k := by exact_mod_cast hk7
  have hN0' : (0 : ℝ) < N n := by linarith
  have hN0 : 0 < N n := by exact_mod_cast hN0'
  have hM0 : (0 : ℝ) < n.choose 2 := by exact_mod_cast hN0.trans_le hNM
  set p : ℝ := (N n : ℝ) / n.choose 2 with hp
  have hp0 : 0 < p := by positivity
  have hqp : (n.choose 2 : ℝ) / N n = p⁻¹ := by rw [hp, inv_div]
  rw [hqp] at hqρ
  have htN : k + 3 ≤ N n := by
    have h3 : ((k + 3 : ℕ) : ℝ) ≤ N n := by
      rw [div_le_iff₀ hN0'] at ht
      have h4 : (1 : ℝ) ≤ (k + 3 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k + 3)
      nlinarith
    exact_mod_cast h3
  -- the number of the triples
  have hD : (1 : ℝ) ≤ #(diagonalTriples k) := by
    have h3 : 3 ≤ k * (k - 3) / 2 := by
      rw [Nat.le_div_iff_mul_le two_pos]
      calc 3 * 2 ≤ 7 * 4 := by norm_num
        _ ≤ k * (k - 3) := Nat.mul_le_mul hk7 (by omega)
    rw [card_diagonalTriples (by omega)]
    exact_mod_cast Nat.choose_pos h3
  -- the number of the sequences and the probability
  have h3 : (n : ℝ) ^ k ≤ 3 * n.descFactorial k := by
    rw [div_le_iff₀ hn0] at hkn
    have h4 : 2 * k ≤ n := by
      have : (2 * k : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    have := pow_le_three_mul_descFactorial (n := n) (k := k) (a := 0) le_rfl h4 (by nlinarith) hn
    rwa [add_zero] at this
  have h4 : 1 / 2 * p ^ (k + 3) ≤ edgeProb n (N n) (k + 3) := by
    refine le_trans ?_ (mul_pow_le_edgeProb hNM htN hN0)
    gcongr
    linarith
  -- the power
  have h5 : 1 / (n : ℝ) ≤ p := by
    rw [div_le_iff₀ hn0]
    have h6 : p⁻¹ ≤ n := hqρ.trans (mul_le_of_le_one_left hn0.le hρ.le)
    calc 1 = p * p⁻¹ := (mul_inv_cancel₀ hp0.ne').symm
      _ ≤ p * n := by gcongr
  have h6 : (n : ℝ) ^ 5 ≤ (n * p) ^ k := by
    have h7 : 1 ≤ ρ * (n * p) := by
      calc 1 = p⁻¹ * p := (inv_mul_cancel₀ hp0.ne').symm
        _ ≤ ρ * n * p := by gcongr
        _ = _ := by ring
    have h8 : ρ ^ k ≤ 1 / (n : ℝ) ^ 5 :=
      (pow_le_pow_of_le_one hρ0.le hρ.le (arcLength_le_cycleOrder n)).trans hρn
    calc (n : ℝ) ^ 5 = (n : ℝ) ^ 5 * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ 5 * (ρ * (n * p)) ^ k := by gcongr; exact one_le_pow₀ h7
      _ = (n : ℝ) ^ 5 * ρ ^ k * (n * p) ^ k := by rw [mul_pow]; ring
      _ ≤ (n : ℝ) ^ 5 * (1 / (n : ℝ) ^ 5) * (n * p) ^ k := by gcongr
      _ = _ := by field_simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [mean_shapeCount (by omega) subset_rfl]
  calc (n : ℝ) / 6 ≤ (n : ℝ) ^ 2 / 6 := by gcongr; exact le_self_pow₀ hn1 two_ne_zero
    _ = 1 / 6 * ((n : ℝ) ^ 5 * (1 / n) ^ 3) := by field_simp
    _ ≤ 1 / 6 * ((n * p) ^ k * p ^ 3) := by gcongr
    _ = 1 * ((n : ℝ) ^ k / 3 * (1 / 2 * p ^ (k + 3))) := by rw [mul_pow, pow_add]; ring
    _ ≤ _ := by
        gcongr
        linarith

/-- The proportion of the crossing triples with long arcs among all triples of diagonals of the
cycle tends to `1/15`, as the proportion of all crossing triples. -/
theorem tendsto_card_longTriples_div :
    Tendsto (fun n => (#(longTriples (cycleOrder n) (arcLength n)) : ℝ) /
      #(diagonalTriples (cycleOrder n))) atTop (𝓝 (1 / 15)) := by
  have h1 := tendsto_long_ratio.comp tendsto_arcLength
  have h2 := tendsto_crossing_ratio.comp
    (tendsto_atTop_mono arcLength_le_cycleOrder tendsto_arcLength)
  simp only [Function.comp_def, ncard_crossing_triples] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  all_goals
    filter_upwards [tendsto_arcLength.eventually_ge_atTop 7] with n hg
    have hk7 : 7 ≤ cycleOrder n := hg.trans (arcLength_le_cycleOrder n)
    rw [card_diagonalTriples (by omega)]
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  exacts [choose_le_card_longTriples _ _, card_longTriples_le _ _]

/-- For `N ~ cn` with `c > 1/2`, the mean number of the cycles whose three diagonals are crossing
and have long arcs is about one out of `15` of the mean number of the cycles with three chosen
diagonals. -/
theorem tendsto_mean_div_mean (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => mean n (N n)
        (fun G => (shapeCount (longTriples (cycleOrder n) (arcLength n)) G : ℝ)) /
      mean n (N n) fun G => (shapeCount (diagonalTriples (cycleOrder n)) G : ℝ)) atTop
        (𝓝 (1 / 15)) := by
  refine tendsto_card_longTriples_div.congr' ?_
  filter_upwards [(tendsto_mean_diagonalTriples hc hN).eventually_gt_atTop 0,
    tendsto_arcLength.eventually_ge_atTop 7] with n hμ hg
  have hk7 : 7 ≤ cycleOrder n := hg.trans (arcLength_le_cycleOrder n)
  rw [mean_shapeCount (by omega) subset_rfl] at hμ ⊢
  rw [mean_shapeCount (by omega) (longTriples_subset (by omega)),
    mul_div_mul_right _ _ (right_ne_zero_of_mul hμ.ne')]

/-- For `N ~ cn` with `c > 1/2`, the mean number of the cycles whose three diagonals are crossing
and have long arcs tends to infinity. -/
theorem tendsto_mean_longTriples (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => mean n (N n) fun G =>
      (shapeCount (longTriples (cycleOrder n) (arcLength n)) G : ℝ)) atTop atTop := by
  have h1 := tendsto_mean_diagonalTriples hc hN
  refine (h1.atTop_mul_pos (by norm_num) (tendsto_mean_div_mean hc hN)).congr' ?_
  filter_upwards [h1.eventually_gt_atTop 0] with n hn
  exact mul_div_cancel₀ _ hn.ne'

/-! ### The inequality of Chebyshev -/

/-- For `N ~ cn` with `c > 1/2`, the graph contains with probability tending to `1` a cycle with
three crossing diagonals and long arcs. -/
theorem tendsto_prob_shapeCount_eq_zero (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) fun G =>
      shapeCount (longTriples (cycleOrder n) (arcLength n)) G = 0) atTop (𝓝 0) := by
  obtain ⟨ρ, hρ0, hρ, hq⟩ := exists_quotient_le hc hN
  set C : ℝ := 1 / (1 - ρ) with hC
  have h1 := tendsto_edges_sq_div (hq.mono fun n h => h.2.1)
  -- the bound tends to `0`
  have h2 : Tendsto (fun n => (1 - ((cycleOrder n + 3 : ℕ) : ℝ) ^ 2 / N n)⁻¹ ^ 2 *
      (1 + overlapError C ρ n) - 1) atTop (𝓝 0) := by
    have h3 := (((h1.const_sub 1).inv₀ (by norm_num)).pow 2).mul
      ((tendsto_overlapError (C := C) hρ0 hρ).const_add 1)
    simpa using h3.sub_const 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun n => prob_nonneg _) ?_
  filter_upwards [hq, h1.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_sum_pow_le hρ0 hρ hC, (tendsto_mean_longTriples hc hN).eventually_gt_atTop 0,
    (tendsto_overlapError (C := C) hρ0 hρ).eventually_const_le (show (-1 : ℝ) < 0 by norm_num),
    tendsto_arcLength.eventually_ge_atTop 7]
    with n ⟨hNM, hNn, hq1, hqρ⟩ ht hsum hμ hε hg
  have hk7 : 7 ≤ cycleOrder n := hg.trans (arcLength_le_cycleOrder n)
  have h3 := prob_shapeCount_eq_zero_le (by omega) (longTriples_subset (by omega)) hNM hμ
    (hsum _ hq1 hqρ)
  refine h3.trans (sub_le_sub_right ?_ 1)
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  -- the probability that `k + 3` given edges are present
  have hN0 : 0 < N n := by
    rcases Nat.eq_zero_or_pos (N n) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero] at hq1; linarith
    · exact h0
  have hN0' : (0 : ℝ) < N n := by exact_mod_cast hN0
  have hM0 : (0 : ℝ) < n.choose 2 := by exact_mod_cast hN0.trans_le hNM
  have htN : cycleOrder n + 3 ≤ N n := by
    have h3 : ((cycleOrder n + 3 : ℕ) : ℝ) ≤ N n := by
      rw [div_le_iff₀ hN0'] at ht
      have h4 : (1 : ℝ) ≤ (cycleOrder n + 3 : ℕ) := by
        exact_mod_cast (by omega : 1 ≤ cycleOrder n + 3)
      nlinarith
    exact_mod_cast h3
  have h4 := mul_pow_le_edgeProb hNM htN hN0
  set s : ℝ := 1 - ((cycleOrder n + 3 : ℕ) : ℝ) ^ 2 / N n with hs
  have hs0 : 0 < s := by linarith
  have hp0 : (0 : ℝ) < ((N n : ℝ) / n.choose 2) ^ (cycleOrder n + 3) := by positivity
  have he0 : 0 < edgeProb n (N n) (cycleOrder n + 3) := (mul_pos hs0 hp0).trans_le h4
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [div_le_iff₀ he0, inv_mul_eq_div, le_div_iff₀ hs0, mul_comm]
  exact h4

end Erdos1960.CrossingCount
