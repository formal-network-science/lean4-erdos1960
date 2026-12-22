module

public import Erdos1960.Section2.MeanDifferences
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Section 2: the conditions (2.19) and (2.20)

With `s = (N - n log n / 2k - ((k-1)/2k) n log log n) / n` and `t = 2N / n`, the number `M_{n,N}` of
(2.22) is `(k^{k-2} / k!) (t / log n)^{k-1} e^{-2ks}`. So it tends to infinity if and only if
`N / n^{(k-2)/(k-1)}` tends to infinity and `s` tends to `-∞`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology

variable {k : ℕ}

/-- The quotient of (2.20). -/
noncomputable def upperShift (k n N : ℕ) : ℝ :=
  (N - 1 / (2 * k) * n * Real.log n - (k - 1 : ℝ) / (2 * k) * n * Real.log (Real.log n)) / n

/-- The exponent `2kN/n` of (2.22) in terms of the quotient of (2.20). -/
theorem upperShift_eq (hk : 1 ≤ k) {n : ℕ} (hn : 0 < n) (N : ℕ) :
    k * (2 * N / n : ℝ) = 2 * k * upperShift k n N + Real.log n +
      ((k - 1 : ℕ) : ℝ) * Real.log (Real.log n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [upperShift, Nat.cast_sub hk, Nat.cast_one]
  field_simp
  ring

/-- `M_{n,N}` in terms of the quotient of (2.20). -/
theorem treeMean_eq_upperShift (hk : 1 ≤ k) {n : ℕ} (hn : 3 ≤ n) (N : ℕ) :
    treeMean k n N = (k : ℝ) ^ (k - 2) / k.factorial *
      (2 * N / n / Real.log n) ^ (k - 1) * Real.exp (-(2 * k * upperShift k n N)) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 : Real.exp (-(k * (2 * N / n : ℝ))) =
      Real.exp (-(2 * k * upperShift k n N)) * (n : ℝ)⁻¹ * (Real.log n ^ (k - 1))⁻¹ := by
    have h2 : Real.exp (((k - 1 : ℕ) : ℝ) * Real.log (Real.log n)) = Real.log n ^ (k - 1) := by
      rw [Real.exp_natCast_mul, Real.exp_log hL]
    rw [upperShift_eq hk (by omega) N, neg_add, neg_add, Real.exp_add, Real.exp_add,
      Real.exp_neg (Real.log n), Real.exp_log hn', Real.exp_neg (((k - 1 : ℕ) : ℝ) * _), h2]
  rw [treeMean, m, h1, div_pow (2 * N / n : ℝ) (Real.log n)]
  field_simp

/-- For `k = 1`, `M_{n,N}` is the exponential of the quotient of (2.20), times `-2`. -/
theorem tendsto_treeMean_one_iff (N : ℕ → ℕ) :
    Condition2_20 1 N ↔ Tendsto (fun n => treeMean 1 n (N n)) atTop atTop := by
  have h1 : (fun n => treeMean 1 n (N n)) =ᶠ[atTop]
      fun n => Real.exp (-2 * upperShift 1 n (N n)) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    rw [treeMean_eq_upperShift le_rfl hn]
    simp
  rw [tendsto_congr' h1, Real.tendsto_exp_comp_atTop,
    tendsto_const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)]
  rfl

/-- The power `k - 1` of the quotient of (2.19) is `n (N/n)^{k-1}`. -/
theorem edges_div_pow_eq (hk : 2 ≤ k) {n : ℕ} (hn : 0 < n) (N : ℕ) :
    (N / (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) ^ (k - 1) = n * (N / n : ℝ) ^ (k - 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) ^ (k - 1) = (n : ℝ) ^ (k - 2) := by
    rw [← Real.rpow_mul_natCast hn'.le, ← Real.rpow_natCast]
    congr 1
    have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : (k : ℝ) - 1 ≠ 0 := by linarith
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hk]
    push_cast
    field_simp
  rw [div_pow, h1, div_pow]
  have h4 : (n : ℝ) ^ (k - 1) = n ^ (k - 2) * n := by
    rw [← pow_succ]; congr 1; omega
  rw [h4]
  field_simp

/-- (2.19) and (2.20) hold if and only if `M_{n,N}` tends to infinity. -/
theorem tendsto_treeMean_iff (hk : 2 ≤ k) (N : ℕ → ℕ) :
    Condition2_19 k N ∧ Condition2_20 k N ↔
      Tendsto (fun n => treeMean k n (N n)) atTop atTop := by
  have hk1 : 1 ≤ k := by omega
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have he : k - 1 ≠ 0 := by omega
  set κ : ℝ := (k : ℝ) ^ (k - 2) / k.factorial with hκ
  have hκ0 : 0 < κ := by positivity
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  constructor
  · rintro ⟨h19, h20⟩
    have h20' : Tendsto (fun n => upperShift k n (N n)) atTop atBot := h20
    have f1 : Tendsto (fun n => κ * (1 / (2 * k)) ^ (k - 1) *
        Real.exp (-(2 * k * upperShift k n (N n)))) atTop atTop := by
      refine Tendsto.const_mul_atTop (by positivity) (Real.tendsto_exp_atTop.comp ?_)
      exact tendsto_neg_atBot_atTop.comp (h20'.const_mul_atBot (by positivity))
    have f2 : Tendsto (fun n => κ * Real.exp (-k) * 2 ^ (k - 1) *
        (N n / (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) ^ (k - 1)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) ((tendsto_pow_atTop he).comp h19)
    have f3 : Tendsto (fun n : ℕ => κ * Real.exp (Real.log n / 2)) atTop atTop :=
      Tendsto.const_mul_atTop hκ0 (Real.tendsto_exp_atTop.comp (hlog.atTop_div_const two_pos))
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [f1.eventually_ge_atTop B, f2.eventually_ge_atTop B, f3.eventually_ge_atTop B,
      eventually_ge_atTop 3] with n h1 h2 h3 hn
    have hn' : (0 : ℝ) < n := by positivity
    have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    set t : ℝ := 2 * N n / n with ht
    have ht0 : 0 ≤ t := by positivity
    have hM : treeMean k n (N n) = κ * (n * t ^ (k - 1)) * Real.exp (-(k * t)) := by
      rw [treeMean, m, ← ht, hκ]; ring
    rcases le_or_gt (Real.log n / (2 * k)) t with h4 | h4
    · refine h1.trans ?_
      rw [treeMean_eq_upperShift hk1 hn, ← ht, ← hκ]
      have h5 : 1 / (2 * k) ≤ t / Real.log n := by
        rw [le_div_iff₀ hL]
        calc 1 / (2 * k) * Real.log n = Real.log n / (2 * k) := by ring
          _ ≤ t := h4
      have h6 := pow_le_pow_left₀ (by positivity) h5 (k - 1)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hκ0.le) (Real.exp_pos _).le
    · rcases le_or_gt t 1 with h5 | h5
      · refine h2.trans ?_
        rw [edges_div_pow_eq hk (by omega), hM]
        have h6 : (2 : ℝ) ^ (k - 1) * (n * (N n / n : ℝ) ^ (k - 1)) = n * t ^ (k - 1) := by
          have h7 : t = 2 * (N n / n) := by rw [ht]; ring
          rw [h7, mul_pow]; ring
        calc κ * Real.exp (-k) * 2 ^ (k - 1) * (n * (N n / n : ℝ) ^ (k - 1))
            = κ * (2 ^ (k - 1) * (n * (N n / n : ℝ) ^ (k - 1))) * Real.exp (-k) := by ring
          _ = κ * (n * t ^ (k - 1)) * Real.exp (-k) := by rw [h6]
          _ ≤ κ * (n * t ^ (k - 1)) * Real.exp (-(k * t)) := by
              gcongr
              nlinarith
      · refine h3.trans ?_
        rw [hM]
        have h6 : k * t ≤ Real.log n / 2 := by
          rw [lt_div_iff₀ (by positivity)] at h4
          linarith
        have h7 : Real.exp (Real.log n / 2) = n * Real.exp (-(Real.log n / 2)) := by
          nth_rewrite 2 [← Real.exp_log hn']
          rw [← Real.exp_add]
          congr 1; ring
        rw [h7]
        calc κ * (n * Real.exp (-(Real.log n / 2)))
            ≤ κ * (n * Real.exp (-(k * t))) := by gcongr
          _ = κ * (n * 1) * Real.exp (-(k * t)) := by ring
          _ ≤ κ * (n * t ^ (k - 1)) * Real.exp (-(k * t)) := by
              gcongr
              exact one_le_pow₀ h5.le
  · intro hM
    constructor
    · have h1 : Tendsto (fun n => (N n / (n : ℝ) ^ ((k - 2 : ℝ) / (k - 1))) ^ (k - 1))
          atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ (hM.atTop_div_const
          (show 0 < κ * 2 ^ (k - 1) by positivity))
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (0 : ℝ) < n := by positivity
        rw [edges_div_pow_eq hk hn, div_le_iff₀ (by positivity), treeMean, m]
        have h2 : Real.exp (-(k * (2 * N n / n : ℝ))) ≤ 1 :=
          Real.exp_le_one_iff.2 (by simp; positivity)
        have h3 : (2 * N n / n : ℝ) ^ (k - 1) = 2 ^ (k - 1) * (N n / n : ℝ) ^ (k - 1) := by
          rw [mul_div_assoc, mul_pow]
        rw [h3]
        calc (n : ℝ) * ((k : ℝ) ^ (k - 2) * (2 ^ (k - 1) * (N n / n : ℝ) ^ (k - 1)) *
              Real.exp (-(k * (2 * N n / n))) / k.factorial)
            = n * (N n / n : ℝ) ^ (k - 1) * (κ * 2 ^ (k - 1)) *
              Real.exp (-(k * (2 * N n / n))) := by rw [hκ]; ring
          _ ≤ n * (N n / n : ℝ) ^ (k - 1) * (κ * 2 ^ (k - 1)) * 1 := by gcongr
          _ = _ := mul_one _
      refine Filter.tendsto_atTop.2 fun B => ?_
      filter_upwards [h1.eventually_ge_atTop (|B| ^ (k - 1))] with n hn
      exact (le_abs_self B).trans (le_of_pow_le_pow_left₀ he (by positivity) hn)
    · have h20 : Tendsto (fun n => upperShift k n (N n)) atTop atBot := by
        refine Filter.tendsto_atBot.2 fun B => ?_
        set C : ℝ := κ * ((k - 1).factorial * Real.exp k +
          (k : ℝ) ^ (k - 1) * Real.exp (-(2 * k * B))) with hC
        filter_upwards [hM.eventually_gt_atTop C, eventually_ge_atTop 3,
          hlog.eventually_ge_atTop 1] with n h1 hn hL
        by_contra h2
        rw [not_le] at h2
        refine absurd h1 (not_lt.2 ?_)
        have hn' : (0 : ℝ) < n := by positivity
        set s := upperShift k n (N n) with hs
        have h3 := upperShift_eq hk1 (by omega : 0 < n) (N n)
        rw [← hs] at h3
        have h4 : Real.log (Real.log n) ≤ Real.log n := Real.log_le_self (by linarith)
        have he' : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
        have h5 : 2 * N n / n / Real.log n ≤ max (2 * k * s) 0 + k := by
          rw [div_le_iff₀ (by linarith)]
          have h6 : 2 * k * s ≤ max (2 * k * s) 0 := le_max_left _ _
          have h7 : (0 : ℝ) ≤ max (2 * k * s) 0 := le_max_right _ _
          have h8 : (k - 1 : ℝ) * Real.log (Real.log n) ≤ (k - 1) * Real.log n :=
            mul_le_mul_of_nonneg_left h4 (by linarith)
          have h9 : (0 : ℝ) ≤ 2 * N n / n := by positivity
          have h10 : max (2 * k * s) 0 ≤ max (2 * k * s) 0 * Real.log n :=
            le_mul_of_one_le_right h7 hL
          rw [he'] at h3
          have h11 : 2 * N n / n ≤ k * (2 * N n / n : ℝ) := le_mul_of_one_le_left h9 (by linarith)
          linarith
        have h6 : (0 : ℝ) ≤ 2 * N n / n / Real.log n := by positivity
        rw [treeMean_eq_upperShift hk1 hn, ← hs, ← hκ, hC, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hκ0.le
        have h7 := pow_le_pow_left₀ h6 h5 (k - 1)
        have hx : (0 : ℝ) ≤ (k - 1).factorial * Real.exp k := by positivity
        have hy : (0 : ℝ) ≤ (k : ℝ) ^ (k - 1) * Real.exp (-(2 * k * B)) := by positivity
        rcases le_total 0 (2 * k * s) with h8 | h8
        · rw [max_eq_left h8] at h7
          have h9 := pow_mul_exp_neg_le (k - 1) le_rfl
            (show (0 : ℝ) ≤ 2 * k * s + k by positivity)
          have h10 : Real.exp (-(2 * k * s)) =
              Real.exp (-(1 * (2 * k * s + k))) * Real.exp k := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ ≤ (2 * k * s + k) ^ (k - 1) * Real.exp (-(2 * k * s)) := by gcongr
            _ = (2 * k * s + k) ^ (k - 1) * Real.exp (-(1 * (2 * k * s + k))) * Real.exp k := by
                rw [h10]; ring
            _ ≤ (k - 1).factorial * Real.exp k := by gcongr
            _ ≤ _ := le_add_of_nonneg_right hy
        · rw [max_eq_right h8, zero_add] at h7
          calc _ ≤ (k : ℝ) ^ (k - 1) * Real.exp (-(2 * k * B)) := by gcongr
            _ ≤ _ := le_add_of_nonneg_left hx
      exact h20

end Erdos1960
