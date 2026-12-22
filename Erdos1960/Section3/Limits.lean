module

public import Erdos1960.Model.Asymptotic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 3: the limits of the probabilities for subgraphs of a fixed type

The asymptotic values, for `N` that tends to infinity, of the probability that `Γ_{n,N}` contains
`m` given edges, and for `N = O(n)` of the probability that given subgraphs are isolated. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset
open Real (logFalling)

variable {N : ℕ → ℕ}

theorem tendsto_natCast_div_atTop {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) (a : ℝ) :
    Tendsto (fun n => a / (f n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hf)

/-- For a fixed number of factors the logarithm of a falling factorial tends to `0`. -/
theorem tendsto_logFalling {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) (m : ℕ) :
    Tendsto (fun n => logFalling (f n) m) atTop (𝓝 0) := by
  have h : ∀ i ∈ range m, Tendsto (fun n => Real.log (1 - i / (f n : ℝ))) atTop (𝓝 0) := by
    intro i _
    have h1 : Tendsto (fun n => 1 - (i : ℝ) / (f n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_natCast_div_atTop hf i)
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rwa [Real.log_one] at this
  simpa [logFalling] using tendsto_finsetSum _ h

/-- A factor that tends to `1` does not matter. -/
theorem isEquivalent_mul_of_tendsto_one {α : Type*} {l : Filter α} (u : α → ℝ) {v : α → ℝ}
    (hv : Tendsto v l (𝓝 1)) : (fun n => u n * v n) ~[l] u := by
  have h : v ~[l] fun _ => (1 : ℝ) := (isEquivalent_const_iff_tendsto one_ne_zero).2 hv
  have h2 := (IsEquivalent.refl (u := u) (l := l)).mul h
  have h3 : (u * fun _ => (1 : ℝ)) = u := funext fun n => mul_one (u n)
  rwa [h3] at h2

theorem tendsto_exp_one {α : Type*} {l : Filter α} {f : α → ℝ} (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun n => Real.exp (f n)) l (𝓝 1) := by
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hf

theorem descFactorial_isEquivalent (m : ℕ) :
    (fun n : ℕ => (n.descFactorial m : ℝ)) ~[atTop] fun n : ℕ => (n : ℝ) ^ m := by
  have h := isEquivalent_mul_of_tendsto_one (fun n : ℕ => (n : ℝ) ^ m)
    (v := fun n : ℕ => Real.exp (logFalling n m))
    (tendsto_exp_one (tendsto_logFalling tendsto_id m))
  refine (h.symm.trans (EventuallyEq.isEquivalent ?_)).symm
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [Real.cast_descFactorial_eq_exp hn]

theorem tendsto_choose_two : Tendsto (fun n : ℕ => n.choose 2) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_sub_atTop_nat 1)
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos, mul_comm]
  exact Nat.mul_le_mul_right _ hn

/-- `N / binom(n, 2) ~ 2N / n²`. -/
theorem div_choose_two_isEquivalent (N : ℕ → ℕ) :
    (fun n => (N n : ℝ) / n.choose 2) ~[atTop] fun n : ℕ => 2 * N n / (n : ℝ) ^ 2 := by
  have h1 : Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_natCast_div_atTop tendsto_id 1)
    simpa using this.inv₀ one_ne_zero
  refine IsEquivalent.trans (EventuallyEq.isEquivalent ?_)
    (isEquivalent_mul_of_tendsto_one (fun n : ℕ => 2 * N n / (n : ℝ) ^ 2) h1)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h4 : (n : ℝ) ≠ 0 := by linarith
  rw [Nat.cast_choose_two]
  field_simp

/-- The probability that `Γ_{n,N}` contains `m` given edges, as a quotient of falling
factorials. -/
theorem edgeProb_eq_descFactorial {n N : ℕ} (h : N ≤ n.choose 2) (m : ℕ) :
    edgeProb n N m = (N.descFactorial m : ℝ) / (n.choose 2).descFactorial m := by
  by_cases hm : m ≤ N
  · rw [edgeProb_eq hm h, Real.cast_descFactorial_eq_exp hm,
      Real.cast_descFactorial_eq_exp (hm.trans h), Real.exp_sub, div_pow, mul_div_mul_comm]
  · rw [edgeProb, ite_eq_right hm, Nat.descFactorial_of_lt (not_le.1 hm), Nat.cast_zero, zero_div]

/-- `a^m (1 - m²/2a) ≤ a (a - 1) ⋯ (a - m + 1)`. -/
theorem le_descFactorial {a : ℕ} (ha : 0 < a) (m : ℕ) :
    (a : ℝ) ^ m * (1 - (m : ℝ) ^ 2 / (2 * a)) ≤ a.descFactorial m := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  induction m with
  | zero => simp
  | succ m ih =>
    rcases lt_or_ge m a with hm | hm
    · have hm' : (m : ℝ) ≤ a := by exact_mod_cast hm.le
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hm.le]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hm'))
      have h1 : ((a : ℝ) - m) * (a ^ m * (1 - (m : ℝ) ^ 2 / (2 * a))) =
          a ^ (m + 1) * ((1 - m / a) * (1 - (m : ℝ) ^ 2 / (2 * a))) := by
        field_simp
        ring
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 : (0 : ℝ) ≤ m / a * ((m : ℝ) ^ 2 / (2 * a)) := by positivity
      have h3 : ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * a) =
          m / a + (m : ℝ) ^ 2 / (2 * a) + 1 / (2 * a) := by
        push_cast; field_simp; ring
      have h4 : (0 : ℝ) ≤ 1 / (2 * a) := by positivity
      rw [h3]
      linarith
    · have h1 : (a : ℝ) ≤ m := by exact_mod_cast hm
      have h2 : 1 - ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * a) ≤ 0 := by
        rw [sub_nonpos, one_le_div (by positivity)]
        push_cast; nlinarith
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h2).trans (Nat.cast_nonneg _)

/-- `a (a - 1) ⋯ (a - m + 1) ≤ a (a - 1)^{m - 1}`. -/
theorem descFactorial_le_mul_pow {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    (a.descFactorial m : ℝ) ≤ a * ((a : ℝ) - 1) ^ (m - 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.succ_descFactorial_succ]
  push_cast
  rw [add_sub_cancel_right]
  gcongr
  exact_mod_cast Nat.descFactorial_le_pow a m

/-- The probability that `Γ_{n,N}` contains `m` given edges is asymptotically `(2N / n²)^m`, when
`N` tends to infinity. -/
theorem edgeProb_isEquivalent (hN : Admissible N) (hinf : Tendsto N atTop atTop) (m : ℕ) :
    (fun n => edgeProb n (N n) m) ~[atTop] fun n => (2 * N n / (n : ℝ) ^ 2) ^ m := by
  have h1 : Tendsto (fun n => Real.exp (logFalling (N n) m - logFalling (n.choose 2 : ℕ) m)) atTop
      (𝓝 1) := by
    have := (tendsto_logFalling hinf m).sub (tendsto_logFalling tendsto_choose_two m)
    rw [sub_zero] at this
    exact tendsto_exp_one this
  refine (EventuallyEq.isEquivalent ?_).trans ((isEquivalent_mul_of_tendsto_one
    (fun n => ((N n : ℝ) / n.choose 2) ^ m) h1).trans ((div_choose_two_isEquivalent N).pow m))
  filter_upwards [hN, hinf.eventually_ge_atTop m] with n h2 h3
  exact edgeProb_eq h3 h2

/-- The probability that given subgraphs with `v` points and `e` edges are isolated is
asymptotically `(2N / n²)^e e^{-2Nv/n}`, when `N` tends to infinity and `N = O(n)`. -/
theorem isoProb_isEquivalent (hinf : Tendsto N atTop atTop)
    (hO : (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)) (v e : ℕ) :
    (fun n => isoProb n (N n) v e) ~[atTop] fun n =>
      (2 * N n / (n : ℝ) ^ 2) ^ e * Real.exp (-(2 * N n / n * v)) := by
  obtain ⟨C, hC0, hC⟩ := hO.exists_pos
  have hC := hC.bound
  simp only [Real.norm_natCast] at hC
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdiv : ∀ a : ℝ, Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) := fun a =>
    tendsto_const_nhds.div_atTop hn
  -- the exponent, with its error
  have hex : ∀ᶠ n : ℕ in atTop, ∃ θ : ℝ, |θ| ≤
      (2 * e + 3 * C * v + 8 * e * C + 128 * C ^ 2 * v + 2 * e * v + 4 * C * v ^ 2) / n ∧
      isoProb n (N n) v e = (2 * N n / (n : ℝ) ^ 2) ^ e *
        Real.exp (-(2 * N n / n * v)) * Real.exp (logFalling (N n) e + θ) := by
    have h32 : ∀ᶠ n : ℕ in atTop, 32 * C ≤ (n : ℝ) := hn.eventually_ge_atTop _
    filter_upwards [hC, h32, hinf.eventually_ge_atTop e, eventually_ge_atTop (2 * v),
      eventually_gt_atTop 0] with n h1 h2 h3 h4 h5
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h5
    have hN0 : (0 : ℝ) ≤ N n := Nat.cast_nonneg _
    have hle : 32 * N n ≤ n ^ 2 := by
      have : 32 * (N n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      exact_mod_cast this
    obtain ⟨θ, hθ, h⟩ := isoProb_eq h4 h3 hle
    refine ⟨θ + (2 * (N n - e) * Real.log (1 - v / n) + 2 * N n / n * v), ?_, ?_⟩
    · have hv : (v : ℝ) / n ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn0 two_pos]
        have : ((2 * v : ℕ) : ℝ) ≤ n := by exact_mod_cast h4
        push_cast at this; linarith
      have hv0 : (0 : ℝ) ≤ (v : ℝ) / n := by positivity
      have hNe : (0 : ℝ) ≤ N n - e := by
        have : (e : ℝ) ≤ N n := by exact_mod_cast h3
        linarith
      -- the bounds of the logarithm
      have l1 : Real.log (1 - v / n) ≤ -(v / n) := by
        have := Real.log_le_sub_one_of_pos (x := 1 - (v : ℝ) / n) (by linarith)
        linarith
      have l2 : -(v / n) - 2 * ((v : ℝ) / n) ^ 2 ≤ Real.log (1 - v / n) := by
        have := Real.one_sub_inv_le_log_of_pos (x := 1 - (v : ℝ) / n) (by linarith)
        have h6 : -(v / n) - 2 * ((v : ℝ) / n) ^ 2 ≤ 1 - (1 - (v : ℝ) / n)⁻¹ := by
          have h7 : (0 : ℝ) < 1 - v / n := by linarith
          rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ h7]
          nlinarith [mul_nonneg hv0 hv0, mul_nonneg (mul_nonneg hv0 hv0) hv0]
        linarith
      have h8 : 2 * (N n - e : ℝ) * Real.log (1 - v / n) + 2 * N n / n * v ≤
          2 * e * v / n := by
        have := mul_le_mul_of_nonneg_left l1 (by linarith : (0 : ℝ) ≤ 2 * (N n - e))
        calc _ ≤ 2 * (N n - e : ℝ) * -(v / n) + 2 * N n / n * v := by linarith
          _ = 2 * e * v / n := by ring
      have h9 : -(4 * C * v ^ 2 / n) ≤
          2 * (N n - e : ℝ) * Real.log (1 - v / n) + 2 * N n / n * v := by
        have := mul_le_mul_of_nonneg_left l2 (by linarith : (0 : ℝ) ≤ 2 * (N n - e))
        have h10 : 2 * (N n - e : ℝ) * (-(v / n) - 2 * ((v : ℝ) / n) ^ 2) + 2 * N n / n * v =
            2 * e * v / n - 4 * (N n - e) * ((v : ℝ) / n) ^ 2 := by ring
        have h11 : 4 * (N n - e : ℝ) * ((v : ℝ) / n) ^ 2 ≤ 4 * C * v ^ 2 / n := by
          calc 4 * (N n - e : ℝ) * ((v : ℝ) / n) ^ 2 ≤ 4 * (C * n) * ((v : ℝ) / n) ^ 2 := by
                gcongr
                have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
                linarith
            _ = 4 * C * v ^ 2 / n := by field_simp
        have h12 : (0 : ℝ) ≤ 2 * e * v / n := by positivity
        linarith
      have h13 : 2 * (e : ℝ) / n + 3 * N n * v / (n : ℝ) ^ 2 + 8 * e * N n / (n : ℝ) ^ 2 +
          128 * (N n : ℝ) ^ 2 * v / (n : ℝ) ^ 3 ≤
          (2 * e + 3 * C * v + 8 * e * C + 128 * C ^ 2 * v) / n := by
        calc _ ≤ 2 * (e : ℝ) / n + 3 * (C * n) * v / (n : ℝ) ^ 2 +
              8 * e * (C * n) / (n : ℝ) ^ 2 + 128 * (C * n) ^ 2 * v / (n : ℝ) ^ 3 := by gcongr
          _ = _ := by field_simp
      have h14 : (0 : ℝ) ≤ 4 * C * v ^ 2 / n := by positivity
      have h15 : (0 : ℝ) ≤ 2 * e * v / n := by positivity
      have h16 := abs_le.1 (hθ.trans h13)
      have h17 : (2 * e + 3 * C * v + 8 * e * C + 128 * C ^ 2 * v + 2 * e * v + 4 * C * v ^ 2) / n
          = (2 * e + 3 * C * v + 8 * e * C + 128 * C ^ 2 * v) / n + 2 * e * v / n +
            4 * C * v ^ 2 / n := by ring
      rw [abs_le, h17]
      constructor <;> linarith [h16.1, h16.2]
    · rw [h, mul_assoc ((2 * (N n : ℝ) / (n : ℝ) ^ 2) ^ e), ← Real.exp_add]
      congr 2
      ring
  obtain ⟨θ, hθ⟩ := hex.choice
  have hθ0 : Tendsto θ atTop (𝓝 0) := squeeze_zero_norm' (hθ.mono fun n h => h.1) (hdiv _)
  have h1 : Tendsto (fun n => Real.exp (logFalling (N n) e + θ n)) atTop (𝓝 1) := by
    have := (tendsto_logFalling hinf e).add hθ0
    rw [add_zero] at this
    exact tendsto_exp_one this
  exact (EventuallyEq.isEquivalent (hθ.mono fun n h => h.2)).trans
    (isEquivalent_mul_of_tendsto_one _ h1)

/-! ### Numbers of edges of the order of magnitude `n` -/

/-- `N(n) ~ cn` edges are, from some point on, not more than the number of pairs. -/
theorem admissible_of_tendsto_div {c : ℝ} (h : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Admissible N := by
  have h1 : ∀ᶠ n : ℕ in atTop, 2 * (c + 1) + 1 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h.eventually_le_const (lt_add_one c), h1, eventually_gt_atTop 0] with n h2 h3 h4
  have hn : (0 : ℝ) < n := by exact_mod_cast h4
  rw [div_le_iff₀ hn] at h2
  have h5 : (N n : ℝ) ≤ n.choose 2 := by
    rw [Nat.cast_choose_two]; nlinarith
  exact_mod_cast h5

theorem isBigO_of_tendsto_div {c : ℝ} (h : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    (fun n => (N n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) :=
  isBigO_of_div_tendsto_nhds ((eventually_gt_atTop 0).mono fun n hn h0 => by
    have : n = 0 := by exact_mod_cast h0
    omega) c h

theorem tendsto_atTop_of_tendsto_div {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) : Tendsto N atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (N n : ℝ) / n * n) atTop atTop :=
    h.pos_mul_atTop hc tendsto_natCast_atTop_atTop
  refine tendsto_natCast_atTop_iff.1 (h1.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn : (n : ℝ) ≠ 0 := by positivity
  field_simp

theorem tendsto_two_mul_div {c : ℝ} (h : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (2 * N n / n : ℝ)) atTop (𝓝 (2 * c)) :=
  (h.const_mul 2).congr fun n => by ring

end Erdos1960
