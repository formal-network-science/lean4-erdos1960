module

public import Erdos1960.Model.CycleEdges
public import Erdos1960.Model.Evolution
public import Erdos1960.Model.Reached
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Cast

/-! # The components of a random graph with at most `n/2 + O(n^{2/3})` edges

The bounds are not in the paper. The argument is the exploration of a component, compared with a
branching process: the points of the component of a given point are found one after another. In the
random graph where each pair of points is an edge independently with the probability `p`, the number
of new points found at each step has a binomial distribution, which bounds the size of the
components and the length of the cycles; the bounds pass to `Γ_{n,N}` because the properties are
monotone. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Finset

/-! ### The bounds for independent edges -/

private theorem exp_neg_le {θ : ℝ} (h : 0 ≤ θ) : Real.exp (-θ) ≤ 1 - θ + θ ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg h
  have h2 : 0 < 1 + θ + θ ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ h2 h1).trans ?_
  rw [inv_le_iff_one_le_mul₀ h2]
  nlinarith [pow_nonneg h 4]

private theorem le_exp_neg {θ : ℝ} (h : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    1 - θ + θ ^ 2 / 2 - θ ^ 2 / 9 ≤ Real.exp (-θ) := by
  have h2 := Real.exp_bound (x := -θ) (by rw [abs_neg, abs_of_nonneg h]; linarith) (n := 3)
    (by norm_num)
  rw [abs_neg, abs_of_nonneg h] at h2
  have h3 := (abs_le.1 h2).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h3
  nlinarith [mul_nonneg (sq_nonneg θ) (sub_nonneg.2 h1)]

private theorem one_half_le_one_sub_exp_neg {y : ℝ} (hy : 1 ≤ y) : 1 / 2 ≤ 1 - Real.exp (-y) := by
  have h1 : Real.exp (-y) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ)
    norm_num at this ⊢
    linarith
  linarith

/-- The condition of the exponential lower bound, when `n p ≤ 1 + λ` with `λ` small against `θ`. -/
private theorem exp_le_pow {p l θ : ℝ} {n : ℕ} (hp : 0 ≤ p) (hn : 48 ≤ n) (hl : 0 ≤ l)
    (hpn : p * n ≤ 1 + l) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hlθ : l ≤ θ / 8) :
    ∀ u ≤ n, Real.exp (θ ^ 2 / 8 - θ) ≤ (1 - p + p * Real.exp (-θ)) ^ u := by
  intro u hu
  have hn' : (48 : ℝ) ≤ n := by exact_mod_cast hn
  set q := 1 - Real.exp (-θ) with hq
  have hq0 : 0 ≤ q := by rw [hq, sub_nonneg, Real.exp_le_one_iff]; linarith
  have hq1 : q ≤ θ - θ ^ 2 / 2 + θ ^ 2 / 9 := by have := le_exp_neg hθ hθ1; linarith
  have hqθ : q ≤ θ := by nlinarith [sq_nonneg θ]
  have hp1 : p ≤ 1 / 16 := by
    by_contra h
    push Not at h
    have : 1 / 16 * 48 ≤ p * n := mul_le_mul h.le hn' (by norm_num) hp
    linarith
  set y := p * q with hy
  have hy0 : 0 ≤ y := mul_nonneg hp hq0
  have hy1 : y ≤ 1 / 32 := by
    calc y ≤ 1 / 16 * (1 / 2) := mul_le_mul hp1 (hqθ.trans hθ1) hq0 (by norm_num)
      _ = 1 / 32 := by norm_num
  have h1y : 0 < 1 - y := by linarith
  have e : 1 - p + p * Real.exp (-θ) = 1 - y := by rw [hy, hq]; ring
  rw [e]
  have hlog : -y - 2 * y ^ 2 ≤ Real.log (1 - y) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1y)
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ h1y]
    nlinarith [mul_nonneg (sq_nonneg y) (by linarith : (0 : ℝ) ≤ 1 - 2 * y)]
  have hny : n * y ≤ (1 + l) * q := by
    calc (n : ℝ) * y = p * n * q := by rw [hy]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpn hq0
  have hyθ : y ≤ θ / 24 := by
    have : 48 * y ≤ n * y := mul_le_mul_of_nonneg_right hn' hy0
    nlinarith
  have hny2 : n * (2 * y ^ 2) ≤ θ ^ 2 / 10 := by
    calc (n : ℝ) * (2 * y ^ 2) = 2 * (n * y) * y := by ring
      _ ≤ 2 * ((1 + l) * q) * (θ / 24) := by gcongr
      _ ≤ 2 * ((1 + 1 / 16) * θ) * (θ / 24) := by gcongr; linarith
      _ ≤ θ ^ 2 / 10 := by nlinarith [sq_nonneg θ]
  calc Real.exp (θ ^ 2 / 8 - θ) ≤ Real.exp (n * Real.log (1 - y)) := by
        refine Real.exp_le_exp.2 (le_trans ?_ (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)))
        have h3 : (1 + l) * q ≤ (1 + l) * (θ - θ ^ 2 / 2 + θ ^ 2 / 9) := by gcongr
        have h4 : l * θ ≤ θ ^ 2 / 8 := by nlinarith
        have h5 : 0 ≤ l * θ ^ 2 := by positivity
        nlinarith
    _ = (1 - y) ^ n := by rw [Real.exp_natCast_mul, Real.exp_log h1y]
    _ ≤ (1 - y) ^ u := pow_le_pow_of_le_one h1y.le (by linarith) hu

section window

variable {p l : ℝ} {n : ℕ}

private theorem le_one_of_mul_le (hn : 48 ≤ n) (hl1 : l ≤ 1 / 16)
    (hpn : p * n ≤ 1 + l) : p ≤ 1 := by
  by_contra h
  push Not at h
  have hn' : (48 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- With independent edges of probability `p ≤ (1 + λ) / n`, at least `x` points are found from one
point with a probability of at most `6 / √x`, as long as `λ √x ≤ 1/3`. -/
theorem exploreMean_tail_le (hp : 0 ≤ p) (hn : 48 ≤ n) (hl : 0 ≤ l) (hl1 : l ≤ 1 / 16)
    (hpn : p * n ≤ 1 + l) {x : ℝ} (hx : 1 ≤ x) (hlx : l * √x ≤ 1 / 3) :
    exploreMean p n 1 (fun t => if x ≤ t then 1 else 0) ≤ 6 / √x := by
  have hp1 : p ≤ 1 := le_one_of_mul_le hn hl1 hpn
  have hx0 : 0 < x := by linarith
  have hsx : 0 < √x := Real.sqrt_pos.2 hx0
  have hsq : √x ^ 2 = x := Real.sq_sqrt hx0.le
  by_cases h32 : x < 32
  · refine (exploreMean_mono hp hp1 _ _ (g := fun _ => 1) fun t => by split_ifs <;> norm_num).trans
      ?_
    rw [exploreMean_const, one_le_div hsx]
    nlinarith
  push Not at h32
  set z := √x with hz
  have h8 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have h8' : 0 < √8 := Real.sqrt_pos.2 (by norm_num)
  have h83 : √8 ≤ 3 := by nlinarith
  have h82 : 8 / 3 ≤ √8 := by nlinarith
  set θ := √8 / z with hθ
  have hθ0 : 0 < θ := by positivity
  have hθs : θ ^ 2 / 8 = 1 / x := by rw [hθ, div_pow, h8, hsq]; field_simp
  have hθ1 : θ ≤ 1 / 2 := by
    rw [hθ, div_le_iff₀ hsx]
    nlinarith
  have hlθ : l ≤ θ / 8 := by
    rw [hθ, div_div, le_div_iff₀ (by positivity)]
    nlinarith
  have key := exp_le_exploreMean hp hp1 (exp_le_pow hp hn hl hpn hθ0.le hθ1 hlθ) (m := n) (a := 1)
    (by omega) (by omega) zero_le_one
  have h1 : exploreMean p n 1 (fun t => 1 / 2 * (if x ≤ t then 1 else 0) +
      1 * Real.exp (-(θ ^ 2 / 8 * t))) ≤ 1 := by
    refine (exploreMean_mono hp hp1 _ _ (g := fun _ => 1) fun t => ?_).trans
      (exploreMean_const _ _ _ _).le
    rw [hθs]
    split_ifs with h
    · have := one_half_le_one_sub_exp_neg (y := 1 / x * t) (by
        rw [one_div, inv_mul_eq_div]; exact (one_le_div hx0).2 h)
      linarith
    · have : Real.exp (-(1 / x * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : (0 : ℝ) ≤ 1 / x * t := by positivity
        linarith)
      linarith
  rw [exploreMean_add, exploreMean_const_mul] at h1
  have h2 := Real.add_one_le_exp (-(θ * (1 : ℕ)))
  rw [one_mul] at key
  push_cast at h2 key
  have h3 : exploreMean p n 1 (fun t => if x ≤ t then 1 else 0) ≤ 2 * θ := by linarith
  refine h3.trans ?_
  rw [hθ, mul_div_assoc', div_le_div_iff_of_pos_right hsx]
  linarith

/-- With independent edges of probability `p = (1 + λ) / n`, the mean number of the points that are
found from one point is at most `256 λ² n + 1 / (2 λ)`, if `λ` is not small against `n^{-1/3}`. -/
theorem exploreMean_id_le_critical (hn : 48 ≤ n) (hl : 0 < l) (hl1 : l ≤ 1 / 16)
    (hpn : p * n = 1 + l) (hln : 1 ≤ 64 * l ^ 3 * n) :
    exploreMean p n 1 (fun t => t) ≤ 256 * l ^ 2 * n + 1 / (2 * l) := by
  have hn' : (48 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp : 0 < p := by
    by_contra h
    push Not at h
    nlinarith
  have hp1 : p ≤ 1 := le_one_of_mul_le hn hl1 hpn.le
  set E := exploreMean p n 1 (fun t => t) with hE
  have hE0 : 0 ≤ E := by
    have := exploreMean_mono hp.le hp1 n 1 (f := fun _ => 0) (g := fun t => (t : ℝ))
      fun t => Nat.cast_nonneg t
    rwa [exploreMean_const] at this
  have key := exp_le_exploreMean hp.le hp1 (exp_le_pow (θ := 8 * l) hp.le hn hl.le hpn.le
    (by positivity) (by linarith) (by linarith)) (m := n) (a := 1) (by omega) (by omega)
    zero_le_one
  have hquad := exploreMean_sq_le hp.le hp1 (m := n) (a := 1) (by omega) 0
  rw [hpn] at hquad
  set F := exploreMean p n 1 fun t => 1 * Real.exp (-((8 * l) ^ 2 / 8 * t)) with hF
  set Q := exploreMean p n 1 fun t => p * (t * (t - 1)) / 2 - (1 + l - 1) * t + 0 with hQ
  set y := 8 * l * n with hy
  have hy0 : 0 < y := by positivity
  have hs : (8 * l) ^ 2 / 8 = 8 * l ^ 2 := by ring
  have hys : 1 ≤ y * (8 * l ^ 2) := by rw [hy]; linarith
  have hpt : ∀ t : ℕ, (t : ℝ) + 2 * y * (1 * Real.exp (-((8 * l) ^ 2 / 8 * t))) ≤
      (2 * y + 2 / (p * y) * (p * (t * (t - 1)) / 2 - (1 + l - 1) * t + 0)) +
        (2 * l / (p * y) + 1 / y) * t := by
    intro t
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have e : 2 / (p * y) * (p * (t * (t - 1)) / 2 - (1 + l - 1) * t + 0) +
        (2 * l / (p * y) + 1 / y) * t = t ^ 2 / y := by
      field_simp; ring
    rw [add_assoc, e, hs]
    rcases le_or_gt (8 * l ^ 2 * t) 1 with h | h
    · have h1 := exp_neg_le (θ := 8 * l ^ 2 * t) (by positivity)
      have h2 : Real.exp (-(8 * l ^ 2 * t)) ≤ 1 - 8 * l ^ 2 * t / 2 := by
        have h0 : 0 ≤ 8 * l ^ 2 * t := by positivity
        nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]
      have h3 : 2 * y * (1 * Real.exp (-(8 * l ^ 2 * t))) ≤ 2 * y * (1 - 8 * l ^ 2 * t / 2) := by
        rw [one_mul]; gcongr
      have h4 : (t : ℝ) ≤ y * (8 * l ^ 2) * t := le_mul_of_one_le_left ht hys
      have h5 : 0 ≤ (t : ℝ) ^ 2 / y := by positivity
      nlinarith
    · have h1 := one_half_le_one_sub_exp_neg h.le
      have h2 : 2 * y * (1 * Real.exp (-(8 * l ^ 2 * t))) ≤ 2 * y * (1 / 2) := by
        rw [one_mul]; gcongr; linarith
      rcases le_or_gt (t : ℝ) y with h3 | h3
      · have h5 : 0 ≤ (t : ℝ) ^ 2 / y := by positivity
        linarith
      · have h5 : (t : ℝ) ≤ t ^ 2 / y := by rw [le_div_iff₀ hy0]; nlinarith
        linarith
  have h1 := exploreMean_mono hp.le hp1 n 1 hpt
  have e1 : exploreMean p n 1 (fun t => (t : ℝ) + 2 * y * (1 * Real.exp (-((8 * l) ^ 2 / 8 * t)))) =
      E + 2 * y * F :=
    (exploreMean_add p n 1 (fun t => (t : ℝ)) fun t =>
      2 * y * (1 * Real.exp (-((8 * l) ^ 2 / 8 * t)))).trans
        (congrArg (E + ·) (exploreMean_const_mul p n 1 (2 * y) _))
  have e2 : exploreMean p n 1 (fun t =>
      (2 * y + 2 / (p * y) * (p * (t * (t - 1)) / 2 - (1 + l - 1) * t + 0)) +
        (2 * l / (p * y) + 1 / y) * t) =
      2 * y + 2 / (p * y) * Q + (2 * l / (p * y) + 1 / y) * E := by
    refine (exploreMean_add p n 1 (fun t =>
      2 * y + 2 / (p * y) * (p * (t * (t - 1)) / 2 - (1 + l - 1) * t + 0)) fun t =>
        (2 * l / (p * y) + 1 / y) * t).trans (congrArg₂ (· + ·) ?_ ?_)
    · refine (exploreMean_add p n 1 (fun _ => 2 * y) fun t =>
        2 / (p * y) * (p * (t * (t - 1)) / 2 - (1 + l - 1) * t + 0)).trans
          (congrArg₂ (· + ·) (exploreMean_const _ _ _ _) (exploreMean_const_mul _ _ _ _ _))
    · exact exploreMean_const_mul p n 1 _ fun t => (t : ℝ)
  rw [e1, e2] at h1
  have h2 : 1 - 8 * l ≤ F := by
    have := Real.add_one_le_exp (-(8 * l * (1 : ℕ)))
    push_cast at this key
    linarith
  have hpy : p * y = 8 * l * (1 + l) := by rw [hy, ← hpn]; ring
  have hc1 : 2 / (p * y) ≤ 1 / (4 * l) := by
    rw [hpy, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hc2 : 2 * l / (p * y) + 1 / y ≤ 1 / 2 := by
    have h3 : 2 * l / (p * y) ≤ 1 / 4 := by
      rw [hpy, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : 1 / y ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hy0 (by norm_num)]
      have : 8 * l ^ 2 ≤ 1 / 32 := by nlinarith
      nlinarith
    linarith
  have h5 : 2 / (p * y) * Q ≤ 1 / (4 * l) := by
    have hQ1 : Q ≤ 1 := by push_cast at hquad; linarith
    calc 2 / (p * y) * Q ≤ 2 / (p * y) * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact hc1
  have h6 : (2 * l / (p * y) + 1 / y) * E ≤ 1 / 2 * E := by gcongr
  have h7 : 2 * y * (1 - 8 * l) ≤ 2 * y * F := by gcongr
  have h8 : E ≤ 2 * (2 * y * (8 * l) + 1 / (4 * l)) := by linarith
  refine h8.trans (le_of_eq ?_)
  rw [hy]
  field_simp
  ring

end window

/-! ### The passage to `Γ_{n,N}` -/

/-- The mean value of the sum over the points of an increasing function of the sizes of their
components is at most `2 n` times the mean value of the function for the exploration from one point
in the random graph with independent edges, if this graph has a few more edges than `N`. -/
theorem mean_sum_component_le {n N : ℕ} (hn : 0 < n) {p d : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hd : 0 < d) (h : 2 * (n.choose 2 * p) ≤ d ^ 2) (hN : N + d ≤ n.choose 2 * p) {g : ℕ → ℝ}
    (h0 : ∀ t, 0 ≤ g t) (hg : Monotone g) :
    mean n N (fun G => ∑ v, g (G.connectedComponentMk v).supp.ncard) ≤
      2 * (n * exploreMean p n 1 g) := by
  rw [mean_eq_subsetMean]
  refine (subsetMean_le_two_mul_binMean (p := p) hp hp1 hd (by rwa [card_pairs])
    (by rwa [card_pairs]) (fun S _ => sum_nonneg fun v _ => h0 _) fun S T hST _ => ?_).trans ?_
  · refine sum_le_sum fun v _ => hg ?_
    rw [ncard_supp_eq_card_reached, ncard_supp_eq_card_reached]
    exact card_le_card (reached_mono hST)
  · rw [binMean_sum]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) zero_le_two
    rw [sum_congr rfl fun v _ => ?_, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [ncard_supp_eq_card_reached]
    have := binMean_card_reached (V := Fin n) p n (D := pairs n) (A := {v}) (U := univ.erase v)
      (by simp) (by simp; omega) (fun y _ u _ hyu => mem_pairs.2 (by simpa using hyu)) g
    rw [this, card_singleton]

/-- The probability of the independent edges for the window `N ≤ n/2 + a n^{2/3}`:
`p = (1 + c n^{-1/3}) / n` with `c = 2 |a| + 4`. -/
private theorem exists_window (a : ℝ) : ∃ c : ℝ, 4 ≤ c ∧ ∃ n₀ : ℕ, ∀ n N : ℕ, n₀ ≤ n →
    (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) → ∃ p l d r : ℝ, r = (n : ℝ) ^ (1 / 3 : ℝ) ∧
      0 < r ∧ r ^ 3 = n ∧ l = c / r ∧ 0 ≤ p ∧ p ≤ 1 ∧ p * n = 1 + l ∧ 0 < l ∧ l ≤ 1 / 16 ∧
      48 ≤ n ∧ 0 < d ∧ 2 * (n.choose 2 * p) ≤ d ^ 2 ∧ N + d ≤ n.choose 2 * p := by
  refine ⟨2 * |a| + 4, by linarith [abs_nonneg a], ⌈(16 * (2 * |a| + 4)) ^ 3⌉₊, fun n N hn hN => ?_⟩
  set c := 2 * |a| + 4 with hc
  have hc4 : 4 ≤ c := by rw [hc]; linarith [abs_nonneg a]
  have hn1 : (16 * c) ^ 3 ≤ (n : ℝ) := Nat.ceil_le.1 hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  set r := (n : ℝ) ^ (1 / 3 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0 _
  have hr3 : r ^ 3 = n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hr2 : (n : ℝ) ^ (2 / 3 : ℝ) = r ^ 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hrc : 16 * c ≤ r := by
    rw [← hr3] at hn1
    exact le_of_pow_le_pow_left₀ (by norm_num) hr0.le hn1
  have hr64 : 64 ≤ r := by linarith
  have hn48 : (48 : ℝ) ≤ n := by
    rw [← hr3]
    calc (48 : ℝ) ≤ 64 ^ 3 := by norm_num
      _ ≤ r ^ 3 := by gcongr
  have hl1 : c / r ≤ 1 / 16 := by rw [div_le_iff₀ hr0]; linarith
  have hl0 : 0 < c / r := by positivity
  have hpn : (1 + c / r) / n * n = 1 + c / r := by field_simp
  have hM : ((n.choose 2 : ℕ) : ℝ) * ((1 + c / r) / n) = (n - 1) / 2 * (1 + c / r) := by
    rw [Nat.cast_choose_two ℝ]; field_simp
  refine ⟨(1 + c / r) / n, c / r, r ^ 2, r, rfl, hr0, hr3, rfl, by positivity, ?_, hpn, hl0, hl1,
    by exact_mod_cast hn48, by positivity, ?_, ?_⟩
  · rw [div_le_one hn0]; linarith
  · rw [hM]
    have h1 : (n - 1 : ℝ) / 2 * (1 + c / r) ≤ n := by nlinarith
    have h2 : 2 * (n : ℝ) ≤ (r ^ 2) ^ 2 := by
      rw [← hr3]; nlinarith [pow_pos hr0 3]
    linarith
  · rw [hM]
    rw [hr2] at hN
    have h1 : (n : ℝ) * (c / r) = c * r ^ 2 := by rw [← hr3]; field_simp
    have h2 : a * r ^ 2 ≤ |a| * r ^ 2 := by gcongr; exact le_abs_self a
    have h3 : (1 : ℝ) ≤ r ^ 2 := by nlinarith
    have h4 : c * r ^ 2 = 2 * (|a| * r ^ 2) + 4 * r ^ 2 := by rw [hc]; ring
    nlinarith

open Classical in
private theorem ncard_eq_sum {n : ℕ} (x : ℝ) (G : SimpleGraph (Fin n)) :
    ({v : Fin n | x ≤ (G.connectedComponentMk v).supp.ncard}.ncard : ℝ) =
      ∑ v, if x ≤ ((G.connectedComponentMk v).supp.ncard : ℝ) then (1 : ℝ) else 0 := by
  rw [sum_boole, Set.ncard_eq_toFinset_card']
  congr 2
  ext v
  simp

/-- For `N ≤ n/2 + O(n^{2/3})` the mean number of points in components of size at least `x` is
`O(n / √x + n^{2/3})`. -/
theorem mean_points_large_le (a : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) → ∀ x : ℝ, 1 ≤ x →
      mean n N (fun G => ({v : Fin n | x ≤ (G.connectedComponentMk v).supp.ncard}.ncard : ℝ)) ≤
        C * (n / √x + (n : ℝ) ^ (2 / 3 : ℝ)) := by
  classical
  obtain ⟨c, hc, n₀, h⟩ := exists_window a
  have hc0 : 0 < c := by linarith
  refine ⟨max n₀ (36 * c), lt_max_of_lt_right (by positivity), fun n N hn hNM hN x hx => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have hR0 : 0 ≤ (n : ℝ) / √x := by positivity
  have hR1 : 1 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hcard : mean n N (fun G => ({v : Fin n | x ≤ (G.connectedComponentMk v).supp.ncard}.ncard :
      ℝ)) ≤ n := by
    refine (mean_mono (Y := fun _ => (n : ℝ)) fun G _ => ?_).trans (mean_const hNM _).le
    have := Set.ncard_le_ncard (Set.subset_univ
      {v : Fin n | x ≤ (G.connectedComponentMk v).supp.ncard})
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    exact_mod_cast this
  rcases lt_or_ge n n₀ with hlt | hge
  · refine hcard.trans ?_
    have h1 : (n : ℝ) ≤ n₀ := by exact_mod_cast hlt.le
    calc (n : ℝ) ≤ max (n₀ : ℝ) (36 * c) * 1 := by rw [mul_one]; exact h1.trans (le_max_left _ _)
      _ ≤ _ := by gcongr; linarith
  obtain ⟨p, l, d, r, hr, hr0, hr3, hl, hp, hp1, hpn, hl0, hl1, h48, hd, hd2, hNd⟩ := h n N hge hN
  have hr2 : (n : ℝ) ^ (2 / 3 : ℝ) = r ^ 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have h1 : mean n N (fun G => ({v : Fin n | x ≤ (G.connectedComponentMk v).supp.ncard}.ncard :
      ℝ)) ≤ 2 * (n * exploreMean p n 1 fun t => if x ≤ (t : ℝ) then 1 else 0) := by
    simp only [ncard_eq_sum]
    refine mean_sum_component_le hn hp hp1 hd hd2 hNd (g := fun t => if x ≤ (t : ℝ) then 1 else 0)
      (fun t => by split_ifs <;> norm_num) fun s t hst => ?_
    have hst : (s : ℝ) ≤ t := by exact_mod_cast hst
    by_cases h1 : x ≤ (s : ℝ)
    · simp [h1, h1.trans hst]
    · simp only [h1, ite_false]; split_ifs <;> norm_num
  have h2 : exploreMean p n 1 (fun t => if x ≤ (t : ℝ) then 1 else 0) ≤ 6 / √x + 18 * l := by
    by_cases hlx : l * √x ≤ 1 / 3
    · have := exploreMean_tail_le hp h48 hl0.le hl1 hpn.le hx hlx
      linarith
    · push Not at hlx
      have hy : (1 : ℝ) ≤ (1 / (3 * l)) ^ 2 := by
        refine one_le_pow₀ ?_
        rw [one_le_div (by positivity)]; linarith
      have hsy : √((1 / (3 * l)) ^ 2) = 1 / (3 * l) := Real.sqrt_sq (by positivity)
      have hxy : (1 / (3 * l)) ^ 2 ≤ x := by
        rw [← Real.sq_sqrt hx0.le]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h3 := exploreMean_tail_le hp h48 hl0.le hl1 hpn.le hy (by
        rw [hsy]; field_simp; norm_num)
      rw [hsy] at h3
      have h4 : exploreMean p n 1 (fun t => if x ≤ (t : ℝ) then 1 else 0) ≤
          exploreMean p n 1 fun t => if (1 / (3 * l)) ^ 2 ≤ (t : ℝ) then 1 else 0 := by
        refine exploreMean_mono hp hp1 _ _ fun t => ?_
        by_cases h : x ≤ (t : ℝ)
        · rw [ite_eq_left h, ite_eq_left (hxy.trans h)]
        · simp only [h, ite_false]; split_ifs <;> norm_num
      have h5 : 6 / (1 / (3 * l)) = 18 * l := by field_simp; norm_num
      have h6 : 0 ≤ 6 / √x := by positivity
      linarith
  have h3 : (n : ℝ) * l = c * r ^ 2 := by rw [hl, ← hr3]; field_simp
  calc mean n N (fun G => ({v : Fin n | x ≤ (G.connectedComponentMk v).supp.ncard}.ncard : ℝ))
      ≤ 2 * (n * (6 / √x + 18 * l)) := h1.trans (by gcongr)
    _ = 12 * (n / √x) + 36 * (n * l) := by ring
    _ = 12 * (n / √x) + 36 * c * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [h3, hr2]; ring
    _ ≤ 36 * c * (n / √x) + 36 * c * (n : ℝ) ^ (2 / 3 : ℝ) := by gcongr; linarith
    _ = 36 * c * (n / √x + (n : ℝ) ^ (2 / 3 : ℝ)) := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- For `N ≤ n/2 + O(n^{2/3})` the mean value of the sum of the squares of the sizes of the
components, `∑_v |C(v)|`, is `O(n^{4/3})`. -/
theorem mean_sum_componentSize_le (a : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 →
    (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) →
      mean n N (fun G => ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ)) ≤
        C * (n : ℝ) ^ (4 / 3 : ℝ) := by
  obtain ⟨c, hc, n₀, h⟩ := exists_window a
  have hc0 : 0 < c := by linarith
  refine ⟨max n₀ (2 * (256 * c ^ 2 + 1)), lt_max_of_lt_right (by positivity),
    fun n N hn hNM hN => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases lt_or_ge n n₀ with hlt | hge
  · have h1 : (n : ℝ) ≤ n₀ := by exact_mod_cast hlt.le
    have h2 : mean n N (fun G => ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ)) ≤ n * n := by
      refine (mean_mono (Y := fun _ => (n * n : ℝ)) fun G _ => ?_).trans (mean_const hNM _).le
      refine (sum_le_card_nsmul univ _ (n : ℝ) fun v _ => ?_).trans (by simp)
      have := Set.ncard_le_ncard (Set.subset_univ (G.connectedComponentMk v).supp)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
      exact_mod_cast this
    have h3 : (n : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    calc _ ≤ (n : ℝ) * n := h2
      _ ≤ max (n₀ : ℝ) (2 * (256 * c ^ 2 + 1)) * (n : ℝ) ^ (4 / 3 : ℝ) := by
        gcongr
        exact h1.trans (le_max_left _ _)
  obtain ⟨p, l, d, r, hr, hr0, hr3, hl, hp, hp1, hpn, hl0, hl1, h48, hd, hd2, hNd⟩ := h n N hge hN
  have hr4 : (n : ℝ) ^ (4 / 3 : ℝ) = r ^ 4 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have h1 := mean_sum_component_le hn hp hp1 hd hd2 hNd (g := fun t => (t : ℝ))
    (fun t => Nat.cast_nonneg t) Nat.mono_cast
  have hln : 64 * l ^ 3 * n = 64 * c ^ 3 := by rw [hl, ← hr3]; field_simp
  have h2 := exploreMean_id_le_critical h48 hl0 hl1 hpn (by
    rw [hln]; nlinarith [one_le_pow₀ (by linarith : 1 ≤ c) (n := 3)])
  have h3 : 256 * l ^ 2 * n + 1 / (2 * l) = (256 * c ^ 2 + 1 / (2 * c)) * r := by
    rw [hl, ← hr3]; field_simp
  have h4 : 1 / (2 * c) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc _ ≤ 2 * (n * exploreMean p n 1 fun t => (t : ℝ)) := h1
    _ ≤ 2 * (n * ((256 * c ^ 2 + 1) * r)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2.trans ?_) hn0.le)
          zero_le_two
        rw [h3]; gcongr
    _ = 2 * (256 * c ^ 2 + 1) * (n : ℝ) ^ (4 / 3 : ℝ) := by rw [hr4, ← hr3]; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- For `N / n` below a number less than `1/2` the mean value of `∑_v |C(v)|` is `O(n)`. -/
theorem mean_sum_componentSize_le_subcritical {b : ℝ} (hb : b < 1 / 2) : ∃ C : ℝ, 0 < C ∧
    ∀ n N : ℕ, 0 < n → N ≤ n.choose 2 → (N : ℝ) ≤ b * n →
      mean n N (fun G => ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ)) ≤ C * n := by
  set b' := max b 0 with hb'
  have hb0 : 0 ≤ b' := le_max_right _ _
  have hb1 : b' < 1 / 2 := max_lt hb (by norm_num)
  set δ := (1 - 2 * b') / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 / 2 := by rw [hδ]; linarith
  set n₀ := ⌈16 / δ ^ 2⌉₊ with hn₀
  refine ⟨max n₀ (2 / δ), lt_max_of_lt_right (by positivity), fun n N hn hNM hN => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_or_ge n n₀ with hlt | hge
  · have h1 : (n : ℝ) ≤ n₀ := by exact_mod_cast hlt.le
    have h2 : mean n N (fun G => ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ)) ≤ n * n := by
      refine (mean_mono (Y := fun _ => (n * n : ℝ)) fun G _ => ?_).trans (mean_const hNM _).le
      refine (sum_le_card_nsmul univ _ (n : ℝ) fun v _ => ?_).trans (by simp)
      have := Set.ncard_le_ncard (Set.subset_univ (G.connectedComponentMk v).supp)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
      exact_mod_cast this
    refine h2.trans ?_
    gcongr
    exact h1.trans (le_max_left _ _)
  have h16 : 16 / δ ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hge)
  have h16' : 16 ≤ n * δ ^ 2 := by rwa [div_le_iff₀ (by positivity)] at h16
  have hnδ : 32 ≤ n * δ := by nlinarith
  have hM : ((n.choose 2 : ℕ) : ℝ) * ((1 - δ) / n) = (n - 1) / 2 * (1 - δ) := by
    rw [Nat.cast_choose_two ℝ]; field_simp
  have hp0 : 0 ≤ (1 - δ) / n := div_nonneg (by linarith) hn0.le
  have hp1 : (1 - δ) / n ≤ 1 := by
    rw [div_le_one hn0]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1 := mean_sum_component_le (N := N) hn hp0 hp1 (d := n * δ / 4) (by positivity) (by
      rw [hM]; nlinarith) (by
      rw [hM]
      have h3 : (N : ℝ) ≤ b' * n := hN.trans (by gcongr; exact le_max_left _ _)
      have h4 : b' = (1 - 2 * δ) / 2 := by rw [hδ]; ring
      rw [h4] at h3
      nlinarith) (g := fun t => (t : ℝ)) (fun t => Nat.cast_nonneg t) Nat.mono_cast
  have h2 := exploreMean_id_le hp0 hp1 hδ0 (n := n) (by rw [div_mul_cancel₀ _ hn0.ne']) (m := n)
    (a := 1) hn le_rfl 0
  simp only [add_zero, Nat.cast_one] at h2
  calc _ ≤ 2 * (n * exploreMean ((1 - δ) / n) n 1 fun t => (t : ℝ)) := h1
    _ ≤ 2 * (n * (1 / δ)) := by gcongr
    _ = 2 / δ * n := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- For `N ≤ n/2 + O(n^{2/3})` no component is larger than `ω_n n^{2/3}`, with probability tending
to `1`, if `ω_n` tends arbitrarily slowly to infinity. -/
theorem tendsto_prob_component_large {a : ℝ} {N : ℕ → ℕ} (hN : Admissible N)
    (h : ∀ᶠ n in atTop, (N n : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ)) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => ∃ C : G.ConnectedComponent,
      ω n * (n : ℝ) ^ (2 / 3 : ℝ) < C.supp.ncard) atTop (𝓝 0) := by
  obtain ⟨C, hC, hmean⟩ := mean_sum_componentSize_le a
  have hlim : Tendsto (fun n => C / ω n ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hω)
  refine squeeze_zero' (Eventually.of_forall fun n => prob_nonneg _) ?_ hlim
  filter_upwards [hN, h, hω.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hNM hNa hω0 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < (ω n * (n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by positivity
  have h43 : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  calc prob n (N n) (fun G => ∃ C : G.ConnectedComponent,
        ω n * (n : ℝ) ^ (2 / 3 : ℝ) < C.supp.ncard)
      ≤ prob n (N n) fun G => (ω n * (n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 ≤
          ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ) := by
        refine prob_mono fun G _ hG => ?_
        classical
        obtain ⟨D, hD⟩ := hG
        have h1 : ∑ v ∈ univ.filter (fun v => G.connectedComponentMk v = D),
            ((G.connectedComponentMk v).supp.ncard : ℝ) = (D.supp.ncard : ℝ) ^ 2 := by
          rw [sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2], sum_const, nsmul_eq_mul, sq]
          congr 2
          rw [Set.ncard_eq_toFinset_card']
          congr 1
          ext v
          simp
        calc (ω n * (n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 ≤ (D.supp.ncard : ℝ) ^ 2 := by gcongr
          _ ≤ _ := by
            rw [← h1]
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    _ ≤ mean n (N n) (fun G => ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ)) /
          (ω n * (n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 :=
        prob_le_mean_div (fun G _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) hpos
    _ ≤ C * (n : ℝ) ^ (4 / 3 : ℝ) / (ω n * (n : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by
        gcongr
        exact hmean n (N n) hn hNM hNa
    _ = C / ω n ^ 2 := by
        rw [mul_pow, h43]
        field_simp

/-! ### Long cycles in small components -/

/-- The probability that at most `L` points are found from `k` active points is at most
`e^{-k²/8L}`, when an active point has at least `1 - η` new neighbours in the mean as long as `L`
points are not yet found, with `η L ≤ k/8`. -/
theorem exploreMean_small_le {p η : ℝ} {n k L : ℕ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η)
    (hk : 0 < k) (hkL : k ≤ L) (hLn : L ≤ n) (h : 1 - η ≤ p * (n - L)) (hηL : η * L ≤ k / 8) :
    exploreMean p n k (fun t => if t ≤ L then 1 else 0) ≤
      Real.exp (-((k : ℝ) ^ 2 / (8 * L))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkL' : (k : ℝ) ≤ L := by exact_mod_cast hkL
  have hL0 : (0 : ℝ) < L := by linarith
  set θ : ℝ := k / (2 * L) with hθ
  have hθ0 : 0 < θ := by positivity
  have h4 := exploreMean_le_exp (θ := θ) (s := θ ^ 2 / 2 + η * θ) hp hp1 (by positivity)
    (r := n - L) (fun u hu => ?_) (m := n) (a := k) (l := L) (by omega) (by omega)
  · refine h4.trans (Real.exp_le_exp.2 ?_)
    have h7 : θ ^ 2 / 2 * L = k ^ 2 / (8 * L) := by rw [hθ]; field_simp; norm_num
    have h8 : θ * k = 4 * (k ^ 2 / (8 * L)) := by rw [hθ]; field_simp; norm_num
    have h9 : η * θ * L ≤ θ * k / 8 := by nlinarith
    have h10 : 0 ≤ (k : ℝ) ^ 2 / (8 * L) := by positivity
    linarith
  · have hu' : (n : ℝ) - L ≤ u := by
      have : n ≤ u + L := by omega
      have : (n : ℝ) ≤ u + L := by exact_mod_cast this
      linarith
    have h5 : 1 - η ≤ p * u := h.trans (by gcongr)
    have h6 := exp_neg_le hθ0.le
    have h7 : 0 ≤ 1 - Real.exp (-θ) := by
      rw [sub_nonneg, Real.exp_le_one_iff]; linarith
    calc (1 - p + p * Real.exp (-θ)) ^ u ≤ Real.exp (-(p * (1 - Real.exp (-θ)))) ^ u := by
          refine pow_le_pow_left₀ ?_ ?_ u
          · have := mul_nonneg hp (Real.exp_pos (-θ)).le
            linarith
          · have := Real.add_one_le_exp (-(p * (1 - Real.exp (-θ))))
            linarith
      _ = Real.exp (-(p * u * (1 - Real.exp (-θ)))) := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have h8 : (1 - η) * (1 - Real.exp (-θ)) ≤ p * u * (1 - Real.exp (-θ)) := by gcongr
          have h9 : 1 - Real.exp (-θ) ≤ θ := by
            have := Real.add_one_le_exp (-θ); linarith
          have h10 : η * (1 - Real.exp (-θ)) ≤ η * θ := by gcongr
          linarith

section cycle

variable {n N L k : ℕ} [NeZero k] {f : Fin k → Fin n}

/-- The points that are reached from the points of a cycle belong to the component of the cycle. -/
private theorem card_reached_le_of_cycle (hk : 3 ≤ k) (hf : Function.Injective f)
    {S : Finset (Sym2 (Fin n))} (hS : cycleEdges f ⊆ S) (U : Finset (Fin n)) :
    #(reached S (univ.image f) U) ≤ ((SimpleGraph.fromEdgeSet
      (S : Set (Sym2 (Fin n)))).connectedComponentMk (f 0)).supp.ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (reached_subset_supp fun a ha => ?_)
  obtain ⟨i, -, rfl⟩ := mem_image.1 ha
  refine reachable_of_cycleEdges_subset ?_ 0 i
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  intro e he
  exact ⟨hS he, fun h => mem_pairs.1 (cycleEdges_subset_pairs hk hf he) (by simpa using h)⟩

/-- When the edges of a cycle are in `Γ_{n,N}`, the other edges are a random set of the other
pairs, and the points that are reached from the cycle are in its component. -/
private theorem prob_cycle_component_le_mul (hNM : N ≤ n.choose 2) (hkN : k ≤ N) (hk : 3 ≤ k)
    (hf : Function.Injective f) :
    prob n N (fun G => (cycleEdges f : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
      ∀ i, (G.connectedComponentMk (f i)).supp.ncard ≤ L) ≤
      edgeProb n N k * subsetMean (pairs n \ cycleEdges f) (N - k) fun S =>
        if #(reached S (univ.image f) (univ.image f)ᶜ) ≤ L then 1 else 0 := by
  have hZc : #(cycleEdges f) = k := card_cycleEdges hk hf
  have hZ : cycleEdges f ⊆ pairs n := cycleEdges_subset_pairs hk hf
  have h2 := subsetMean_ite hZ (by rwa [hZc]) (by rwa [card_pairs]) (N := N) fun S =>
    if #(reached S (univ.image f) (univ.image f)ᶜ) ≤ L then (1 : ℝ) else 0
  rw [hZc, card_pairs] at h2
  rw [edgeProb, ite_eq_left hkN, prob_eq_mean, mean_eq_subsetMean]
  refine le_trans ?_ (h2.le.trans ?_)
  · rw [subsetMean, subsetMean]
    refine div_le_div_of_nonneg_right (sum_le_sum fun S _ => ?_) (Nat.cast_nonneg _)
    by_cases h4 : cycleEdges f ⊆ S
    · rw [ite_eq_left h4]
      split_ifs with h3 h5 h5
      · exact le_rfl
      · exact absurd ((card_reached_le_of_cycle hk hf h4 _).trans (h3.2 0)) h5
      · exact zero_le_one
      · exact le_rfl
    · rw [ite_eq_right h4, ite_eq_right]
      rintro ⟨h3, -⟩
      refine h4 fun e he => ?_
      have := h3 (mem_coe.2 he)
      rw [SimpleGraph.edgeSet_fromEdgeSet] at this
      exact this.1
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [subsetMean, subsetMean]
    refine div_le_div_of_nonneg_right (sum_le_sum fun S _ => ?_) (Nat.cast_nonneg _)
    have := card_le_card (reached_mono (S := S) (S' := S ∪ cycleEdges f) (A := univ.image f)
      (U := (univ.image f)ᶜ) subset_union_left)
    split_ifs with h3 h4 h4
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl

/-- The passage to independent edges, for the other edges when the edges of a cycle are given. -/
private theorem subsetMean_reached_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n)
    (hNM : N ≤ n.choose 2) (hkN : k ≤ N) (hk : 3 ≤ k) (hf : Function.Injective f)
    (h1 : n.choose 2 * p ≤ n / 2) (h2 : n.choose 2 * p + √n ≤ N - k) :
    subsetMean (pairs n \ cycleEdges f) (N - k) (fun S =>
      if #(reached S (univ.image f) (univ.image f)ᶜ) ≤ L then 1 else 0) ≤
        2 * exploreMean p n k fun t => if t ≤ L then 1 else 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hZc : #(cycleEdges f) = k := card_cycleEdges hk hf
  have hZ : cycleEdges f ⊆ pairs n := cycleEdges_subset_pairs hk hf
  have hDc : #(pairs n \ cycleEdges f) = n.choose 2 - k := by
    rw [card_sdiff_of_subset hZ, hZc, card_pairs]
  have hAc : #(univ.image f) = k := by
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  have hMp : ((#(pairs n \ cycleEdges f) : ℕ) : ℝ) * p ≤ n.choose 2 * p := by
    rw [hDc]
    gcongr
    exact Nat.sub_le _ _
  refine (subsetMean_le_two_mul_binMean_of_anti hp hp1 (Real.sqrt_pos.2 hn0) ?_ ?_ ?_
    (fun S _ => by split_ifs <;> norm_num) fun S T hST _ => ?_).trans (le_of_eq ?_)
  · rw [Real.sq_sqrt hn0.le]
    linarith
  · rw [Nat.cast_sub hkN]
    linarith
  · rw [hDc]; omega
  · have := card_le_card (reached_mono (A := univ.image f) (U := (univ.image f)ᶜ) hST)
    split_ifs with h3 h4 h4
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl
  · congr 1
    have := binMean_card_reached (V := Fin n) p n (D := pairs n \ cycleEdges f)
      (A := univ.image f) (U := (univ.image f)ᶜ) disjoint_compl_right
      (by rw [card_add_card_compl, Fintype.card_fin]) (fun y _ u hu hyu => by
        refine mem_sdiff.2 ⟨mem_pairs.2 (by simpa using hyu), fun h => ?_⟩
        obtain ⟨i, hi⟩ := mem_cycleEdges.1 h
        refine mem_compl.1 hu ?_
        rcases Sym2.eq_iff.1 hi with ⟨-, h⟩ | ⟨h, -⟩
        · exact h ▸ mem_image_of_mem _ (mem_univ _)
        · exact h ▸ mem_image_of_mem _ (mem_univ _)) (fun t => if t ≤ L then 1 else 0)
    rw [hAc] at this
    exact this

/-- A given cycle of order `k` is contained in `Γ_{n,N}`, `N ≥ n/2`, and in a component of size at
most `L`, with a probability of at most `2 e^{-k²/8L}` times the probability that it is contained in
`Γ_{n,N}`, when `k` is of larger order than `L²/n`. -/
private theorem prob_cycle_small_component_le (hn : 0 < n)
    (hNM : N ≤ n.choose 2) (hN : (n / 2 : ℝ) ≤ N) (hk : 3 ≤ k) (hL : √n ≤ L)
    (hkL : 40 * ((L : ℝ) ^ 2 / n) ≤ k) (hf : Function.Injective f) :
    prob n N (fun G => (cycleEdges f : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
      ∀ i, (G.connectedComponentMk (f i)).supp.ncard ≤ L) ≤
        edgeProb n N k * (2 * Real.exp (-((k : ℝ) ^ 2 / (8 * L)))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hE0 : 0 ≤ edgeProb n N k := by unfold edgeProb; split_ifs <;> positivity
  rcases lt_or_ge L k with hLk | hLk
  · -- the component contains the points of the cycle
    have h0 : prob n N (fun G => (cycleEdges f : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
        ∀ i, (G.connectedComponentMk (f i)).supp.ncard ≤ L) = 0 := by
      rw [← prob_false (n := n) (N := N)]
      refine prob_congr fun G _ => iff_of_false (fun h => ?_) id
      have h1 : Set.range f ⊆ (G.connectedComponentMk (f 0)).supp := by
        rintro _ ⟨i, rfl⟩
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
        exact reachable_of_cycleEdges_subset h.1 i 0
      have h2 := Set.ncard_le_ncard h1
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin] at h2
      have := h.2 0
      omega
    rw [h0]
    positivity
  have hLk' : (k : ℝ) ≤ L := by exact_mod_cast hLk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hL0 : (0 : ℝ) < L := by linarith
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hLn2 : 40 * (L : ℝ) ^ 2 ≤ k * n := by
    rwa [mul_div_assoc', div_le_iff₀ hn0] at hkL
  have hLn : 40 * (L : ℝ) ≤ n := by
    have : 40 * (L : ℝ) ^ 2 ≤ L * n := hLn2.trans (by gcongr)
    nlinarith
  have hLnN : L ≤ n := by
    have : (L : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hkN : k ≤ N := by
    have : (k : ℝ) ≤ N := by linarith
    exact_mod_cast this
  -- the probability of the independent edges
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = 2 * (k + √n) / n := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by rw [hζ]; positivity
  have hζL : ζ ≤ 4 * L / n := by
    rw [hζ]
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  have hLn' : (L : ℝ) / n ≤ 1 / 40 := by rw [div_le_iff₀ hn0]; linarith
  have hζ1 : ζ ≤ 1 / 10 := by
    calc ζ ≤ 4 * (L / n) := by rw [← mul_div_assoc]; exact hζL
      _ ≤ _ := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 ≤ (1 - ζ) / n := div_nonneg (by linarith) hn0.le
  have hp1 : (1 - ζ) / n ≤ 1 := by rw [div_le_one hn0]; linarith
  have hMp : (n.choose 2 : ℝ) * ((1 - ζ) / n) ≤ n / 2 * (1 - ζ) := by
    rw [Nat.cast_choose_two ℝ]
    calc (n : ℝ) * (n - 1) / 2 * ((1 - ζ) / n) ≤ n * n / 2 * ((1 - ζ) / n) := by gcongr; linarith
      _ = _ := by field_simp
  have hζn : n / 2 * ζ = k + √n := by rw [hζ]; field_simp
  have h2 := subsetMean_reached_le (L := L) hp0 hp1 hn hNM hkN hk hf (by nlinarith) (by nlinarith)
  have h3 := exploreMean_small_le (η := 5 * L / n) hp0 hp1 (by positivity) (by omega) hLk hLnN (by
      have h6 : 5 * (L : ℝ) / n = 4 * L / n + L / n := by ring
      have h7 : 0 ≤ ζ * (L / n) := by positivity
      have h8 : (1 - ζ) / n * (n - L) = (1 - ζ) * (1 - L / n) := by field_simp
      rw [h6, h8]
      nlinarith) (by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hn0 (by norm_num)]
      nlinarith)
  refine (prob_cycle_component_le_mul hNM hkN hk hf).trans (mul_le_mul_of_nonneg_left ?_ hE0)
  linarith

end cycle

/-- `(2N/(n - 1))^k` is at most `e^{B k n^{-1/3}}` for `N ≤ n/2 + a n^{2/3}`, with
`B = 2 + 4 |a|`. -/
theorem mul_div_choose_two_le_exp {a : ℝ} {n N : ℕ} (hn : 2 ≤ n)
    (hN : (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ)) :
    n * ((N : ℝ) / n.choose 2) ≤ Real.exp ((2 + 4 * |a|) / (n : ℝ) ^ (1 / 3 : ℝ)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (n : ℝ) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.rpow_pos_of_pos hn0 _
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_rpow (by linarith) (by norm_num)
  have hr3 : r ^ 3 = n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hr2 : (n : ℝ) ^ (2 / 3 : ℝ) = r ^ 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  rw [hr2] at hN
  rw [← hr]
  have h1 : n * ((N : ℝ) / n.choose 2) = 2 * N / (n - 1) := by
    rw [Nat.cast_choose_two ℝ]
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have h2 : a * r ^ 2 ≤ |a| * r ^ 2 := by gcongr; exact le_abs_self a
  have h3 : 1 ≤ r ^ 2 := one_le_pow₀ hr1
  have h4 : 2 * (N : ℝ) / (n - 1) ≤ 1 + (2 + 4 * |a|) / r := by
    rw [div_le_iff₀ (by linarith)]
    have h5 : (2 + 4 * |a|) / r * n = (2 + 4 * |a|) * r ^ 2 := by rw [← hr3]; field_simp
    have h6 : (2 + 4 * |a|) / r * (n / 2) ≤ (2 + 4 * |a|) / r * (n - 1) := by gcongr; linarith
    linarith
  rw [h1]
  refine h4.trans ?_
  have := Real.add_one_le_exp ((2 + 4 * |a|) / r)
  linarith

/-- The bound for the cycles of order `k` in components of size at most `L`. -/
private theorem prob_cycle_order_small_component_le {a : ℝ} {n N L k : ℕ} (hn : 2 ≤ n)
    (hNM : N ≤ n.choose 2) (hN : (n / 2 : ℝ) ≤ N)
    (hNa : (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ)) (hk : 3 ≤ k) (hL : √n ≤ L)
    (hkL : 40 * ((L : ℝ) ^ 2 / n) ≤ k)
    (hkB : 16 * (2 + 4 * |a|) * (L / (n : ℝ) ^ (1 / 3 : ℝ)) ≤ k) :
    prob n N (fun G => ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧
      p.length = k ∧ (G.connectedComponentMk v).supp.ncard ≤ L) ≤ 32 * L / (k : ℝ) ^ 3 := by
  have : NeZero k := ⟨by omega⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (Real.sqrt_pos.2 hn0) hL
  have hB := mul_div_choose_two_le_exp hn hNa
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (2 + 4 * |a|) / (n : ℝ) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  rw [← hb] at hB
  have hexp : k * b ≤ (k : ℝ) ^ 2 / (16 * L) := by
    rw [le_div_iff₀ (by positivity)]
    calc k * b * (16 * L) = k * (16 * (2 + 4 * |a|) * (L / (n : ℝ) ^ (1 / 3 : ℝ))) := by
          rw [hb]; ring
      _ ≤ k * k := by gcongr
      _ = (k : ℝ) ^ 2 := by ring
  have h1 : prob n N (fun G => ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧
        p.length = k ∧ (G.connectedComponentMk v).supp.ncard ≤ L) ≤
      prob n N fun G => ∃ f : Fin k → Fin n, Function.Injective f ∧
        ((cycleEdges f : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
          ∀ i, (G.connectedComponentMk (f i)).supp.ncard ≤ L) := by
    refine prob_mono fun G _ => ?_
    rintro ⟨v, p, hp, rfl, hv⟩
    obtain ⟨f, hf, hfG, hf0⟩ := exists_cycleEdges_of_isCycle hp
    refine ⟨f, hf, hfG, fun i => ?_⟩
    rwa [SimpleGraph.ConnectedComponent.sound (reachable_of_cycleEdges_subset hfG i 0), hf0]
  have h2 := prob_exists_cyclic_le (n := n) (N := N) (fun (f : Fin k → Fin n) G =>
    (cycleEdges f : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
      ∀ i, (G.connectedComponentMk (f i)).supp.ncard ≤ L) fun f j G h =>
        ⟨by rw [cycleEdges_rotate]; exact h.1, fun i => h.2 (i + j)⟩
  refine (h1.trans h2).trans ?_
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 * Real.exp (-((k : ℝ) ^ 2 / (8 * L))) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  classical
  have h3 : ∑ f : Fin k → Fin n with Function.Injective f, prob n N (fun G =>
      (cycleEdges f : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
        ∀ i, (G.connectedComponentMk (f i)).supp.ncard ≤ L) ≤
      (n : ℝ) ^ k * (((N : ℝ) / n.choose 2) ^ k * q) := by
    calc _ ≤ ∑ f : Fin k → Fin n with Function.Injective f, ((N : ℝ) / n.choose 2) ^ k * q := by
          refine sum_le_sum fun f hf => ?_
          refine (prob_cycle_small_component_le (by omega) hNM hN hk hL hkL
            (mem_filter.1 hf).2).trans ?_
          rw [← hq]
          exact mul_le_mul_of_nonneg_right (edgeProb_le hNM k) hq0
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine (Nat.cast_le.2 (card_filter_le _ _)).trans ?_
          simp
  have h4 : (n * ((N : ℝ) / n.choose 2)) ^ k * Real.exp (-((k : ℝ) ^ 2 / (8 * L))) ≤
      16 * L / (k : ℝ) ^ 2 := by
    calc _ ≤ Real.exp b ^ k * Real.exp (-((k : ℝ) ^ 2 / (8 * L))) := by gcongr
      _ ≤ Real.exp (-((k : ℝ) ^ 2 / (16 * L))) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h1 : (k : ℝ) ^ 2 / (8 * L) = 2 * ((k : ℝ) ^ 2 / (16 * L)) := by field_simp; norm_num
          linarith
      _ ≤ _ := by
          have h1 := Real.add_one_le_exp ((k : ℝ) ^ 2 / (16 * L))
          have h2 : 0 < (k : ℝ) ^ 2 / (16 * L) := by positivity
          rw [Real.exp_neg, show 16 * L / (k : ℝ) ^ 2 = ((k : ℝ) ^ 2 / (16 * L))⁻¹ by rw [inv_div]]
          exact inv_anti₀ h2 (by linarith)
  calc _ ≤ 1 / (k : ℝ) * ((n : ℝ) ^ k * (((N : ℝ) / n.choose 2) ^ k * q)) := by gcongr
    _ = 2 / k * ((n * ((N : ℝ) / n.choose 2)) ^ k * Real.exp (-((k : ℝ) ^ 2 / (8 * L)))) := by
        rw [mul_pow, hq]; ring
    _ ≤ 2 / k * (16 * L / (k : ℝ) ^ 2) := by gcongr
    _ = _ := by field_simp; norm_num

/-- For `n/2 ≤ N ≤ n/2 + O(n^{2/3})`, the probability that some cycle of order `k ≥ K` is contained
in a component of size at most `L` is small when `K²` is of larger order than `L`: such a cycle
belongs in general to a component of size of the order of magnitude `k²`. -/
theorem prob_longCycle_small_component_le (a : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ n N K L : ℕ, 0 < n →
    N ≤ n.choose 2 → (n / 2 : ℝ) ≤ N → (N : ℝ) ≤ n / 2 + a * (n : ℝ) ^ (2 / 3 : ℝ) → 3 ≤ K →
      (n : ℝ) ^ (2 / 3 : ℝ) ≤ L → C * ((L : ℝ) ^ 2 / n) ≤ K →
        prob n N (fun G => ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧ K ≤ p.length ∧
          (G.connectedComponentMk v).supp.ncard ≤ L) ≤ C * (L / (K : ℝ) ^ 2) := by
  refine ⟨16 * (2 + 4 * |a|) + 64, by positivity, fun n N K L hn hNM hN hNa hK hL hKL => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : 2 ≤ n := by
    by_contra h
    obtain rfl : n = 1 := by omega
    obtain rfl : N = 0 := by simpa using hNM
    norm_num at hN
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (n : ℝ) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.rpow_pos_of_pos hn0 _
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_rpow hn1 (by norm_num)
  have hr3 : r ^ 3 = n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hr2 : (n : ℝ) ^ (2 / 3 : ℝ) = r ^ 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hn0 _) hL
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hL2 : r ^ 2 ≤ L := hr2 ▸ hL
  have hsL : √(n : ℝ) ≤ L := by
    refine le_trans (Real.sqrt_le_left (by positivity) |>.2 ?_) hL2
    rw [← hr3]
    calc r ^ 3 ≤ r ^ 4 := pow_le_pow_right₀ hr1 (by norm_num)
      _ = (r ^ 2) ^ 2 := by ring
  have hLr : (L : ℝ) / r ≤ L ^ 2 / n := by
    rw [div_le_div_iff₀ hr0 hn0, ← hr3]
    have : r ^ 2 * (L * r) ≤ L * (L * r) := by gcongr
    linarith
  have hLL0 : 0 ≤ (L : ℝ) ^ 2 / n := by positivity
  have hB0 : 0 ≤ 16 * (2 + 4 * |a|) := by positivity
  have hterm : ∀ k ∈ Icc K n, prob n N (fun G => ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧
      p.length = k ∧ (G.connectedComponentMk v).supp.ncard ≤ L) ≤ 32 * L / K * ((k : ℝ) ^ 2)⁻¹ := by
    intro k hk
    obtain ⟨hKk, -⟩ := mem_Icc.1 hk
    have hKk' : (K : ℝ) ≤ k := by exact_mod_cast hKk
    have hk0 : (0 : ℝ) < k := by linarith
    have hkL := hKL.trans hKk'
    have h1 : 0 ≤ 16 * (2 + 4 * |a|) * ((L : ℝ) ^ 2 / n) := by positivity
    refine (prob_cycle_order_small_component_le hn2 hNM hN hNa (hK.trans hKk) hsL (by linarith)
      ?_).trans ?_
    · rw [← hr]
      calc 16 * (2 + 4 * |a|) * (L / r) ≤ 16 * (2 + 4 * |a|) * ((L : ℝ) ^ 2 / n) := by gcongr
        _ ≤ k := by linarith
    · rw [← div_eq_mul_inv, div_div]
      have : (K : ℝ) * k ^ 2 ≤ k ^ 3 := by
        calc (K : ℝ) * k ^ 2 ≤ k * k ^ 2 := by gcongr
          _ = _ := by ring
      gcongr
  calc prob n N (fun G => ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧ K ≤ p.length ∧
        (G.connectedComponentMk v).supp.ncard ≤ L)
      ≤ prob n N fun G => ∃ k ∈ Icc K n, ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧
          p.length = k ∧ (G.connectedComponentMk v).supp.ncard ≤ L := by
        refine prob_mono fun G _ => ?_
        rintro ⟨v, p, hp, hKp, hv⟩
        have : NeZero p.length := ⟨by omega⟩
        obtain ⟨f, hf, -, -⟩ := exists_cycleEdges_of_isCycle hp
        have h1 := Fintype.card_le_of_injective f hf
        rw [Fintype.card_fin, Fintype.card_fin] at h1
        exact ⟨p.length, mem_Icc.2 ⟨hKp, h1⟩, v, p, hp, rfl, hv⟩
    _ ≤ ∑ k ∈ Icc K n, 32 * L / K * ((k : ℝ) ^ 2)⁻¹ :=
        (prob_exists_le _ _).trans (sum_le_sum hterm)
    _ = 32 * L / K * ∑ k ∈ Ioo (K - 1) (n + 1), ((k : ℝ) ^ 2)⁻¹ := by
        rw [← mul_sum]
        congr 2
        ext k
        simp only [mem_Icc, mem_Ioo]
        omega
    _ ≤ 32 * L / K * (2 / ((K - 1 : ℕ) + 1)) := by gcongr; exact sum_Ioo_inv_sq_le _ _
    _ = 64 * (L / (K : ℝ) ^ 2) := by
        rw [show ((K - 1 : ℕ) : ℝ) + 1 = K by rw [Nat.cast_sub (by omega)]; push_cast; ring]
        field_simp
        norm_num
    _ ≤ _ := by gcongr; linarith

end Erdos1960
